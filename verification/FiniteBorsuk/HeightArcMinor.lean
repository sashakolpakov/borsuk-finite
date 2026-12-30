import FiniteBorsuk.HeightArcIntegral

/-!
The squared local minor-arc estimate in Section 7.3, with the actual
cardinalities on the right. The two integer translations are separate.
The two original centers are not assumed to be near the origin. The
factor for each coordinate is bounded by 30².
-/
noncomputable section
namespace FiniteBorsuk.HeightArc
open PointCount Configuration
open scoped Classical
attribute [local instance] Sieve.vectorEq

private abbrev Cube (S : Finset ℤ) := Fin 9 → S

private def raw {S : Finset ℤ} (x : Cube S) : Vector9 := fun i => x i
private def translate (S : Finset ℤ) (p : Vector9) (x : Cube S) : Vector9 := p + raw x

private def cells (S : Finset ℤ) (p : Vector9) (A : Finset Vector9) :=
  Finset.univ.filter fun x => translate S p x ∈ A

private theorem embed_inj (S : Finset ℤ) (p : Vector9) :
    Function.Injective (translate S p) := by
  intro x y e
  have eq : raw x = raw y := add_left_cancel e
  exact funext fun i => Subtype.ext (congrFun eq i)

private theorem cover {S : Finset ℤ} {p : Vector9} {A : Finset Vector9}
    (h : ∀ x ∈ A, ∀ i, x i - p i ∈ S) :
    (cells S p A).image (translate S p) = A := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hy).2
  · intro hx
    let y : Cube S := fun i => ⟨_,h x hx i⟩
    have e : translate S p y = x := by
      funext i
      change p i + (x i - p i) = x i
      ring
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm ▸ hx⟩,e⟩

private def coeff (S : Finset ℤ) (p : Vector9) (A : Finset Vector9)
    (θ : ℝ) (k : Cube S → ℤ) (x : Cube S) :=
  if translate S p x ∈ A then Sampling.wave (k x) θ else 0

private theorem energy {S : Finset ℤ} {p : Vector9} {A : Finset Vector9}
    (h : ∀ x ∈ A, ∀ i, x i - p i ∈ S) (θ : ℝ) (k : Cube S → ℤ) :
    (∑ x, ‖coeff S p A θ k x‖ ^ 2) = (A.card : ℝ) := by
  have c := congrArg Finset.card (cover h)
  rw [Finset.card_image_of_injective _ (embed_inj S p)] at c
  rw [← c,cells,Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : translate S p x ∈ A <;> simp [coeff,hx,wave_norm]

private theorem split_wave {S : Finset ℤ} (p q : Vector9) (θ : ℝ) (x y : Cube S) :
    Sampling.wave (dot (translate S p x) (translate S q y)) θ =
      Sampling.wave (dot (translate S p x) q) θ *
      Sampling.wave (dot p (raw y)) θ * Sampling.phase θ x y := by
  have d : dot (translate S p x) (translate S q y) =
      dot (translate S p x) q + dot p (raw y) + dot (raw x) (raw y) := by
    have eq (a : Vector9) (z : Cube S) : translate S a z = Prefix.plus a 1 (raw z) := by
      ext i
      simp [translate,Prefix.plus]
    rw [eq,eq,Prefix.dot_plus',Prefix.dot_plus p 1 _ (raw y)]
    ring
  have c : Sampling.phase θ x y = Sampling.wave (dot (raw x) (raw y)) θ := by
    rw [dot_sum,RealTransfer.Arc.phase_wave]
    rfl
  rw [d,c]
  exact (fourier_add.trans (congrArg (· * _) fourier_add))

private theorem shifted {S : Finset ℤ} {p q : Vector9} {A B : Finset Vector9}
    (ha : ∀ x ∈ A, ∀ i, x i - p i ∈ S) (hb : ∀ y ∈ B, ∀ i, y i - q i ∈ S) (θ : ℝ) :
    localSum A B θ = ∑ x, ∑ y,
      coeff S p A θ (fun z => dot (translate S p z) q) x *
      coeff S q B θ (fun z => dot p (raw z)) y * Sampling.phase θ x y := by
  conv_lhs =>
    rw [localSum, ← cover ha, ← cover hb, Finset.sum_image (embed_inj S p).injOn]
  simp_rw [Finset.sum_image (embed_inj S q).injOn]
  unfold cells
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : translate S p x ∈ A
  · simp only [h, ↓reduceIte, coeff]
    apply Finset.sum_congr rfl
    intro y _
    by_cases k : translate S q y ∈ B <;> simp [k,split_wave]
  · simp [h,coeff]

/-- Unnormalized form for arbitrary subsets of two translated boxes. -/
theorem minor_box {D q : ℕ} {z : ℤ} {θ β : ℝ} {p t : Vector9} {A B : Finset Vector9}
    (hq : 0 < q) (hD : q ≤ D) (hc : IsCoprime (q : ℤ) z)
    (hθ : θ = (z : ℝ) / q + β) (hβ : |β| * D * q ≤ 1)
    (ha : ∀ x ∈ A, ∀ i, |x i - p i| ≤ (D:ℤ))
    (hb : ∀ y ∈ B, ∀ i, |y i - t i| ≤ (D:ℤ)) :
    Sampling.height D q β ^ 9 * ‖localSum A B θ‖ ^ 2 ≤
      (900 * (D:ℝ)^2)^9 * A.card * B.card := by
  let S := Finset.Icc (-(D:ℤ)) D
  have a : ∀ x ∈ A, ∀ i, x i - p i ∈ S :=
    fun x hx i => Finset.mem_Icc.mpr (abs_le.mp (ha x hx i))
  have b : ∀ y ∈ B, ∀ i, y i - t i ∈ S :=
    fun y hy i => Finset.mem_Icc.mpr (abs_le.mp (hb y hy i))
  have box : ∀ i ∈ S, |(i:ℝ)| ≤ 1 * D := by
    intro i hi
    rw [one_mul]
    exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp hi))
  have eq := Sampling.minor_arc_bilinear zero_le_one hq hD hc hθ hβ box 9
    (coeff S p A θ (fun z => dot (translate S p z) t))
    (coeff S t B θ (fun z => dot p (raw z)))
  rw [energy a,energy b] at eq
  rw [shifted a b]
  apply eq.trans
  have nonneg : 0 ≤ Sampling.sampleConstant 1 := by unfold Sampling.sampleConstant; positivity
  gcongr
  exact sampleConstant

/-- Taking the nearest integer in each coordinate supplies the
translations for either of the two small balls. -/
theorem centered_box {N s : ℝ} {D : ℕ} {A : Finset Vector9}
    (hn : 0 < N) (hs : 1 ≤ s*N) (hd : 2*s*N ≤ D)
    (c : Fin 9 → ℝ)
    (hA : ∀ x ∈ A, ∀ i, |(x i : ℝ)/N - c i| ≤ 1.005*s) :
    ∃ p : Vector9, ∀ x ∈ A, ∀ i, |x i - p i| ≤ (D:ℤ) := by
  refine ⟨fun i => ⌊c i * N + 1/2⌋, ?_⟩
  intro x hx i
  have near := mul_le_mul_of_nonneg_right (hA x hx i) hn.le
  have n : |(x i : ℝ) - c i*N| ≤ 1.005*s*N := by
    rw [show (x i : ℝ) - c i*N = ((x i : ℝ)/N - c i)*N by
      rw [sub_mul,div_mul_cancel₀ _ hn.ne'], abs_mul,abs_of_pos hn]
    exact near
  have bound := abs_le.mp n
  have lo := Int.floor_le (c i*N + 1/2)
  have hi := Int.lt_floor_add_one (c i*N + 1/2)
  have b : |(x i : ℝ) - (⌊c i*N + 1/2⌋ : ℤ)| ≤ (D:ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  exact_mod_cast b

/-- The cleared, squared manuscript inequality (localminor).
The left side uses the original unnormalized integer sums. -/
theorem minor_scaled {D q : ℕ} {z : ℤ} {N s ρ θ t : ℝ}
    {A B : Finset Vector9} (hn : 0 < N) (hs : 1 ≤ s*N)
    (hd : 2*s*N ≤ D) (hu : (D:ℝ) ≤ 3*s*N)
    (hq : 0 < q) (hD : q ≤ D) (hc : IsCoprime (q : ℤ) z)
    (hθ : θ = (z : ℝ) / q + t/N^2) (hβ : |t/N^2| * D * q ≤ 1)
    (c c' : Fin 9 → ℝ)
    (ha : ∀ x ∈ A, ∀ i, |(x i : ℝ)/N - c i| ≤ 1.005*s)
    (hb : ∀ y ∈ B, ∀ i, |(y i : ℝ)/N - c' i| ≤ 1.005*s)
    (na : (A.card:ℝ) ≤ 5*s^9*ρ*N^9) (nb : (B.card:ℝ) ≤ 5*s^9*ρ*N^9) :
    ((q:ℝ)*(1+s^2*|t|))^9 * ‖localSum A B θ‖^2 ≤
      (5 * 90^9 * s^18 * ρ * N^18)^2 := by
  obtain ⟨_,a⟩ := centered_box hn hs hd c ha
  obtain ⟨_,b⟩ := centered_box hn hs hd c' hb
  have pos : 0 ≤ s*N := by linarith
  have sq : (s*N)^2 ≤ (D:ℝ)^2 := pow_le_pow_left₀ pos (by linarith) _
  have he : (q:ℝ)*(1+s^2*|t|) ≤ Sampling.height D q (t/N^2) := by
    unfold Sampling.height
    rw [abs_div,abs_of_nonneg (sq_nonneg N)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply add_le_add le_rfl
    calc
      _ = (s*N)^2 * (|t|/N^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right sq (by positivity)
  have posB : 0 ≤ 5*s^9*ρ*N^9 := (Nat.cast_nonneg A.card).trans na
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 9)
    (sq_nonneg _)).trans ((minor_box hq hD hc hθ hβ a b).trans ?_)
  calc
    _ ≤ (900 * (3*s*N)^2)^9 * (5*s^9*ρ*N^9) * (5*s^9*ρ*N^9) := by gcongr
    _ = _ := by ring

end FiniteBorsuk.HeightArc
