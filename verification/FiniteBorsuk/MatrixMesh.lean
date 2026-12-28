module

public import FiniteBorsuk.HurwitzMesh
public import FiniteBorsuk.MatrixGrid

/-!
# Congruence-filtered matrix grids

The compact domain can be put in the unit cube by a common rescaling.
For each congruence precision we count all the integer lifts in this
domain. The count has a positive normalized limit, so discarding a finite
initial segment suffices to obtain nonempty grids and the uniform size
bound needed for the first Fourier estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Finset
open scoped Classical

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

abbrev Axis (k ℓ : ℕ) := Fin k × Fin ℓ
abbrev Space (k ℓ : ℕ) := Axis k ℓ → ℝ
abbrev Digits (k ℓ j : ℕ) := Axis k ℓ → ZMod j.factorial

variable {k ℓ : ℕ}

local instance (j : ℕ) : NeZero j.factorial := ⟨(j.factorial_pos).ne'⟩

def record (j : ℕ) (x : Axis k ℓ → ℤ) : Digits k ℓ j := fun i => (x i : ZMod j.factorial)

theorem record_surjective (j : ℕ) : Function.Surjective (record (k := k) (ℓ := ℓ) j) := by
  intro t
  refine ⟨fun i => (t i).val, ?_⟩
  funext i
  simp [record]

theorem record_eq (j : ℕ) (x y : Axis k ℓ → ℤ) :
    record j x = record j y ↔ ∀ i, (j.factorial : ℤ) ∣ x i - y i := by
  rw [eq_comm, funext_iff]
  exact forall_congr' fun i => ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _

theorem record_nested {i j : ℕ} (h : i ≤ j) {x y : Axis k ℓ → ℤ}
    (he : record j x = record j y) : record i x = record i y :=
  (record_eq _ _ _).mpr fun a => (Int.natCast_dvd_natCast.mpr
    (Nat.factorial_dvd_factorial h)).trans ((record_eq j x y).mp he a)

def side (N : ℕ) := Finset.Icc (-(N : ℤ)) (N : ℤ)
abbrev InBox (k ℓ N : ℕ) := Axis k ℓ → ↥(side N)
def raw {N : ℕ} (x : InBox k ℓ N) : Axis k ℓ → ℤ := fun i => x i
def vertex {N : ℕ} (x : InBox k ℓ N) : Space k ℓ := fun i => (raw x i : ℝ) / N

structure Domain (k ℓ : ℕ) where
  region : Set (Space k ℓ)
  measurable : MeasurableSet region
  bound : ∀ x ∈ region, ∀ i, |x i| ≤ 1
  null : volume (frontier region) = 0
  positive : 0 < volume.real region
  residues : ∀ j, Finset (Digits k ℓ j)
  nonempty : ∀ j, (residues j).Nonempty

namespace Domain

variable (A : Domain k ℓ)

def allowed (j s : ℕ) : Finset (Digits k ℓ s) :=
  univ.filter fun t => ∃ a, record s a = t ∧ record j a ∈ A.residues j

theorem allowed_nonempty (j s : ℕ) : (A.allowed j s).Nonempty := by
  obtain ⟨t,ht⟩ := A.nonempty j
  obtain ⟨x,rfl⟩ := record_surjective j t
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,x,rfl,ht⟩⟩

theorem allowed_self (j : ℕ) : A.allowed j j = A.residues j := by
  ext t
  obtain ⟨v,rfl⟩ := record_surjective j t
  simp only [allowed,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨_,he,hm⟩ => he ▸ hm, fun h => ⟨v,rfl,h⟩⟩

def lattice (j N : ℕ) : Finset (InBox k ℓ N) :=
  univ.filter fun x => vertex x ∈ A.region ∧ record j (raw x) ∈ A.residues j

theorem mem_lattice {j N s : ℕ} (h : j ≤ s) (x : InBox k ℓ N) :
    x ∈ A.lattice j N ↔ vertex x ∈ A.region ∧ record s (raw x) ∈ A.allowed j s := by
  simp only [lattice, allowed, mem_filter, mem_univ, true_and]
  refine and_congr_right fun _ => ?_
  constructor
  · exact fun hx => ⟨raw x,rfl,hx⟩
  · rintro ⟨a,ha,ha'⟩
    exact record_nested h ha ▸ ha'

def mass (j s N : ℕ) (g : Digits k ℓ s → Space k ℓ → ℝ) :=
  ((s.factorial : ℝ) / N) ^ (k*ℓ) *
    ∑ x ∈ A.lattice j N, g (record s (raw x)) (vertex x)

theorem mass_limit (j s : ℕ) (h : j ≤ s) (seq : Hurwitz.Mesh.Sequence)
    (g : Digits k ℓ s → Space k ℓ → ℝ) (hc : ∀ t, Continuous (g t)) :
    Tendsto (fun r => A.mass j s (seq.radius r) g) atTop
      (𝓝 (∑ t ∈ A.allowed j s, ∫ x in A.region, g t x)) := by
  choose a ha using record_surjective (k := k) (ℓ := ℓ) s
  have ht := tendsto_finsetSum (A.allowed j s) (fun t _ =>
    Hurwitz.Mesh.mesh_limit seq s.factorial s.factorial_pos (a t) A.region
      A.measurable A.bound A.null (g t) (hc t))
  rw [show Fintype.card (Axis k ℓ) = k*ℓ by simp [Axis]] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  let N := seq.radius r
  have hm (x) (hx : x ∈ A.lattice j N) : record s (raw x) ∈ A.allowed j s :=
    ((A.mem_lattice h x).mp hx).2
  dsimp only [mass]
  rw [← sum_fiberwise_of_maps_to hm (fun x => g (record s (raw x)) (vertex x)), mul_sum]
  refine sum_congr rfl fun t ht => congrArg (_ * ·) ?_
  refine sum_congr ?_ ?_
  · ext x
    simp only [mem_filter, mem_univ, true_and]
    change InBox k ℓ N at x
    change (vertex x ∈ A.region ∧ ∀ i, (s.factorial : ℤ) ∣ raw x i - a t i) ↔
      x ∈ ((A.lattice j N).filter fun y => record s (raw y) = t)
    rw [mem_filter, A.mem_lattice h, ← record_eq, ha]
    exact ⟨fun ⟨hx,he⟩ => ⟨⟨hx,he.symm ▸ ht⟩,he⟩, fun ⟨⟨hx,_⟩,he⟩ => ⟨hx,he⟩⟩
  · intro x hx
    change InBox k ℓ N at x
    change x ∈ ((A.lattice j N).filter fun y => record s (raw y) = t) at hx
    change g t (vertex x) = g (record s (raw x)) (vertex x)
    rw [(mem_filter.mp hx).2]

theorem count_limit (j s : ℕ) (h : j ≤ s) (seq : Hurwitz.Mesh.Sequence) :
    Tendsto (fun r => ((s.factorial : ℝ) / seq.radius r) ^ (k*ℓ) *
      (A.lattice j (seq.radius r)).card) atTop
      (𝓝 ((A.allowed j s).card * volume.real A.region)) := by
  simpa only [mass,setIntegral_const,smul_eq_mul,mul_one,sum_const,nsmul_eq_mul] using
    A.mass_limit j s h seq (fun _ _ => 1) (fun _ => continuous_const)

def lower (j : ℕ) := ((A.residues j).card : ℝ) * volume.real A.region / 2

theorem lower_pos (j : ℕ) : 0 < A.lower j :=
  half_pos (mul_pos (Nat.cast_pos.mpr (A.nonempty j).card_pos) A.positive)

theorem threshold (j : ℕ) : ∃ n : ℕ, ∀ r ≥ n, A.lower j <
    ((j.factorial : ℝ) / (r+1 : ℕ)) ^ (k*ℓ) * (A.lattice j (r+1)).card := by
  let seq : Hurwitz.Mesh.Sequence := ⟨fun r => r+1, fun _ => Nat.succ_pos _,
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id⟩
  have ht := A.count_limit j j le_rfl seq
  rw [allowed_self] at ht
  exact eventually_atTop.1 (ht.eventually (lt_mem_nhds (show A.lower j <
    (A.residues j).card * volume.real A.region from
      half_lt_self (mul_pos (Nat.cast_pos.mpr (A.nonempty j).card_pos) A.positive))))

def seq (j : ℕ) : Hurwitz.Mesh.Sequence where
  radius r := (A.threshold j).choose + r + 1
  pos _ := Nat.succ_pos _
  limit := tendsto_atTop_mono (fun _ => (Nat.le_add_left _ _).trans (Nat.le_succ _)) tendsto_id

abbrev radius (j r : ℕ) := (A.seq j).radius r

theorem lower_lt (j r : ℕ) : A.lower j <
    ((j.factorial : ℝ) / A.radius j r) ^ (k*ℓ) * (A.lattice j (A.radius j r)).card :=
  (A.threshold j).choose_spec _ (Nat.le_add_right _ r)

theorem lattice_pos (j r : ℕ) : 0 < (A.lattice j (A.radius j r)).card := by
  have h := (A.lower_pos j).trans (A.lower_lt j r)
  exact Nat.cast_pos.mp (pos_of_mul_pos_right h (by positivity))

def sizeBound (j : ℕ) := (j.factorial : ℝ) ^ (k*ℓ) / A.lower j

theorem size (j r : ℕ) :
    (A.radius j r : ℝ) ^ (k*ℓ) / (A.lattice j (A.radius j r)).card ≤ A.sizeBound j := by
  have hp : 0 < (A.radius j r : ℝ) := Nat.cast_pos.mpr ((A.seq j).pos r)
  have hc : 0 < ((A.lattice j (A.radius j r)).card : ℝ) := Nat.cast_pos.mpr (A.lattice_pos j r)
  have hl := (A.lower_lt j r).le
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hl
  rw [sizeBound, div_le_div_iff₀ hc (A.lower_pos j), mul_comm]
  exact hl

abbrev sampleSet (j r : ℕ) := A.lattice j (A.radius j r)

def index (j r : ℕ) : Fin ((A.sampleSet j r).card - 1 + 1) ≃ ↥(A.sampleSet j r) :=
  (equivFinOfCardEq (Nat.sub_add_cancel (A.lattice_pos j r)).symm).symm

def grid (j r : ℕ) : Grid k ℓ ((A.sampleSet j r).card - 1 + 1) where
  side := side (A.radius j r)
  radius := A.radius j r
  positive := (A.seq j).pos r
  embed := ⟨fun i a b => (A.index j r i).val (a,b), by
    intro i i' he
    apply (A.index j r).injective
    apply Subtype.ext
    funext p
    exact congrFun (congrFun he p.1) p.2⟩

theorem grid_bound (j r : ℕ) (i : ℤ) (hi : i ∈ (A.grid j r).side) :
    |(i : ℝ)| ≤ 1 * (A.grid j r).radius := by
  have hb := abs_le.mpr (Finset.mem_Icc.mp hi)
  rw [one_mul]
  exact_mod_cast hb

theorem grid_vertex (j r : ℕ) (i) (a : Fin k) (b : Fin ℓ) :
    (A.grid j r).vector i a b = vertex (A.index j r i).val (a,b) := by
  simp only [Grid.vector, grid, Matrix.smul_apply, asReal, Matrix.of_apply, smul_eq_mul,
    vertex, raw, div_eq_inv_mul]
  rfl

end Domain
end FiniteBorsuk.MatrixModel.Pivot.Mesh
