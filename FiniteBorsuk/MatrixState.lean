module

public import FiniteBorsuk.MatrixRiemann

/-!
# The compact state space of a matrix grid

An arithmetic point is a coherent sequence of residues modulo j!.
The other coordinate is the matrix of real entries in the unit cube.
The observations, the marked incidence kernel and the Gaussian score
are defined on the entire compact space.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Classical ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

attribute [local instance] boolMetric residueTopology residueDiscrete
local instance (j : ℕ) : NeZero j.factorial := ⟨(j.factorial_pos).ne'⟩

variable {k ℓ h b : ℕ}

abbrev Cube (k ℓ : ℕ) := Axis k ℓ → Set.Icc (-1 : ℝ) 1

def coherent (k ℓ : ℕ) : Set (∀ j, Digits k ℓ j) :=
  {x | ∀ i j (h : i ≤ j) a,
    ZMod.castHom (Nat.factorial_dvd_factorial h) (ZMod i.factorial) (x j a) = x i a}

theorem coherent_closed (k ℓ : ℕ) : IsClosed (coherent k ℓ) := by
  simp only [coherent, Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun h => isClosed_iInter fun a => ?_
  exact isClosed_eq (continuous_of_discreteTopology.comp
    ((continuous_apply a).comp (continuous_apply j))) ((continuous_apply a).comp (continuous_apply i))

instance (k ℓ : ℕ) : CompactSpace ↥(coherent k ℓ) :=
  isCompact_iff_compactSpace.mp (coherent_closed k ℓ).isCompact

abbrev State (k ℓ : ℕ) := Cube k ℓ × ↥(coherent k ℓ)

abbrev stateMetric (k ℓ : ℕ) : MetricSpace (State k ℓ) :=
  TopologicalSpace.metrizableSpaceMetric (State k ℓ)
attribute [local instance] stateMetric
abbrev stateMeas (k ℓ : ℕ) : MeasurableSpace (State k ℓ) := borel (State k ℓ)
attribute [local instance] stateMeas
instance stateBorel (k ℓ : ℕ) : BorelSpace (State k ℓ) := ⟨rfl⟩

def integerPoint (a : Axis k ℓ → ℤ) : ↥(coherent k ℓ) :=
  ⟨fun j => record j a, fun i j h p => by simp [record]⟩

def encode (x : Space k ℓ) (a : Axis k ℓ → ℤ) : State k ℓ :=
  (fun i => Set.projIcc (-1) 1 (by norm_num) (x i), integerPoint a)

def observe (j : ℕ) (y : State k ℓ) : Observation k ℓ :=
  (fun i => y.1 i, visible (y.2.val j))

theorem observe_continuous (j : ℕ) : Continuous (observe (k := k) (ℓ := ℓ) j) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  · exact (continuous_of_discreteTopology (f := ZMod.val (n := j.factorial))).comp
      ((continuous_apply i).comp ((continuous_apply j).comp
        (continuous_subtype_val.comp continuous_snd)))

private theorem digits_eq {x y : State k ℓ} {j : ℕ} (he : observe j x = observe j y) :
    x.2.val j = y.2.val j :=
  funext fun i => ZMod.val_injective _ (congrFun (Prod.mk.inj he).2 i)

theorem observe_nested (i j : ℕ) (h : i ≤ j) (x y : State k ℓ)
    (he : observe j x = observe j y) : observe i x = observe i y := by
  have hi : x.2.val i = y.2.val i := by
    funext a
    rw [← x.2.prop i j h a, ← y.2.prop i j h a, digits_eq he]
  exact Prod.ext (Prod.mk.inj he).1 (congrArg visible hi)

theorem observe_separate (x y : State k ℓ) (he : ∀ j, observe j x = observe j y) :
    x = y := by
  refine Prod.ext (funext fun i => Subtype.ext ?_) (Subtype.ext (funext fun j => digits_eq (he j)))
  exact congrFun (Prod.mk.inj (he 0)).1 i

def coding (A : Domain k ℓ) : Coding A (State k ℓ) where
  point := encode
  observe := observe
  continuous := observe_continuous
  nested := observe_nested
  separate := observe_separate
  evaluate := by
    intro j x hx a
    refine Prod.ext (funext fun i => ?_) rfl
    simp only [observe, encode, Set.projIcc_of_mem _ (abs_le.mp (A.bound x hx i))]


def realMatrix (x : State k ℓ) : Mat k ℓ := Coding.matrix (observe 0 x).1

@[simp] theorem realMatrix_encode {A : Domain k ℓ} {x : Space k ℓ}
    (hx : x ∈ A.region) (u : Axis k ℓ → ℤ) :
    realMatrix (encode x u) = Coding.matrix x :=
  congrArg (fun z : Observation k ℓ => Coding.matrix z.1) ((coding A).evaluate 0 x hx u)

def reduce (q : ℕ) [NeZero q] (x : Digits k ℓ q) : Matrix (Fin k) (Fin ℓ) (ZMod q) :=
  Matrix.of fun i t => ZMod.castHom (Nat.dvd_factorial (NeZero.pos q) le_rfl)
    (ZMod q) (x (i,t))

def gramAt (q : ℕ) [NeZero q] (p : Digits k ℓ q × Digits k ℓ q) : ModSq k q :=
  reduce q p.1 * (reduce q p.2).transpose

def readAt (q : ℕ) (p : State k ℓ × State k ℓ) : Digits k ℓ q × Digits k ℓ q :=
  (p.1.2.val q, p.2.2.val q)

theorem readAt_continuous (q : ℕ) : Continuous (readAt (k := k) (ℓ := ℓ) q) := by
  have hc : Continuous (fun x : State k ℓ => x.2.val q) :=
    (continuous_apply q).comp (continuous_subtype_val.comp continuous_snd)
  exact (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)

def residueGram (q : ℕ) [NeZero q] (x y : State k ℓ) : ModSq k q :=
  gramAt q (readAt q (x,y))

theorem residueGram_encode (q : ℕ) [NeZero q] (x y : Space k ℓ) (u v : Axis k ℓ → ℤ) :
    residueGram q (encode x u) (encode y v) = Coding.gram q u v := by
  ext a b
  simp [residueGram, gramAt, readAt, reduce, encode, integerPoint, record, Matrix.mul_apply, Coding.gram]

local instance (θ : Frequency h) : NeZero (commonDen θ) := ⟨(commonDen_pos θ).ne'⟩

variable (M : Equations k h)

def finiteWave (θ : Frequency h) (p : State k ℓ × State k ℓ) :=
  arithmeticPhase M θ (residueGram (commonDen θ) p.1 p.2)

def realWave (β : Fin h → ℝ) (p : State k ℓ × State k ℓ) :=
  wave (pairing (pencil (realFamily M) β) (realMatrix p.1) (realMatrix p.2))

def kernelWave (z : Spectrum h) (p : State k ℓ × State k ℓ) :=
  realWave M z.2 p * finiteWave M z.1 p

private theorem discrete_continuous (q : ℕ) (f : Digits k ℓ q × Digits k ℓ q → ℂ) :
    Continuous (f ∘ readAt q) :=
  (continuous_of_discreteTopology (f := f)).comp (readAt_continuous q)

theorem finiteWave_continuous (θ : Frequency h) :
    Continuous (finiteWave (ℓ := ℓ) M θ) :=
  discrete_continuous (commonDen θ)
    (fun p => arithmeticPhase M θ (gramAt (commonDen θ) p))

theorem realWave_continuous :
    Continuous (Function.uncurry (realWave (ℓ := ℓ) M)) := by
  change Continuous (fun p : (Fin h → ℝ) × (State k ℓ × State k ℓ) => realWave M p.1 p.2)
  simp only [realWave, pairing_eq, Matrix.mul_apply, Matrix.transpose_apply, realMatrix,
    Coding.matrix, Matrix.of_apply, observe, pencil, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  apply continuous_wave.comp
  fun_prop

theorem kernelWave_continuous (z : Spectrum h) : Continuous (kernelWave (ℓ := ℓ) M z) :=
  ((realWave_continuous M).comp (continuous_const.prodMk continuous_id)).mul
    (finiteWave_continuous M z.1)

private theorem joint_measurable {S : Type*} [MetricSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S]
    (f : Frequency h → S → ℂ) (g : (Fin h → ℝ) → S → ℂ)
    (hf : ∀ θ, Continuous (f θ)) (hg : Continuous (Function.uncurry g)) :
    Measurable (fun p : Spectrum h × S => g p.1.2 p.2 * f p.1.1 p.2) := by
  have h : Measurable (Function.uncurry f) :=
    measurable_from_prod_countable_right fun θ => (hf θ).measurable
  exact (hg.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).mul
    (h.comp (measurable_fst.fst.prodMk measurable_snd))

theorem kernelWave_measurable :
    Measurable (Function.uncurry (kernelWave (ℓ := ℓ) M)) :=
  joint_measurable (finiteWave M) (realWave M)
    (finiteWave_continuous M) (realWave_continuous M)

theorem kernelWave_norm (z : Spectrum h) (p : State k ℓ × State k ℓ) :
    ‖kernelWave M z p‖ = 1 := by
  rw [kernelWave, norm_mul, finiteWave, phase_norm, realWave, norm_wave, one_mul]

abbrev Marked (k ℓ : ℕ) := State k ℓ × Bool

def kernel (ℓ : ℕ) (z : Spectrum h) : BoundedContinuousFunction (Marked k ℓ × Marked k ℓ) ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun p =>
    if p.1.2 = true ∧ p.2.2 = true then (kernelWave M z (p.1.1,p.2.1)).re else 0, by
    let b : Bool × Bool → ℝ := fun p => if p.1 = true ∧ p.2 = true then 1 else 0
    have hc : Continuous fun p : Marked k ℓ × Marked k ℓ =>
        b (p.1.2,p.2.2) * (kernelWave M z (p.1.1,p.2.1)).re :=
      ((continuous_of_discreteTopology (f := b)).comp
        (continuous_fst.snd.prodMk continuous_snd.snd)).mul
        (Complex.continuous_re.comp ((kernelWave_continuous M z).comp
          (continuous_fst.fst.prodMk continuous_snd.fst)))
    simpa only [b, ite_mul, one_mul, zero_mul] using hc⟩


def weight (k ℓ : ℕ) : BoundedContinuousFunction (State k ℓ) ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => gaussian (realMatrix x), by
    simp only [gaussian, pairing_eq, Matrix.mul_apply, Matrix.transpose_apply, realMatrix,
      Coding.matrix, Matrix.of_apply, observe]
    fun_prop⟩

theorem weight_pos (x : State k ℓ) : 0 < weight k ℓ x := Real.exp_pos _

theorem score_pos (m : ProbabilityMeasure (State k ℓ)) : 0 < score (weight k ℓ) m := by
  have hi : Integrable (fun x => weight k ℓ x) (m : Measure (State k ℓ)) :=
    Integrable.of_bound (weight k ℓ).continuous.aestronglyMeasurable ‖weight k ℓ‖
      (Eventually.of_forall fun x => (weight k ℓ).norm_coe_le_norm x)
  exact integral_exp_pos (f := fun x => -pairing 1 (realMatrix x) (realMatrix x) / 2) hi

/-- Rectangular coordinates prior to evaluation of characters. The
identities for the real matrices are required on the row domain only. -/
structure Rectangle (k ℓ b q : ℕ) [NeZero q] (E : Set (Row ℓ)) (μ : Measure (Row ℓ))
    (C : ℝ) (m : ProbabilityMeasure (State k ℓ)) (r s : Fin k) where
  S : Type
  [meas : MeasurableSpace S]
  α : ProbabilityMeasure S
  left : Input S k ℓ b q → State k ℓ
  right : Input S k ℓ b q → State k ℓ
  ml : Measurable left
  mr : Measurable right
  dl : (m : Measure (State k ℓ)) ≤ ENNReal.ofReal C •
    (source (α : Measure S) μ (Columns b k q)).map left
  dr : (m : Measure (State k ℓ)) ≤ ENNReal.ofReal C •
    (source (α : Measure S) μ (Columns b k q)).map right
  X : S → Mat k ℓ
  Y : S → Mat k ℓ
  rowLeft : ∀ a i x, x ∈ E → realMatrix (left (a,i,x)) = replaceRow (X a) r x
  rowRight : ∀ c j y, y ∈ E → realMatrix (right (c,j,y)) = replaceRow (Y c) s y
  H : ModSq b q
  unit : IsUnit H
  P : S → Middle k b q
  Q : S → Middle k b q
  L : S → S → Columns b k q → ModSq k q
  R : S → S → Columns b k q → ModSq k q
  gram : ∀ a c i j x y, x ∈ E → y ∈ E →
    residueGram q (left (a,i,x)) (right (c,j,y)) =
      shifted H (P a) (Q c) (L a c) (R a c) i j

attribute [instance] Rectangle.meas

variable {q : ℕ} {E : Set (Row ℓ)} {μ : ProbabilityMeasure (Row ℓ)}
    {C : ℝ} {m : ProbabilityMeasure (State k ℓ)}

theorem rows_ae (hE : MeasurableSet E)
    (hμ : (μ : Measure (Row ℓ)) = (volume E)⁻¹ • volume.restrict E) :
    ∀ᵐ x ∂(μ : Measure (Row ℓ)), x ∈ E := by
  rw [hμ]
  rw [ae_iff, Measure.smul_apply, ae_iff.mp (ae_restrict_mem hE), smul_zero]

def Rectangle.coordinates [NeZero q] {r s : Fin k}
    (Z : Rectangle k ℓ b q E (μ : Measure (Row ℓ)) C m r s)
    (z : Spectrum h) (hq : q = commonDen z.1)
    (hE : MeasurableSet E)
    (hμ : (μ : Measure (Row ℓ)) = (volume E)⁻¹ • volume.restrict E) :
    Coordinates M b q (μ : Measure (Row ℓ)) C m z (kernelWave M z) r s where
  S := Z.S
  α := Z.α
  left := Z.left
  right := Z.right
  ml := Z.ml
  mr := Z.mr
  dl := Z.dl
  dr := Z.dr
  H := Z.H
  unit := Z.unit
  X := Z.X
  Y₀ := Z.Y
  P := Z.P
  Q := Z.Q
  L := Z.L
  R := Z.R
  formula := by
    subst q
    filter_upwards [rows_ae hE hμ] with y hy
    filter_upwards [rows_ae hE hμ] with x hx
    intro a c i j
    rw [kernelWave, realWave, Z.rowLeft _ _ _ hx, Z.rowRight _ _ _ hy,
      finiteWave, Z.gram _ _ _ _ _ _ hx hy]
    rfl

variable (A : Domain k ℓ)

/-- Every quotient admits the indicated real rows and free residue blocks. -/
def Rectangles (b : ℕ) (E : Set (Row ℓ)) (μ : ProbabilityMeasure (Row ℓ)) (C : ℝ) : Prop :=
  ∀ j q [NeZero q] r s, Nonempty (Rectangle k ℓ b q E (μ : Measure (Row ℓ)) C
    ((coding A).level j) r s)

def levelLaws (hE : MeasurableSet E)
    (hμ : (μ : Measure (Row ℓ)) = (volume E)⁻¹ • volume.restrict E)
    (Z : Rectangles A b E μ C) :
    LevelLaws M b (μ : Measure (Row ℓ)) C (coding A).level (kernel M ℓ) where
  W := kernelWave M
  measurable := kernelWave_measurable M
  bounded z p := (kernelWave_norm M z p).le
  marked _ _ := rfl
  coordinates := by
    intro j z q _ hq r s
    obtain ⟨R⟩ := Z j q r s
    exact ⟨R.coordinates M z hq hE hμ⟩

theorem levelLaws_represents (hE : MeasurableSet E)
    (hμ : (μ : Measure (Row ℓ)) = (volume E)⁻¹ • volume.restrict E)
    (Z : Rectangles A b E μ C) :
    (coding A).Represents (levelLaws M A hE hμ Z) := by
  intro z q _ hq x hx y hy u v
  subst q
  change kernelWave M z (encode x u, encode y v) = _
  dsimp only [kernelWave, finiteWave, realWave]
  rw [realMatrix_encode hx, realMatrix_encode hy, residueGram_encode]

/-- Concrete lattice, weak limits, and marked kernel. Only the geometric
domain, finite projections of the target law and rectangular decompositions
of the unmarked levels are needed as measure-theoretic inputs. -/
def gridLimits (hm : (coding A).Matches m)
    (hE : MeasurableSet E) (hp : volume E ≠ 0) (hf : volume E ≠ ⊤)
    (hμ : (μ : Measure (Row ℓ)) = (volume E)⁻¹ • volume.restrict E)
    (hC : 0 ≤ C) (Z : Rectangles A b E μ C) :
    GridLimits M b (coding A).lists m (kernel M ℓ) :=
  (coding A).limits hm hE hp hf hμ hC (levelLaws M A hE hμ Z)
    (levelLaws_represents M A hE hμ Z)


section Application

open FiniteBorsuk.GroupSlices

variable {X : Type*} [MeasurableSpace X]
    {G : Type*} [MeasurableSpace G] [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [BorelSpace G]

/-- The conditional finite stage using the compact state, all the integer
lifts of the chosen residues and the actual mixed Fourier kernel. -/
theorem stage_from_rectangles {q t J D : ℕ} {c : ℝ}
    {B : Fin J → Mat (rows q t) (rows q t)} {M : Equations (rows q t) h}
    (hM : (kernelMatrix B).PosSemidef)
    (hI : (1 : Mat (rows q t) (rows q t)) ∈ Submodule.span ℝ (Set.range B))
    (hr : (kernelMatrix B).rank ≤ rankBase q ^ t)
    (hh : 0 < h) (hd : h ≤ (q+1)^(2*t))
    (hp : Pivots (realFamily M) D) (hD : 0 < D)
    (hspan : ∀ j, B j ∈ Submodule.span ℝ (Set.range (realFamily M)))
    (A : Domain (rows q t) (cols q t)) (h₀ : 0 ∉ A.region)
    {m : ProbabilityMeasure (State (rows q t) (cols q t))} (hm : (coding A).Matches m)
    {E : Set (Row (cols q t))} {μ : ProbabilityMeasure (Row (cols q t))}
    (hE : MeasurableSet E) (he : volume E ≠ 0) (hf : volume E ≠ ⊤)
    (hμ : (μ : Measure (Row (cols q t))) = (volume E)⁻¹ • volume.restrict E)
    (hC : 0 ≤ C) (Z : Rectangles A (cols q t - 2*rows q t) E μ C)
    (η : ℕ → Measure G) [∀ j, IsFiniteMeasure (η j)]
    (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]
    (σ : Measure X) [IsProbabilityMeasure σ]
    (κ : Measure (X × X)) [IsProbabilityMeasure κ]
    {π : G × X → State (rows q t) (cols q t)}
    (hπ : MeasurePreserving π (ρ.prod σ) (m : Measure (State (rows q t) (cols q t))))
    (hlocal : ∀ U : Set G, IsOpen U → 1 ∈ U →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, a ≤ (η j).real U)
    (hcap : ∀ᵐ a ∂ρ, ∀ F : Set X, MeasurableSet F → κ (F ×ˢ F) = 0 →
      (∫ x in F, weight _ _ (π (a,x)) ∂σ) ≤
        2 * Real.exp (-(c * ((svCount q t : ℝ) * cols q t))) *
          ∫ x, weight _ _ (π (a,x)) ∂σ)
    (hinv : ∀ P : ProbabilityMeasure (Marked (rows q t) (cols q t)),
      P.map Prod.fst = m → Integrable (pair (kernel M (cols q t)) P) (spectral h) → ∀ j,
        (∫ a, ∫ p, density P (π (a.1,p.1)) * density P (π (a.2,p.2))
          ∂κ ∂coupling ρ (η j)) =
          ∫ z, (cutoff h j).indicator (pair (kernel M (cols q t)) P) z ∂spectral h) :
    Stage q t c := by
  exact stage_from_grids hM hI hr hh hd hp hD hspan (coding A).lists
    ((coding A).nonzero h₀) (weight _ _) (fun y => (weight_pos y).le)
    ((coding A).gaussian_weight (fun _ => rfl)) (score_pos m)
    (gridLimits M A hm hE he hf hμ hC Z)
    η ρ σ κ hπ hlocal hcap hinv

end Application

end FiniteBorsuk.MatrixModel.Pivot.Mesh
