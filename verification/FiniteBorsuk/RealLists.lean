module

public import FiniteBorsuk.RealGrid
public import FiniteBorsuk.RealKernel

/-!
# Marked compactification of the actual scalar lattice

The first coordinate records x/N in a fixed cube. The remaining
coordinates record the same x as a vector over the profinite integers.
We allow the zeroth level of the congruence conditions to be empty of
primes. The asymptotic conclusion only depends on the limiting laws.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology Finite44 FiniteBorsuk.Transfer
open scoped Classical
namespace FiniteBorsuk.RealTransfer.System

attribute [local instance] primeFact boolMetric

abbrev Cube := Fin 9 → Set.Icc (-1 : ℝ) 1
abbrev Ambient := Cube × (Fin 9 → ScalarRing)

abbrev ambientMetric : MetricSpace Ambient := TopologicalSpace.metrizableSpaceMetric Ambient
attribute [local instance] ambientMetric
abbrev ambientMeas : MeasurableSpace Ambient := borel Ambient
attribute [local instance] ambientMeas
instance ambientBorel : BorelSpace Ambient := ⟨rfl⟩

def realPart (x : Ambient) : Vec := fun i => (x.1 i).val

theorem continuous_realPart : Continuous realPart :=
  continuous_pi fun i => continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)

def realKernel (c : ℝ) : Kernels Ambient :=
  kernel c realPart Prod.snd continuous_realPart continuous_snd

variable (A : System 9)

def indexEquiv (j r : ℕ) :
    Fin ((A.lattice j r).card - 1 + 1) ≃ ↥(A.lattice j r) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, Nat.sub_add_cancel (A.lattice_pos j r)])

def grid (j r : ℕ) : Fin ((A.lattice j r).card - 1 + 1) ↪ (Fin 9 → ↥(interval j r)) :=
  (A.indexEquiv j r).toEmbedding.trans (Function.Embedding.subtype _)

def realBox (j r : ℕ) (i : Fin ((A.lattice j r).card - 1 + 1)) : Cube := fun l =>
  ⟨((A.grid j r i l : ℤ) : ℝ) / radius j r, by
    have h := in_box (A.grid j r i l).val (A.grid j r i l).prop
    apply abs_le.mp
    rw [abs_div, abs_of_nonneg (show 0 ≤ (radius j r : ℝ) from Nat.cast_nonneg _)]
    exact (div_le_one (Nat.cast_pos.mpr (radius_pos j r))).mpr h⟩

def lists : Lists Ambient Vec where
  size j r := (A.lattice j r).card - 1
  point j r i := (A.realBox j r i, fun l => ((A.grid j r i l : ℤ) : ScalarRing))
  vector j r i l := ((A.grid j r i l : ℤ) : ℝ)

theorem nonzero (j r : ℕ) (i : Fin (A.lists.size j r + 1)) : A.lists.vector j r i ≠ 0 := by
  intro h
  have hz (l : Fin 9) : (A.grid j r i l).val = 0 := by
    exact_mod_cast (show ((A.grid j r i l : ℤ) : ℝ) = 0 from congrFun h l)
  have ha : (radius j r : ℤ)^2 ≤ 4 * normSq (fun l => (A.grid j r i l).val) :=
    (Finset.mem_filter.mp (A.indexEquiv j r i).prop).2.1
  have hzero : normSq (fun l => (A.grid j r i l).val) = 0 := by
    simp [normSq, hz]
  rw [hzero, mul_zero] at ha
  exact (pow_pos (show (0 : ℤ) < radius j r by exact_mod_cast radius_pos j r) 2).not_ge ha

theorem detects (j r : ℕ) (i k : Fin (A.lists.size j r + 1))
    (h : dot (A.lists.vector j r i) (A.lists.vector j r k) ≠ 0) :
    (∑ l, (A.grid j r i l : ℤ) * (A.grid j r k l : ℤ) : ℤ) ≠ 0 := by
  intro he
  apply h
  have ht := congrArg (fun z : ℤ => (z : ℝ)) he
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at ht
  exact ht

theorem density_cost (c : ℝ) (hc : 0 ≤ c) (j r : ℕ) :
    c * (radius j r : ℝ)^9 / (A.lists.size j r + 1 : ℕ) ≤ c * (16 * modulus j : ℝ)^9 := by
  have h : (A.lists.size j r + 1) = (A.lattice j r).card :=
    Nat.sub_add_cancel (A.lattice_pos j r)
  rw [h, div_le_iff₀ (Nat.cast_pos.mpr (A.lattice_pos j r))]
  have hs : ((↑(r+1 : ℕ) : ℝ)^9) ≤ (A.lattice j r).card := by
    exact_mod_cast A.lattice_card j r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
  unfold radius
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_assoc]

variable {μ : ProbabilityMeasure Ambient} {c D : ℝ}

/-- Only the convergence of the laws and the major bound on the limiting
laws are still required for the two-limit estimate. -/
def boxes (hc : 0 ≤ c) (level : ℕ → ProbabilityMeasure Ambient)
    (hr : ∀ j, Tendsto (fullList A.lists j) atTop (𝓝 (level j)))
    (hj : Tendsto level atTop (𝓝 μ))
    (hm : ∀ ν, (ν = μ ∨ ∃ j, ν = level j) →
      ∀ P : ProbabilityMeasure (Ambient × Bool), P.map Prod.fst = ν →
      ∀ᵐ z ∂Measure.count.prod volume, ‖pair (realKernel c) P z‖ ≤ mixedBound D z) :
    Boxes A.lists (realKernel c) μ where
  N := radius
  pos := radius_pos
  grows := radius_tendsto
  S := interval
  box _ _ _ := in_box _
  grid := A.grid
  detects := A.detects
  c := c
  hc := hc
  B j := c * (16 * modulus j : ℝ)^9
  hB _ := by positivity
  size := A.density_cost c hc
  entries j r := kernel_entries c realPart Prod.snd continuous_realPart continuous_snd
    (radius j r) (A.lists.point j r) (A.grid j r) (fun _ _ => rfl) (fun _ _ => rfl)
  level := level
  riemann := hr
  congruence := hj
  D := D
  major ν hν P hP := ⟨(kernel_pair_measurable c realPart Prod.snd continuous_realPart
    continuous_snd P).aestronglyMeasurable, hm ν hν P hP⟩

end FiniteBorsuk.RealTransfer.System
