import FiniteBorsuk.RealSharpCylinder
import FiniteBorsuk.RealSharpCircle

/-! The first compactness step for arbitrary sublists, with order
domination and the character conclusion for independent sublists. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped Classical NNReal
namespace FiniteBorsuk.RealSharp.System.Cylinder
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]
attribute [local instance] primeFact ambientMetric ambientMeas integralBorel

local instance nonempty₁ : Nonempty Ambient := ⟨(toCube 0,0)⟩

private theorem extract {R P : ℕ → FiniteMeasure Ambient} {μ : FiniteMeasure Ambient}
    (hR : Tendsto R atTop (𝓝 μ))
    (h : ∀ n, (P n : Measure Ambient) ≤ (R n : Measure Ambient)) :
    ∃ Q : FiniteMeasure Ambient, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (P ∘ φ) atTop (𝓝 Q) := by
  obtain ⟨m,φ,hφ,hm⟩ := CompactSpace.tendsto_subseq fun n => (P n).normalize
  have hb : ∀ᶠ n in atTop, (P (φ n)).mass ∈ Icc 0 (μ.mass+1) := by
    filter_upwards [(hR.mass.comp hφ.tendsto_atTop).eventually
      (gt_mem_nhds (show μ.mass < μ.mass+1 by simp))] with n hn
    refine ⟨zero_le, le_trans ?_ hn.le⟩
    exact ENNReal.toNNReal_mono (measure_ne_top _ _) (h (φ n) univ)
  obtain ⟨a,_,ψ,hψ,ha⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := μ.mass+1)).tendsto_subseq'
    hb.frequently
  refine ⟨a • m.toFiniteMeasure,φ ∘ ψ,hφ.comp hψ,?_⟩
  have ht := ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp
    (hm.comp hψ.tendsto_atTop)
  exact (ha.smul ht).congr' (Eventually.of_forall fun n =>
    (P (φ (ψ n))).self_eq_mass_smul_normalize.symm)

private theorem limit_le {R P : ℕ → FiniteMeasure Ambient} {μ Q : FiniteMeasure Ambient}
    (hR : Tendsto R atTop (𝓝 μ)) (hP : Tendsto P atTop (𝓝 Q))
    (h : ∀ n, (P n : Measure Ambient) ≤ (R n : Measure Ambient)) :
    (Q : Measure Ambient) ≤ (μ : Measure Ambient) := by
  let D (n : ℕ) : FiniteMeasure Ambient := ⟨(R n : Measure Ambient) - (P n : Measure Ambient),
    inferInstance⟩
  have he (n) : D n + P n = R n := Subtype.ext (Measure.sub_add_cancel_of_le (h n))
  obtain ⟨T,φ,hφ,ht⟩ := extract (P := D) hR (fun _ => Measure.sub_le)
  have ha : T + Q = μ := tendsto_nhds_unique
    ((ht.add (hP.comp hφ.tendsto_atTop)).congr'
      (Eventually.of_forall fun n => he (φ n))) (hR.comp hφ.tendsto_atTop)
  rw [← ha]
  exact Measure.le_add_left le_rfl

variable {C : Set IntegralSpace} {T : ∀ r, Finset (Box r)}

theorem order {r : ℕ} (A B : Finset (Box r)) (h : A ⊆ B) :
    (rescale (empirical A) C : Measure Ambient) ≤ (rescale (empirical B) C : Measure Ambient) := by
  have hm : (Measure.count.restrict (A : Set (Box r))).map point ≤
      (Measure.count.restrict (B : Set (Box r))).map point :=
    Measure.map_mono (Measure.restrict_mono (Finset.coe_subset.mpr h) le_rfl)
      (measurable_of_countable point)
  intro U
  simp only [rescale,empirical,FiniteMeasure.toMeasure_mk,Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm U) (zero_le)) (zero_le)

theorem subsequence (hc : IsClopen C) (h : ∀ r, T r ⊆ list C r) :
    ∃ Q : FiniteMeasure Ambient, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => rescale (empirical (T (φ n))) C) atTop (𝓝 Q) :=
  extract (P := fun r => rescale (empirical (T r)) C) (cylinder_limit hc)
    (fun r => order _ _ (h r))

theorem dominated (hc : IsClopen C) (h : ∀ r, T r ⊆ list C r)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {Q : FiniteMeasure Ambient}
    (hQ : Tendsto (fun n => rescale (empirical (T (φ n))) C) atTop (𝓝 Q)) :
    (Q : Measure Ambient) ≤ (target C : Measure Ambient) :=
  limit_le ((cylinder_limit hc).comp hφ) hQ (fun n => order _ _ (h (φ n)))

def independent {r : ℕ} (A : Finset (Box r)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, (∑ i, (x i : ℤ) * (y i : ℤ) : ℤ) ≠ 0

def sample {r : ℕ} (A : Finset (Box r)) (ha : independent A) : Series.Sample :=
  ⟨r+1,Nat.succ_pos _,side r,fun i hi => by
    rw [side,Finset.mem_Icc] at hi
    rw [abs_le]
    exact_mod_cast hi,A,ha⟩

theorem empirical_eq (C : Set IntegralSpace) {r : ℕ} (A : Finset (Box r)) (ha : independent A) :
    (sample A ha).empirical (uniformIntegral.real C * volume.real shell)⁻¹ =
      rescale (empirical A) C := by
  have hp : @Series.Sample.point _ (sample A ha) = (point (r:=r)) := by
    funext x
    refine Prod.ext ?_ rfl
    funext i
    exact (Set.projIcc_of_mem (by norm_num) (((sample A ha).point x).1 i).prop).symm
  apply Subtype.ext
  simp only [Series.Sample.empirical,FiniteMeasure.toMeasure_mk,rescale,empirical,hp,smul_smul]
  rw [← ENNReal.ofReal_mul (by positivity)]
  have he : (sample A ha).N = r+1 := rfl
  rw [he,div_eq_mul_inv]
  simp only [mul_inv]
  rw [mul_assoc,mul_comm (volume.real shell)⁻¹]
  rfl

/-- The first limit in the exact cylinder normalization, along any
converging sequence of independent subsets. -/
theorem first_limit (hc : IsClopen C) (h : ∀ r, T r ⊆ list C r)
    (hi : ∀ r, independent (T r)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {Q : FiniteMeasure Ambient}
    (hQ : Tendsto (fun n => rescale (empirical (T (φ n))) C) atTop (𝓝 Q)) :
    (Q : Measure Ambient) ≤ (target C : Measure Ambient) ∧ Series.Zero Q := by
  refine ⟨dominated hc h hφ hQ,?_⟩
  have hv := shell_vol
  refine Series.circle (fun n => sample (T (φ n)) (hi _)) ?_
    (C := (uniformIntegral.real C * volume.real shell)⁻¹) (by positivity) ?_
  · exact tendsto_atTop_mono (f:=φ) (fun _ => Nat.le_succ _) hφ
  · exact hQ.congr' (Eventually.of_forall fun n => (empirical_eq C _ _).symm)

end FiniteBorsuk.RealSharp.System.Cylinder
