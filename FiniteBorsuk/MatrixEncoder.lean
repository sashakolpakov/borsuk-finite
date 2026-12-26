module

public import FiniteBorsuk.MatrixResidueLaw
public import FiniteBorsuk.MatrixRealBox
public import FiniteBorsuk.MatrixBoundary
public import FiniteBorsuk.MatrixRescaling

/-!
# The real box, its dilation and the law of its finite observations

Only the compatible compact group readings are supplied. The box
and its volume estimates, the state map and the matching law are
constructed from the two independent inputs.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Classical ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

attribute [local instance] residueTopology residueDiscrete stateMetric stateMeas
local instance (j : ℕ) : NeZero j.factorial := ⟨(j.factorial_pos).ne'⟩

variable {k ℓ : ℕ}

theorem realBox_positive (hk : 0 < k) (hℓ : 256*k ≤ ℓ) :
    0 < volume (Gauss.realBox k ℓ) := by
  by_contra! h
  have hm := Gauss.realBox_mass _ _ hk hℓ
  rw [measureReal_def, Gauss.iid_ac _ (nonpos_iff_eq_zero.mp h), ENNReal.toReal_zero] at hm
  norm_num at hm

/-- The real component of the grid can be built for every prescribed
nonempty family of finite residue sets. -/
theorem scaled_domain (hk : 0 < k) (hℓ : 256*k ≤ ℓ)
    (S : ∀ j, Finset (Digits k ℓ j)) (hS : ∀ j, (S j).Nonempty) :
    ∃ (R : ℝ) (A : Domain k ℓ), 0 < R ∧ 0 ∉ A.region ∧ A.residues = S ∧
      ∀ x, x ∈ A.region ↔ R • x ∈ Gauss.realBox k ℓ := by
  obtain ⟨R, hr, hb⟩ := Gauss.realBox_bound k ℓ
  let s := (fun x : Space k ℓ => R • x) ⁻¹' Gauss.realBox k ℓ
  have hp : 0 < ℓ := by omega
  obtain ⟨_, h₀, hm, hv, hn, hu⟩ :=
    Gauss.scaled_region (S := s) (Gauss.realBox_compact k ℓ) (realBox_positive hk hℓ)
      hr (fun _ => Iff.rfl) (Gauss.realBox_nonzero k ℓ hk hp)
      (Gauss.rowDomain_boundary hp) hb
  exact ⟨R, ⟨s,hm,hu,hn,hv,S,hS⟩, hr, h₀, rfl, fun _ => Iff.rfl⟩

variable {G : Type*} [MeasurableSpace G] [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [BorelSpace G] {A : Domain k ℓ}

/-- The real factor is normalized by R. The compact factor is recorded
at all factorial precisions. -/
structure Encoder (A : Domain k ℓ) (G : Type*) [Group G] [TopologicalSpace G] extends
    Readings A G where
  compatible : ∀ a, (fun j => read j a) ∈ coherent k ℓ

namespace Encoder

variable (D : Encoder A G) (R : ℝ)

def point (z : G × Space k ℓ) : State k ℓ :=
  (fun i => Set.projIcc (-1) 1 (by norm_num) ((R⁻¹ • z.2) i),
    ⟨_, D.compatible z.1⟩)

section
omit [MeasurableSpace G] [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G]

theorem continuous_point : Continuous (D.point R) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.subtype_mk ?_ _)
  · exact continuous_projIcc.comp
      ((continuous_apply i).comp (show Continuous (fun z : G × Space k ℓ => R⁻¹ • z.2) by fun_prop))
  · exact continuous_pi fun j => (D.continuous j).comp continuous_fst

theorem observe_point (hR : 0 < R)
    (he : ∀ x, x ∈ A.region ↔ R • x ∈ Gauss.realBox k ℓ) (j : ℕ) (a : G) :
    ∀ᵐ x ∂Gauss.uniform (Gauss.realBox k ℓ),
      observe j (D.point R (a,x)) = (R⁻¹ • x, visible (D.read j a)) := by
  have hm := (Gauss.realBox_compact k ℓ).measurableSet
  have h : ∀ᵐ x ∂Gauss.uniform (Gauss.realBox k ℓ), x ∈ Gauss.realBox k ℓ := by
    rw [Gauss.uniform, ae_iff, Measure.smul_apply, ae_iff.mp (ae_restrict_mem hm), smul_zero]
  filter_upwards [h] with x hx
  have hu : R⁻¹ • x ∈ A.region := (he _).mpr (by rwa [smul_inv_smul₀ hR.ne'])
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [observe, point, Set.projIcc_of_mem _ (abs_le.mp (A.bound _ hu i))]

theorem point_scale (hR : 0 < R)
    (he : ∀ x, x ∈ A.region ↔ R • x ∈ Gauss.realBox k ℓ) (a : G) :
    ∀ᵐ x ∂Gauss.uniform (Gauss.realBox k ℓ),
      R • realMatrix (D.point R (a,x)) = Coding.matrix x := by
  filter_upwards [D.observe_point R hR he 0 a] with x hx
  rw [realMatrix, hx]
  ext i j
  simp only [Coding.matrix, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  exact mul_inv_cancel_left₀ hR.ne' _

end

theorem matching (hk : 0 < k) (hℓ : 256*k ≤ ℓ) (hR : 0 < R)
    (he : ∀ x, x ∈ A.region ↔ R • x ∈ Gauss.realBox k ℓ)
    (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]
    [IsProbabilityMeasure (Gauss.uniform (Gauss.realBox k ℓ))]
    {m : ProbabilityMeasure (State k ℓ)}
    (hp : MeasurePreserving (D.point R) (ρ.prod (Gauss.uniform (Gauss.realBox k ℓ)))
      (m : Measure (State k ℓ))) : (coding A).Matches m := by
  have hu := Gauss.uniform_scale (Gauss.realBox_compact _ _)
    (realBox_positive hk hℓ) hR A.measurable he
  exact D.toReadings.matches_grid ρ _ hu hp (D.observe_point R hR he)

end Encoder

end FiniteBorsuk.MatrixModel.Pivot.Mesh
