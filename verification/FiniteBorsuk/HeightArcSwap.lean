module

public import FiniteBorsuk.HeightArcPrimitive
public import FiniteBorsuk.HeightCubes

/-!
A one-coordinate exchange preserves the product of a height cube
and its corresponding coordinate interval. This allows all the
one-dimensional identities to be used with exactly the half-open
cubes of the stated scale.
-/
@[expose] public noncomputable section
open MeasureTheory Set WithLp Filter
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.HeightArc.Smooth
open Height

def put (i : Fin 9) (z : Space) (r : ℝ) :=
  z + EuclideanSpace.single i (r-z i)

@[simp] theorem put_self (i : Fin 9) (z : Space) (r : ℝ) : put i z r i = r := by
  simp [put]

theorem put_other {i j : Fin 9} (h : j ≠ i) (z : Space) (r : ℝ) :
    put i z r j = z j := by
  simp [put,h]

@[simp] theorem put_same (i : Fin 9) (z : Space) : put i z (z i) = z := by
  simp [put]

theorem put_inner (i : Fin 9) (z w : Space) (r : ℝ) :
    ⟪put i z r,w⟫ = ⟪z,w⟫ + (r-z i)*w i := by
  rw [put,inner_add_left,EuclideanSpace.inner_single_left]
  simp

theorem put_replace (i : Fin 9) (z : Space) (r t : ℝ) :
    put i (put i z t) r = put i z r := by
  ext j
  by_cases h : j = i
  · subst j
    simp
  · rw [put_other h,put_other h,put_other h]

theorem put_cube {a : Corner} {h : ℝ} {z : Space} {i : Fin 9} {r : ℝ}
    (hz : z ∈ cube a h) (hr : r ∈ Ico (a i) (a i+h)) : put i z r ∈ cube a h := by
  apply cube_iff.mpr
  intro j
  by_cases e : j = i
  · subst j
    rwa [put_self]
  · rw [put_other e]
    exact cube_iff.mp hz j

abbrev Coord := Fin 8 → ℝ
def splitAxis (i : Fin 9) : Space ≃ᵐ ℝ × Coord :=
  (MeasurableEquiv.toLp 2 (Fin 9 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 9 => ℝ) i)

theorem split_vol (i : Fin 9) : MeasurePreserving (splitAxis i) :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 9 => ℝ) i).comp
    (PiLp.volume_preserving_ofLp (Fin 9))

def switch : (ℝ × Coord) × ℝ ≃ᵐ (ℝ × Coord) × ℝ :=
  MeasurableEquiv.prodComm.trans
    (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

theorem switch_vol : MeasurePreserving switch :=
  ((measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure Coord) volume).symm
    MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp
        Measure.measurePreserving_swap)

def exchange (i : Fin 9) : Space × ℝ ≃ᵐ Space × ℝ :=
  ((splitAxis i).prodCongr (MeasurableEquiv.refl ℝ)).trans
    (switch.trans ((splitAxis i).symm.prodCongr (MeasurableEquiv.refl ℝ)))

theorem exchange_apply (i : Fin 9) (z : Space) (r : ℝ) :
    exchange i (z,r) = (put i z r, z i) := by
  apply Prod.ext
  · apply (splitAxis i).injective
    change splitAxis i ((splitAxis i).symm (r,(splitAxis i z).2)) = splitAxis i (put i z r)
    rw [MeasurableEquiv.apply_symm_apply]
    refine Prod.ext (put_self i z r).symm ?_
    funext j
    exact (put_other (i.succAbove_ne j) z r).symm
  · rfl

theorem measurable_put (i : Fin 9) : Measurable (Function.uncurry (put i)) := by
  have h : Function.uncurry (put i) = fun p => (exchange i p).1 :=
    funext fun ⟨z,r⟩ => (congrArg Prod.fst (exchange_apply i z r)).symm
  rw [h]
  exact (exchange i).measurable.fst

theorem exchange_vol (a : Corner) (h : ℝ) (i : Fin 9) :
    MeasurePreserving (exchange i)
      ((volume.restrict (cube a h)).prod (volume.restrict (Ico (a i) (a i+h))))
      ((volume.restrict (cube a h)).prod (volume.restrict (Ico (a i) (a i+h)))) := by
  have hv : MeasurePreserving (exchange i) :=
    (((split_vol i).symm (splitAxis i)).prod (MeasurePreserving.id volume)).comp
      (switch_vol.comp ((split_vol i).prod (MeasurePreserving.id volume)))
  let D := cube a h ×ˢ Ico (a i) (a i+h)
  have eq : exchange i ⁻¹' D = D := by
    ext ⟨z,r⟩
    rw [Set.mem_preimage,exchange_apply]
    constructor
    · intro he
      have hz : z ∈ cube a h := by simpa only [put_replace,put_same] using put_cube he.1 he.2
      have hr := cube_iff.mp he.1 i
      rw [put_self] at hr
      exact ⟨hz,hr⟩
    · intro he
      exact ⟨put_cube he.1 he.2,cube_iff.mp he.1 i⟩
  have hv' := hv.restrict_preimage ((measurable_cube a h).prod
    (show MeasurableSet (Ico (a i) (a i+h)) from measurableSet_Ico))
  rw [eq] at hv'
  rw [Measure.prod_restrict]
  exact hv'

theorem exchange_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {a : Corner} {h : ℝ} {i : Fin 9} {F : Space × ℝ → X}
    (hF : Integrable F
      ((volume.restrict (cube a h)).prod (volume.restrict (Ico (a i) (a i+h))))) :
    (∫ z in cube a h, ∫ r in Ico (a i) (a i+h), F (z,r)) =
      ∫ z in cube a h, ∫ r in Ico (a i) (a i+h), F (put i z r,z i) := by
  have hv := exchange_vol a h i
  rw [← integral_prod F hF, ← hv.integral_comp' F]
  refine (integral_prod _ (hv.integrable_comp_of_integrable hF)).trans ?_
  simp only [Function.comp_apply,exchange_apply]

end FiniteBorsuk.HeightArc.Smooth
