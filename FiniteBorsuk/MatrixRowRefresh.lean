module

public import FiniteBorsuk.MatrixRowLaw

/-!
# Uniform domination after row resampling

The matrix and the extra row form a single larger cube. Swapping
the designated row and the extra row is an involution of its axes.
This makes the new matrix uniform even when the row index is chosen
differently at the two endpoints.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped Classical ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

variable {k ℓ : ℕ}

private abbrev Index (k ℓ : ℕ) := Axis k ℓ ⊕ Fin ℓ

private def switch (r : Fin k) : Index k ℓ → Index k ℓ
  | .inl a => if a.1 = r then .inr a.2 else .inl a
  | .inr j => .inl (r,j)

private theorem switch_twice (r : Fin k) :
    Function.Involutive (switch (ℓ := ℓ) r) := by
  rintro (⟨i,j⟩|j)
  · by_cases h : i = r <;> simp [switch,h]
  · simp [switch]

private theorem reindex {ι : Type} [Fintype ι] (e : Equiv.Perm ι) :
    MeasurePreserving (fun (X : ι → ℝ) i => X (e i)) volume volume := by
  have he : (fun (X : ι → ℝ) i => X (e i)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm) := by
    funext X i
    have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => ℝ) X (e i)
    rw [e.symm_apply_apply] at h
    exact h.symm
  rw [he]
  exact volume_measurePreserving_piCongrLeft _ _

private def swapRow (r : Fin k) (p : Space k ℓ × Row ℓ) : Space k ℓ × Row ℓ :=
  (fun a => if a.1 = r then p.2 a.2 else p.1 a, WithLp.toLp 2 fun j => p.1 (r,j))

private theorem swapRow_volume (ℓ : ℕ) (r : Fin k) :
    MeasurePreserving (swapRow (ℓ := ℓ) r)
      ((volume : Measure (Space k ℓ)).prod volume)
      ((volume : Measure (Space k ℓ)).prod volume) := by
  let e : Equiv.Perm (Index k ℓ) := ⟨switch r, switch r, switch_twice r, switch_twice r⟩
  have h₁ := (MeasurePreserving.id (volume : Measure (Space k ℓ))).prod
    (PiLp.volume_preserving_ofLp (Fin ℓ))
  have h₂ := (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Index k ℓ => ℝ)).comp h₁
  have h₃ := (volume_measurePreserving_sumPiEquivProdPi (fun _ : Index k ℓ => ℝ)).comp
    ((reindex e).comp h₂)
  have h₄ := ((MeasurePreserving.id (volume : Measure (Space k ℓ))).prod
    (PiLp.volume_preserving_toLp (Fin ℓ))).comp h₃
  refine h₄.congr ?_ (Eventually.of_forall fun p => ?_)
  · refine Measurable.prodMk (Measurable.of_eval fun a => ?_) ?_
    · by_cases h : a.1 = r <;> simp only [h,↓reduceIte] <;> fun_prop
    · exact (PiLp.volume_preserving_toLp (Fin ℓ)).measurable.comp
        (Measurable.of_eval fun j => (measurable_pi_apply (r,j)).comp measurable_fst)
  · refine Prod.ext (funext fun a => ?_) rfl
    change Sum.elim p.1 (WithLp.ofLp p.2) (switch r (.inl a)) = _
    by_cases h : a.1 = r <;> simp [switch,swapRow,h]

private theorem swapRow_maps (r : Fin k) {p : Space k ℓ × Row ℓ}
    (hp : p ∈ cubeSet (Axis k ℓ) ×ˢ rowBox ℓ) :
    swapRow r p ∈ cubeSet (Axis k ℓ) ×ˢ rowBox ℓ := by
  constructor
  · intro a _
    by_cases h : a.1 = r
    · simpa only [swapRow,h,↓reduceIte] using hp.2 a.2 (Set.mem_univ _)
    · simpa only [swapRow,h,↓reduceIte] using hp.1 a (Set.mem_univ _)
  · exact fun j _ => hp.1 (r,j) (Set.mem_univ _)

private theorem swapRow_preimage (ℓ : ℕ) (r : Fin k) :
    swapRow r ⁻¹' (cubeSet (Axis k ℓ) ×ˢ rowBox ℓ) = cubeSet (Axis k ℓ) ×ˢ rowBox ℓ := by
  ext p
  refine ⟨fun hp => ?_, swapRow_maps r⟩
  have he : swapRow r (swapRow r p) = p := by
    refine Prod.ext (funext fun a => ?_) ?_
    · obtain ⟨i,j⟩ := a
      by_cases h : i = r <;> simp [swapRow,h]
    · ext j
      simp [swapRow]
  exact he ▸ swapRow_maps r (p := swapRow r p) hp

private theorem swapRow_law (ℓ : ℕ) (r : Fin k) :
    MeasurePreserving (swapRow r)
      ((cubeLaw k ℓ : Measure (Space k ℓ)).prod (rowLaw ℓ : Measure (Row ℓ)))
      ((cubeLaw k ℓ : Measure (Space k ℓ)).prod (rowLaw ℓ : Measure (Row ℓ))) := by
  have h := (swapRow_volume ℓ r).restrict_preimage
    ((cubeSet_measurable (Axis k ℓ)).prod (rowBox_measurable ℓ))
  rw [swapRow_preimage] at h
  rw [cubeLaw_eq, Gauss.uniform, rowLaw_eq, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_restrict]
  exact (h.smul_measure _).smul_measure _

theorem refresh_preserving (ℓ : ℕ) (r : Fin k) :
    MeasurePreserving (refresh r)
      ((cubeLaw k ℓ : Measure (Space k ℓ)).prod (rowLaw ℓ : Measure (Row ℓ)))
      (cubeLaw k ℓ : Measure (Space k ℓ)) := by
  have hf : MeasurePreserving Prod.fst
      ((cubeLaw k ℓ : Measure (Space k ℓ)).prod (rowLaw ℓ : Measure (Row ℓ)))
      (cubeLaw k ℓ : Measure (Space k ℓ)) := measurePreserving_fst
  have hu : ∀ᵐ X ∂(cubeLaw k ℓ : Measure (Space k ℓ)), X ∈ cubeSet (Axis k ℓ) := by
    rw [cubeLaw_eq, Gauss.uniform, ae_iff, Measure.smul_apply,
      ae_iff.mp (ae_restrict_mem (cubeSet_measurable _)), smul_zero]
  have h := hf.comp (swapRow_law ℓ r)
  refine h.congr (refresh_measurable ℓ r) ?_
  filter_upwards [h.quasiMeasurePreserving.ae hu] with p hp
  funext a
  exact (congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) (hp a (Set.mem_univ _)))).symm

theorem Domain.row_domination (A : Domain k ℓ) (r : Fin k) :
    Gauss.uniform A.region ≤ ENNReal.ofReal A.rowCost •
      ((cubeLaw k ℓ : Measure (Space k ℓ)).prod (rowLaw ℓ : Measure (Row ℓ))).map (refresh r) := by
  have hsub : A.region ⊆ cubeSet (Axis k ℓ) :=
    fun x hx i _ => abs_le.mp (A.bound x hx i)
  have hp : volume A.region ≠ 0 := fun he => by
    have := A.positive
    rw [measureReal_def, he, ENNReal.toReal_zero] at this
    exact lt_irrefl _ this
  have h₀ : volume (cubeSet (Axis k ℓ)) ≠ 0 := by rw [cubeSet_volume]; positivity
  have ht : volume (cubeSet (Axis k ℓ)) ≠ ⊤ := by rw [cubeSet_volume]; finiteness
  have he : ENNReal.ofReal A.rowCost = (volume A.region)⁻¹ * volume (cubeSet (Axis k ℓ)) :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hp) ht)
  rw [(refresh_preserving ℓ r).map_eq, cubeLaw_eq, Gauss.uniform, Gauss.uniform, he,
    smul_smul, mul_assoc, ENNReal.mul_inv_cancel h₀ ht, mul_one]
  apply Measure.le_iff.mpr
  intro s _
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_mono_set volume hsub s) _

end FiniteBorsuk.MatrixModel.Pivot.Mesh
