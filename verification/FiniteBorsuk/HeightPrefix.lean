import FiniteBorsuk.HeightOneStep

/-!
An arithmetic prefix has finitely many children. Each child has one
real field of fine-cell densities. Here the old mass is the minimum
of the integral over a parent cell and the threshold times its volume.
The new mass and the good-center test both use the uniform child law.
-/
noncomputable section
open MeasureTheory Set Filter PointCount PointCount.Scales Truncation
open scoped Classical
namespace FiniteBorsuk.Height

variable {ι : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def refinedMean (i : ℕ) (f : Space → ι → ℝ) : ℝ :=
  (∑ j, ∫ x, min (f x j) (c (i+1))) / Fintype.card ι

def oldMean (i : ℕ) (f : Space → ι → ℝ) : ℝ :=
  ∑ u ∈ active (invR i), min
    ((∑ j, ∫ x in box (invR i) u, f x j) / Fintype.card ι) (c i * r i ^ 9)

def goodCenters (i : ℕ) (f : Space → ι → ℝ) : Set Space :=
  accepted (draw ι (s i)) Prod.snd (spatial f) i

theorem compact_goodCenters (i : ℕ) {f : Space → ι → ℝ} (hf : Measurable (Function.uncurry f)) :
    IsCompact (goodCenters i f) :=
  accepted_compact i (continuous_rate (s_pos i) hf)

theorem test_goodCenters {i : ℕ} {f : Space → ι → ℝ} (hf : Measurable (Function.uncurry f))
    {x : Space} (hx : x ∈ goodCenters i f) :
    x ∈ core (r i) ∧
      502/1000 ≤ (∑ j, (volume.real (Metric.ball (0:Space) (s i)))⁻¹ *
        volume.real (high f j ∩ Metric.ball x (s i))) / Fintype.card ι := by
  obtain ⟨u,_,hu⟩ := mem_iUnion₂.mp hx
  rw [← draw_rate (s_pos i) hf]
  exact ⟨hu.1.1,hu.2⟩

omit [Nonempty ι] in
theorem first_avg {s : ℝ} (hs : 0 < s) (f : ι → ℝ) :
    (∫ p, f p.1 ∂draw ι s) = (∑ j, f j) / Fintype.card ι := by
  have := displacement_prob hs
  rw [draw,integral_fun_fst f,probReal_univ,one_smul,uniform_avg]

theorem prefix_step {i : ℕ} (hi : i < 16) {f : Space → ι → ℝ}
    (hf : Measurable (Function.uncurry f))
    (h : ∀ x j, f x j ∈ Icc (0:ℝ) 1)
    (support : ∀ x j, f x j ≠ 0 → ∃ y ∈ shell, dist x y ≤ 3*r (i+1)) :
    refinedMean i f / V ≤ oldMean i f / V +
      (c (i+1)-c i) * (volume.real (goodCenters i f) / V) + Cells.missed i := by
  have hp : IsProbabilityMeasure (draw ι (s i)) := draw_prob (s_pos i)
  have mf : Measurable (Function.uncurry (spatial f)) :=
    hf.comp (measurable_fst.prodMk measurable_snd.fst)
  have bound := one_step hi measurable_snd mf (fun x p => h x p.1)
    (draw_inside (ι := ι) (s_pos i)) (fun x p => support x p.1)
  have eq : (∑ u ∈ active (invR i),
      (pieces (draw ι (s i)) Prod.snd (spatial f) i u).old) = oldMean i f := by
    apply Finset.sum_congr rfl
    intro u _
    simp only [pieces,cell,spatial]
    rw [first_avg (s_pos i) (fun j => ∫ x in box (invR i) u, f x j),box,
      cube_volume _ (show 0 ≤ (invR i : ℝ)⁻¹ from (r_pos i).le)]
    rfl
  rw [eq] at bound
  rw [refinedMean,← first_avg (s_pos i) (fun j => ∫ x, min (f x j) (c (i+1)))]
  exact bound

end FiniteBorsuk.Height
