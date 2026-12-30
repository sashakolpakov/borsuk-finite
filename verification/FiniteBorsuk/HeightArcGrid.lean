module

public import FiniteBorsuk.HeightArcDuality
public import FiniteBorsuk.HeightArcSpace

/-!
The one-coordinate operations on a disjoint family of cubes. Piecewise
assembly preserves the computed operator bounds, with no cost for the
number of cubes.
-/
@[expose] public noncomputable section
open MeasureTheory Set Filter Metric
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.HeightArc.Smooth
open Height

structure Grid (x : Space) (s h : ℝ) where
  cells : Finset Corner
  pos : 0 < h
  disjoint : Set.PairwiseDisjoint (↑cells) (fun a => cube a h)
  inside : ∀ a ∈ cells, cube a h ⊆ closedBall x (radius s)

variable {s h d : ℝ} {x : Space} {K : Kernel1}

def Grid.region (D : Grid x s h) := ⋃ a ∈ D.cells, cube a h

structure OnGrid (D : Grid x s h) (f : Space → ℂ) : Prop where
  measurable : Measurable f
  bounded : ∃ b : ℝ, ∀ z, ‖f z‖ ≤ b
  zero : ∀ z ∉ D.region, f z = 0

variable {D : Grid x s h} {f g : Space → ℂ}

theorem OnGrid.ball (hf : OnGrid D f) : BallWeight x s f := by
  refine ⟨hf.measurable,hf.bounded,fun z hz => hf.zero z ?_⟩
  intro h
  obtain ⟨a,ha,hz'⟩ := Set.mem_iUnion₂.mp h
  exact hz (D.inside a ha hz')

theorem Grid.integral_split (D : Grid x s h)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {F : Space → X}
    (hi : Integrable F) (hz : ∀ z ∉ D.region, F z = 0) :
    (∫ z, F z) = ∑ a ∈ D.cells, ∫ z in cube a h, F z := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact integral_biUnion_finset D.cells (fun a _ => measurable_cube a h) D.disjoint
    (fun _ _ => hi.integrableOn)

def Grid.action (D : Grid x s h) (i : Fin 9) (K : Kernel1) (f : Space → ℂ) (z : Space) :=
  ∑ a ∈ D.cells, (cube a h).indicator (lineOp a h i K f) z

theorem Grid.action_cell (D : Grid x s h) (i : Fin 9) (K : Kernel1) (f : Space → ℂ)
    {a : Corner} (ha : a ∈ D.cells) {z : Space} (hz : z ∈ cube a h) :
    D.action i K f z = lineOp a h i K f z := by
  rw [Grid.action,Finset.sum_eq_single_of_mem a ha,Set.indicator_of_mem hz]
  intro b hb hba
  exact Set.indicator_of_notMem (fun hy =>
    Set.disjoint_left.mp (D.disjoint hb ha hba) hy hz) _

theorem Grid.action_zero (D : Grid x s h) (i : Fin 9) (K : Kernel1) (f : Space → ℂ)
    (z : Space) (hz : z ∉ D.region) : D.action i K f z = 0 :=
  Finset.sum_eq_zero fun a ha => Set.indicator_of_notMem
    (fun he => hz (Set.mem_iUnion₂.mpr ⟨a,ha,he⟩)) _

theorem OnGrid.action (hf : OnGrid D f) (i : Fin 9) (hk : Rows h d K) :
    OnGrid D (D.action i K f) := by
  refine ⟨Finset.measurable_fun_sum D.cells (fun a _ =>
    (line_measurable a i hk hf.measurable).indicator (measurable_cube a h)),?_,D.action_zero i K f⟩
  obtain ⟨_,hb⟩ := hf.bounded
  obtain ⟨c,hc⟩ := line_bound D.pos hk hb
  refine ⟨max c 0,fun z => ?_⟩
  by_cases hz : z ∈ D.region
  · obtain ⟨a,ha,hz'⟩ := Set.mem_iUnion₂.mp hz
    rw [D.action_cell i K f ha hz']
    exact (hc _ _ _ hz').trans (le_max_left _ _)
  rw [D.action_zero _ _ _ _ hz,norm_zero]
  exact le_max_right _ _

theorem OnGrid.sq_split (hf : OnGrid D f) :
    lpNorm f 2 volume^2 = ∑ a ∈ D.cells, ∫ z in cube a h, ‖f z‖^2 := by
  rw [norm_sq hf.measurable.aestronglyMeasurable]
  exact D.integral_split hf.ball.sq (fun z hz => by simp [hf.zero z hz])

theorem OnGrid.action_norm (hf : OnGrid D f) (i : Fin 9) (hk : Rows h d K) :
    lpNorm (D.action i K f) 2 volume ≤ d * lpNorm f 2 volume := by
  obtain ⟨_,hb⟩ := hf.bounded
  apply le_of_sq_le_sq _ (mul_nonneg hk.nonneg lpNorm_nonneg)
  rw [(hf.action i hk).sq_split,mul_pow,hf.sq_split,Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  refine le_trans ?_ (line_energy a i D.pos hk hf.measurable hb)
  exact le_of_eq (setIntegral_congr_fun (measurable_cube _ _) fun z hz =>
    by rw [D.action_cell _ _ _ ha hz])

def Grid.average (D : Grid x s h) (i : Fin 9) := D.action i (meanK h)
def Grid.primitive (D : Grid x s h) (i : Fin 9) := D.action i (primK h)

theorem OnGrid.average (hf : OnGrid D f) (i : Fin 9) : OnGrid D (D.average i f) :=
  hf.action i (mean_rows D.pos)

theorem OnGrid.primitive (hf : OnGrid D f) (i : Fin 9) : OnGrid D (D.primitive i f) :=
  hf.action i (prim_rows D.pos)

theorem OnGrid.mean_norm (hf : OnGrid D f) (i : Fin 9) :
    lpNorm (D.average i f) 2 volume ≤ lpNorm f 2 volume := by
  simpa only [Grid.average,one_mul] using hf.action_norm i (mean_rows D.pos)

theorem OnGrid.primitive_norm (hf : OnGrid D f) (i : Fin 9) :
    lpNorm (D.primitive i f) 2 volume ≤ h/2 * lpNorm f 2 volume :=
  hf.action_norm i (prim_rows D.pos)

theorem OnGrid.mean_preserves (hf : OnGrid D f) (i : Fin 9) {a : Corner} (ha : a ∈ D.cells) :
    (∫ z in cube a h, D.average i f z) = ∫ z in cube a h, f z := by
  obtain ⟨_,hb⟩ := hf.bounded
  refine Eq.trans ?_ (line_preserves a i D.pos hf.measurable hb)
  exact setIntegral_congr_fun (measurable_cube _ _) fun _ hz => D.action_cell i _ _ ha hz

def Grid.Flat (D : Grid x s h) (I : Finset (Fin 9)) (f : Space → ℂ) :=
  ∀ a ∈ D.cells, ∀ z ∈ cube a h, ∀ w ∈ cube a h, (∀ j ∉ I, z j = w j) → f z = f w

theorem Grid.flat_empty (D : Grid x s h) (f : Space → ℂ) : D.Flat ∅ f := by
  intro a _ z _ w _ he
  have e : z = w := by ext j; exact he j (Finset.notMem_empty _)
  rw [e]

theorem Grid.Flat.add {I : Finset (Fin 9)} (hF : D.Flat I f) (i : Fin 9) :
    D.Flat (insert i I) (D.average i f) := by
  intro a ha z hz w hw he
  rw [Grid.average,D.action_cell i _ _ ha hz,D.action_cell i _ _ ha hw]
  refine setIntegral_congr_fun measurableSet_Ico fun r hr => ?_
  have e : f (put i z r) = f (put i w r) := by
    apply hF a ha _ (put_cube hz hr) _ (put_cube hw hr)
    intro j hj
    by_cases h : j = i
    · subst j
      simp
    rw [put_other h,put_other h]
    exact he j (by simp [h,hj])
  simp only [meanK,e]

end FiniteBorsuk.HeightArc.Smooth
