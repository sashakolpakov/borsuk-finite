module

public import FiniteBorsuk.HeightArcAverages

/-!
The scalar cube estimate of Section 7.2 in the original nine axes.
The function at each output point is prescribed only by the integral
of its input over that cube. No smoothness at cube faces is needed.
-/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.HeightArc.Smooth
open Height

variable {s h : ℝ} {x y : Space} {D : Grid x s h} {D' : Grid y s h}
  {f f' g g' : Space → ℂ}

structure Projected (D : Grid x s h) (f f' : Space → ℂ) : Prop where
  zero : ∀ z ∉ D.region, f' z = 0
  value : ∀ a ∈ D.cells, ∀ z ∈ cube a h,
    f' z = (∫ w in cube a h, f w) / (h:ℂ)^9

private theorem sweep (p : Position s x y) (hf : OnGrid D f) (hg : BallWeight y s g)
    (I : Finset (Fin 9)) :
    ∃ u, OnGrid D u ∧ D.Flat I u ∧
      (∀ a ∈ D.cells, (∫ z in cube a h, u z) = ∫ z in cube a h, f z) ∧
      lpNorm u 2 volume ≤ lpNorm f 2 volume ∧
      ‖pairing f g - pairing u g‖ ≤
        fee s h f * ∑ i ∈ I, lpNorm (coordinate i g) 2 volume := by
  induction I using Finset.induction_on with
  | empty => exact ⟨f,hf,D.flat_empty f,fun _ _ => rfl,le_rfl,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨u,hu,flat,he,hn,he'⟩ := ih
    refine ⟨D.average i u,hu.average i,flat.add i,
      fun a ha => (hu.mean_preserves i ha).trans (he a ha),(hu.mean_norm i).trans hn,?_⟩
    have hpos := D.pos
    have fee_le : fee s h u ≤ fee s h f := mul_le_mul_of_nonneg_left hn (by positivity)
    rw [Finset.sum_insert hi,add_comm,mul_add]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (pairing u g) _).trans (add_le_add he' ?_)
    exact (hu.difference p hg i).trans (mul_le_mul_of_nonneg_right fee_le lpNorm_nonneg)

private theorem flat_unique {u : Space → ℂ} (hu : OnGrid D u)
    (hF : D.Flat Finset.univ u)
    (he : ∀ a ∈ D.cells, (∫ z in cube a h, u z) = ∫ z in cube a h, f z)
    (hp : Projected D f f') : u = f' := by
  funext z
  by_cases hz : z ∈ D.region
  · obtain ⟨a,ha,hz⟩ := Set.mem_iUnion₂.mp hz
    have eq : EqOn u (fun _ => u z) (cube a h) :=
      fun w hw => hF a ha w hw z hz fun i hi => (hi (Finset.mem_univ i)).elim
    have hn : (h:ℂ) ≠ 0 := by exact_mod_cast D.pos.ne'
    rw [hp.value a ha z hz,← he a ha,setIntegral_congr_fun (measurable_cube _ _) eq,
      setIntegral_const,cube_volume _ D.pos.le,Complex.real_smul,Complex.ofReal_pow,
      eq_div_iff (pow_ne_zero _ hn),mul_comm]
  rw [hu.zero z hz,hp.zero z hz]

theorem smooth_side (p : Position s x y) (hf : OnGrid D f) (hg : BallWeight y s g)
    (hp : Projected D f f') :
    OnGrid D f' ∧ lpNorm f' 2 volume ≤ lpNorm f 2 volume ∧
    ‖pairing f g - pairing f' g‖ ≤ 500*h*s^6*lpNorm f 2 volume*lpNorm g 2 volume := by
  obtain ⟨u,hu,hF,he,hn,ht⟩ := sweep p hf hg Finset.univ
  have eq := flat_unique hu hF he hp
  subst u
  refine ⟨hu,hn,(ht.trans (mul_le_mul_of_nonneg_left (coord_cost p hg)
    (fee_nonneg _ _ D.pos))).trans ?_⟩
  have hpos := mul_nonneg (mul_nonneg (mul_nonneg D.pos.le (pow_nonneg p.pos.le 6))
    (lpNorm_nonneg (f:=f) (μ:=volume) (p:=2))) (lpNorm_nonneg (f:=g) (μ:=volume) (p:=2))
  unfold fee
  nlinarith only [mul_le_mul_of_nonneg_right Real.pi_lt_d4.le hpos,hpos]

/-- Unnormalized scalar estimate. Both families may include arbitrary
boundary cubes provided the whole cubes fit inside the enlarged balls. -/
theorem cube_smoothing (p : Position s x y)
    (hf : OnGrid D f) (hg : OnGrid D' g)
    (hp : Projected D f f') (hq : Projected D' g g') :
    ‖pairing f g - pairing f' g'‖ ≤ 1000*h*s^6*lpNorm f 2 volume*lpNorm g 2 volume := by
  obtain ⟨hf',hn,he⟩ := smooth_side p hf hg.ball hp
  have he' := (smooth_side p.swap hg hf'.ball hq).2.2
  rw [pairing_comm g f',pairing_comm g' f'] at he'
  refine (norm_sub_le_norm_sub_add_norm_sub _ (pairing f' g) _).trans
    ((add_le_add he he').trans ?_)
  have hpos := D.pos
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn
    (mul_nonneg (by positivity : 0 ≤ 500*h*s^6) lpNorm_nonneg))).trans_eq ?_
  ring

end FiniteBorsuk.HeightArc.Smooth
