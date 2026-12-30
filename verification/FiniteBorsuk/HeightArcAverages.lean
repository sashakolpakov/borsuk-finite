module

public import FiniteBorsuk.HeightArcExchange

/-!
Frequency integration of the one-axis identity. Each coordinate costs
its own L² norm on the opposite ball. The total of those nine norms
is bounded by three times the outer radius times the old L² norm.
-/
@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.HeightArc.Smooth
open Height

variable {s h : ℝ} {x y : Space} {D : Grid x s h} {f g : Space → ℂ}

def pairing (f g : Space → ℂ) := ∫ t, localIntegral f g t

theorem pairing_comm (f g : Space → ℂ) : pairing f g = pairing g f := by
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  unfold localIntegral
  refine Eq.trans ?_ (integral_prod_swap (μ:=volume) (ν:=volume)
    (fun p : Space × Space => osc (t*⟪p.1,p.2⟫)*g p.1*f p.2))
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only [Prod.swap]
  rw [real_inner_comm]
  ring

theorem local_measurable (hf : Measurable f) (hg : Measurable g) :
    Measurable (localIntegral f g) := by
  let G := fun (t : ℝ) (p : Space × Space) =>
    osc (t*⟪p.1,p.2⟫) * f p.1 * g p.2
  have h : Measurable (Function.uncurry G) := by
    unfold Function.uncurry G osc
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right (f:=G) (ν:=volume)).measurable

structure Position (s : ℝ) (x y : Space) : Prop where
  pos : 0 < s
  perp : ⟪x,y⟫ = 0
  xlo : 1/3 ≤ ‖x‖ - radius s
  ylo : 1/3 ≤ ‖y‖ - radius s
  xhi : ‖x‖ + radius s ≤ 101/100
  yhi : ‖y‖ + radius s ≤ 101/100

theorem Position.swap (p : Position s x y) : Position s y x :=
  ⟨p.pos,(real_inner_comm _ _).trans p.perp,p.ylo,p.xlo,p.yhi,p.xhi⟩

theorem Position.of_shell (hs : 0 < s) (hs' : s ≤ 1/10^9)
    (hp : ⟪x,y⟫ = 0) (hx : 1/2 ≤ ‖x‖) (hx' : ‖x‖ ≤ 1)
    (hy : 1/2 ≤ ‖y‖) (hy' : ‖y‖ ≤ 1) : Position s x y :=
  ⟨hs,hp,by unfold radius; linarith,by unfold radius; linarith,
    by unfold radius; linarith,by unfold radius; linarith⟩

theorem local_integrable (p : Position s x y)
    (hf : BallWeight x s f) (hg : BallWeight y s g) :
    Integrable (localIntegral f g) := by
  have he : Accept (radius s) (fun _ => 1) (volume.real (closedBall (0:E) (radius s))) :=
    fun _ => Or.inl (by rw [one_mul])
  have h := (local_weighted hf hg p.pos p.xlo p.ylo p.perp measurable_const
    (fun _ => zero_le_one) measureReal_nonneg he).1
  rw [← integrable_norm_iff (local_measurable hf.measurable hg.measurable).aestronglyMeasurable]
  simpa only [one_mul] using h

theorem coord_cost (p : Position s x y) (hg : BallWeight y s g) :
    (∑ i : Fin 9, lpNorm (coordinate i g) 2 volume) ≤
      3 * (101/100) * lpNorm g 2 volume := by
  have h : (∑ i : Fin 9, lpNorm (coordinate i g) 2 volume ^ 2) ≤
      (101/100)^2 * lpNorm g 2 volume ^ 2 := by
    have e (i : Fin 9) := norm_sq (μ:=volume) (hg.coord i).measurable.aestronglyMeasurable
    simp_rw [e,norm_sq hg.measurable.aestronglyMeasurable]
    rw [← integral_finsetSum _ (fun i _ => (hg.coord i).sq), ← integral_const_mul]
    apply integral_mono (integrable_finsetSum _ (fun i _ => (hg.coord i).sq))
      (hg.sq.const_mul _)
    intro z
    simp only [coordinate,norm_mul,mul_pow,Complex.norm_real,← Finset.sum_mul,
      ← EuclideanSpace.norm_sq_eq]
    by_cases h : g z = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ((hg.coord_bound h).trans p.yhi) _) (sq_nonneg _)
  have u := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 9 => (1:ℝ))
    (fun i => lpNorm (coordinate i g) 2 volume)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one] at u
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) lpNorm_nonneg)
  exact u.trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 9)).trans_eq (by ring))

def fee (s h : ℝ) (f : Space → ℂ) :=
  (2 * Real.pi) * (50*s^6) * (h/2) * lpNorm f 2 volume

theorem fee_nonneg (f : Space → ℂ) (s : ℝ) (hp : 0 < h) : 0 ≤ fee s h f := by
  unfold fee
  exact mul_nonneg (by positivity) lpNorm_nonneg

theorem OnGrid.difference (p : Position s x y) (hf : OnGrid D f) (hg : BallWeight y s g)
    (i : Fin 9) : ‖pairing f g - pairing (D.average i f) g‖ ≤
      fee s h f * lpNorm (coordinate i g) 2 volume := by
  rw [pairing,pairing,← integral_sub (local_integrable p hf.ball hg)
    (local_integrable p (hf.average i).ball hg)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have e (t : ℝ) : ‖localIntegral f g t - localIntegral (D.average i f) g t‖ =
      (2*Real.pi) * (|t| * ‖localIntegral (D.primitive i f) (coordinate i g) t‖) := by
    rw [hf.fourier_difference hg i t,norm_mul,norm_neg,norm_mul,norm_mul,norm_mul,
      Complex.norm_real,Complex.norm_real,Complex.norm_I,Complex.norm_two,Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_eq_abs]
    ring
  simp_rw [e]
  rw [integral_const_mul]
  have h := (local_moment (hf.primitive i).ball (hg.coord i) p.pos p.xlo p.ylo p.perp).2
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hf.primitive_norm i) (by positivity : 0 ≤ 50*s^6))
      lpNorm_nonneg) (by positivity : 0 ≤ 2*Real.pi)).trans_eq ?_
  unfold fee
  ring

end FiniteBorsuk.HeightArc.Smooth
