import FiniteBorsuk.RealSharpRiemann

/-! Arbitrary radii, including those not used in the primitive sieve.
Work at radius N = r+1. Applying the mesh theorem at radius cN
and modulus cq, with offset ca, gives exactly the q-grid at radius N.
Thus the Riemann sum does not require any relation of N to q. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped Classical
namespace FiniteBorsuk.RealSharp.System.Cylinder
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]
attribute [local instance] primeFact ambientMetric ambientMeas
  integralBorel residueTopology residueDiscrete digitsMetric digitsOpen

def side (r : ℕ) : Finset ℤ := Finset.Icc (-((r+1 : ℕ):ℤ)) (r+1:ℕ)
abbrev Box (r : ℕ) := Fin d → ↥(side r)

variable {r : ℕ}
def integer (x : Box r) : Fin d → ℤ := fun i => x i
def coord (x : Box r) : Fin d → ℝ := fun i => (integer x i : ℝ) / (r+1:ℕ)

def all (r : ℕ) : Finset (Box r) := Finset.univ.filter fun x => coord x ∈ shell

def mult := 8*d * modulus 0
theorem mult_pos : 0 < mult := by
  simpa [mult,radius] using radius_pos 0 0

theorem scaled (r : ℕ) : (radius 0 r : ℤ) = (mult : ℤ) * (r+1:ℕ) := by
  simp only [radius,mult,Nat.cast_mul]

private theorem in_side (v : ℤ) :
    (mult : ℤ) * v ∈ interval 0 r ↔ v ∈ side r := by
  have hc : 0 < (mult : ℤ) := by exact_mod_cast mult_pos
  rw [interval,side,Finset.mem_Icc,Finset.mem_Icc,scaled,← mul_neg,
    mul_le_mul_iff_right₀ hc,mul_le_mul_iff_right₀ hc]

def enlarge (x : Box r) : InBox 0 r :=
  fun i => ⟨mult * (integer x i), (in_side _).mpr (x i).prop⟩

theorem enlarge_injective : Function.Injective (enlarge (r := r)) := by
  intro x y he
  funext i
  apply Subtype.ext
  have hc : (mult : ℤ) ≠ 0 := by exact_mod_cast mult_pos.ne'
  exact mul_left_cancel₀ hc (congrArg Subtype.val (congrFun he i))

theorem coord_eq (x : Box r) : meshPoint (enlarge x) = coord x := by
  funext i
  change (((mult : ℤ) * integer x i : ℤ) : ℝ) / (radius 0 r : ℝ) = _
  have hs : radius 0 r = mult * (r+1) := rfl
  rw [hs,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr mult_pos.ne')]
  rfl

/-- Riemann sum at radius r+1 in any one residue class. -/
theorem residue (q : ℕ) (hq : 0 < q) (a : Fin d → ℤ)
    (g : (Fin d → ℝ) → ℝ) (hg : Continuous g) :
    Tendsto (fun r => ((q:ℝ)/(r+1:ℕ))^d *
      ∑ x ∈ (all r).filter (fun x => ∀ i, (q:ℤ) ∣ integer x i - a i), g (coord x))
      atTop (𝓝 (∫ x in shell, g x)) := by
  refine (mesh_limit 0 _ (Nat.mul_pos mult_pos hq) (fun i => mult * a i) shell
    shell_measurable (fun _ hx => shell_bound hx) shell_null g hg).congr' ?_
  filter_upwards with r
  have hs : radius 0 r = mult * (r+1) := rfl
  have hv : ((mult * q : ℕ):ℝ) / radius 0 r = (q:ℝ) / (r+1:ℕ) := by
    rw [hs,Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr mult_pos.ne')]
  rw [hv]
  apply congrArg (_ * ·)
  symm
  refine Finset.sum_bij (fun x _ => enlarge x) ?_ (fun _ _ _ _ h => enlarge_injective h) ?_
    (fun x _ => congrArg g (coord_eq x).symm)
  · intro x hx
    simp only [all,Finset.mem_filter,Finset.mem_univ,true_and] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · change meshPoint (enlarge x) ∈ shell
      rw [coord_eq]
      exact hx.1
    intro i
    change ((mult*q : ℕ):ℤ) ∣ mult * integer x i - mult * a i
    rw [Nat.cast_mul,← mul_sub]
    exact mul_dvd_mul_left _ (hx.2 i)
  · intro y hy
    obtain ⟨_,hm,ha⟩ := Finset.mem_filter.mp hy
    have hl (i) : ∃ b : ℤ, raw y i = mult * (a i + q*b) := by
      obtain ⟨b,hb⟩ := ha i
      rw [Nat.cast_mul] at hb
      refine ⟨b,?_⟩
      change raw y i - mult * a i = _ at hb
      rw [mul_add,← mul_assoc,← hb]
      ring
    choose b hb using hl
    let x : Box r := fun i => ⟨a i + q*b i,(in_side _).mp (by rw [← hb]; exact (y i).prop)⟩
    have he : enlarge x = y := funext fun i => Subtype.ext (hb i).symm
    refine ⟨x,?_,he⟩
    simp only [all,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨?_,fun i => ⟨b i,?_⟩⟩
    · rw [← coord_eq,he]
      exact hm
    · change a i + q*b i - a i = _
      ring

end FiniteBorsuk.RealSharp.System.Cylinder
