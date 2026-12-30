import FiniteBorsuk.HeightDigits
import PointCount.PrefixMeans
import PointCount.PrefixTotals

/-!
The principal kernel on the two new arithmetic digits, with the
normalization used in the comparison of the joint mass in Section 7.2.
Only its two constant means enter the union bound.
-/

noncomputable section
open PointCount SieveData Prefix
open scoped Classical
namespace FiniteBorsuk.Height

variable {ι : Type} [Fintype ι]

theorem avg_sub (f g : ι → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  rw [avg,avg,avg,Finset.sum_sub_distrib,sub_div]

theorem avg_right (f : ι → ℝ) (a : ℝ) :
    avg (fun i => f i * a) = avg f * a := by
  unfold avg
  rw [← Finset.sum_mul,div_mul_eq_mul_div]

theorem avg_swap (f : ι → ι → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg fun i => f i j) := by
  unfold avg
  rw [← Finset.sum_div,Finset.sum_comm,Finset.sum_div]

structure Coupling (ι : Type) [Fintype ι] where
  K : ι → ι → ℝ
  lam : ℝ
  nn : ∀ i j, 0 ≤ K i j
  mass : 1/2 ≤ lam
  row : ∀ i, avg (K i) = lam
  col : ∀ j, avg (fun i => K i j) = lam

namespace Coupling
variable (p : Coupling ι)

def total (f : ι → ι → ℝ) := avg fun i => avg fun j => p.K i j * f i j

theorem mono {f g : ι → ι → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    p.total f ≤ p.total g :=
  avg_le fun i => avg_le fun j => mul_le_mul_of_nonneg_left (h i j) (p.nn i j)

theorem sub (f g : ι → ι → ℝ) :
    p.total (fun i j => f i j - g i j) = p.total f - p.total g := by
  unfold total
  simp_rw [mul_sub,avg_sub]

theorem left (f : ι → ℝ) :
    p.total (fun i _ => f i) = p.lam * avg f := by
  unfold total
  simp_rw [avg_right,p.row,avg_mul]

theorem right (g : ι → ℝ) :
    p.total (fun _ j => g j) = p.lam * avg g := by
  unfold total
  rw [avg_swap]
  simp_rw [avg_right,p.col,avg_mul]

variable [Nonempty ι]

theorem const (c : ℝ) : p.total (fun _ _ => c) = p.lam * c :=
  (p.left (fun _ => c)).trans (by rw [avg_const])

theorem joint {v : ℝ} (a b : ι → ℝ) (m : ι → ι → ℝ)
    (ha : avg a ≤ 498/1000*v) (hb : avg b ≤ 498/1000*v)
    (bound : ∀ i j, 999/1000*v - a i - b j ≤ m i j) :
    p.lam * (3/1000*v) ≤ p.total m := by
  have lower := p.mono (f := fun i j => 999/1000*v - a i - b j) (g := m) bound
  rw [p.sub (fun i _ => 999/1000*v - a i) (fun _ j => b j),p.left,p.right,avg_sub,
    avg_const,← mul_sub] at lower
  have nn := (by norm_num : (0:ℝ) ≤ 1/2).trans p.mass
  exact (mul_le_mul_of_nonneg_left (by linarith only [ha,hb]) nn).trans lower

end Coupling

theorem code_sum (m : ℕ) (f : Param → ℕ) :
    (∑ i : Tags m, f (digits i)) = ((Prefix.box 0 m).map f).sum := by
  have h : (codes m 7).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (codes_mem x)
  rw [Prefix.box,List.map_map,← List.sum_toFinset _ (codes_nodup m 7),h]
  simp only [Pi.zero_apply,zero_add,Function.comp_def]

def kernel (a b : Tags J) : ℝ := Paper.prefixKernel (digits a) (digits b)

local notation "numerator" => (J * Prefix.count (fun _ => 0) J Paper.kernelTest)

def lambda : ℝ := ((numerator:ℕ):ℝ) / ((J^7:ℕ):ℝ)

set_option maxRecDepth 4096 in
theorem kernel_col (b : Tags J) : avg (fun a => kernel a b) = lambda := by
  have h := Paper.kernel_grid_sum (by decide : 0 < 1) 0 (digits b)
  rw [Nat.mul_one J,Nat.one_pow,Nat.mul_one numerator] at h
  have eq : ∑ a : Tags J, Paper.prefixKernel (digits a) (digits b) = numerator :=
    (code_sum J (fun x => Paper.prefixKernel x (digits b))).trans h
  rw [avg,tag_card,lambda,← eq,Nat.cast_sum]
  rfl

set_option maxRecDepth 4096 in
theorem lambda_lower : 1/2 ≤ lambda := by
  have le : ((J^7:ℕ):ℝ) ≤ 2*((numerator:ℕ):ℝ) := by
    have c {a b : ℕ} (h : a ≤ 2*b) : (a:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast h
    exact @c (J^7) numerator Paper.kernel_numerator_lower
  rw [lambda,le_div_iff₀ (Nat.cast_pos.mpr (Nat.pow_pos Paper.J_pos))]
  linarith only [le]

def digitLaw : Coupling (Tags J) where
  K := kernel
  lam := lambda
  nn _ _ := Nat.cast_nonneg _
  mass := lambda_lower
  col := kernel_col
  row a := by
    have eq : kernel a = fun b => kernel b a := by
      funext b
      unfold kernel
      rw [Paper.kernel_symm]
    rw [eq,kernel_col]

end FiniteBorsuk.Height
