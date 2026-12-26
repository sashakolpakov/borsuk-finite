module

public import FiniteBorsuk.HurwitzArcData
public import FiniteBorsuk.RealCounting

/-!
# Twenty-dimensional congruence-filtered quaternionic lists

Each site is a five-tuple of Lipschitz quaternions. Any nonempty cylinder
at precision j is permitted. In each coordinate the interval [N/8,3N/16)
contains r+1 lifts of every residue at the chosen modulus. The product of
these intervals is contained in the annulus.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (radius interval radius_pos radius_tendsto in_box
  ScalarRing modulus_pos residueTopology residueDiscrete)
open scoped Classical Quaternion

namespace FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact boolMetric residueTopology residueDiscrete

abbrev Axis := Fin 5 × Fin 4
abbrev Digits (j : ℕ) := Axis → System.Frequency j
abbrev Arithmetic := Axis → ScalarRing
abbrev Cube := Axis → Set.Icc (-1:ℝ) 1
abbrev Ambient := Cube × Arithmetic
abbrev InBox (j r : ℕ) := Axis → ↥(interval j r)

abbrev ambientMetric : MetricSpace Ambient := TopologicalSpace.metrizableSpaceMetric Ambient
attribute [local instance] ambientMetric
abbrev ambientMeas : MeasurableSpace Ambient := borel Ambient
attribute [local instance] ambientMeas
instance ambientBorel : BorelSpace Ambient := ⟨rfl⟩

abbrev digitsMetric (j : ℕ) : MetricSpace (Digits j) :=
  TopologicalSpace.metrizableSpaceMetric (Digits j)
attribute [local instance] digitsMetric

def digits (j : ℕ) (x : Arithmetic) : Digits j :=
  fun i p => PadicInt.toZModPow j (x i p.val)

def record (j : ℕ) (x : Axis → ℤ) := digits j (fun i => (x i : ScalarRing))

lemma record_surjective (j : ℕ) : Function.Surjective (record j) := by
  intro t
  choose x hx using fun i => System.record_surjective j (fun _ => t i)
  exact ⟨fun i => x i 0,funext fun i => congrFun (hx i) 0⟩

lemma record_eq (j : ℕ) (x y : Axis → ℤ) :
    record j x = record j y ↔ ∀ i, (System.modulus j : ℤ) ∣ x i - y i := by
  constructor
  · intro h i
    apply (System.record_eq j (fun _ => x i) (fun _ => y i)).mp _ 0
    exact funext fun _ => congrFun h i
  · intro h
    exact funext fun i => congrFun
      ((System.record_eq j (fun _ => x i) (fun _ => y i)).mpr (fun _ => h i)) 0

lemma digits_nested {i j : ℕ} (h : i ≤ j) {x y : Arithmetic}
    (he : digits j x = digits j y) : digits i x = digits i y := by
  exact funext fun a => congrFun (System.digits_nested i j h (fun _ => x a) (fun _ => y a)
    (funext fun _ => congrFun he a)) 0

lemma digits_separate (x y : Arithmetic) (h : ∀ j, digits j x = digits j y) : x = y := by
  exact funext fun a => congrFun (System.digits_separate (fun _ => x a) (fun _ => y a)
    (fun j => funext fun _ => congrFun (h j) a)) 0

def observe (j : ℕ) (x : Ambient) := (x.1, digits j x.2)

lemma continuous_observe (j : ℕ) : Continuous (observe j) := by
  refine continuous_fst.prodMk (continuous_pi fun a => ?_)
  have h : Continuous (fun x : Ambient => fun _ : Fin 9 => x.2 a) :=
    continuous_pi fun _ => (continuous_apply _).comp continuous_snd
  exact (continuous_apply 0).comp ((System.continuous_digits j).comp h)

lemma observe_nested (i j : ℕ) (h : i ≤ j) (x y : Ambient) (he : observe j x = observe j y) :
    observe i x = observe i y :=
  Prod.ext (Prod.mk.inj he).1 (digits_nested h (Prod.mk.inj he).2)

lemma observe_separate (x y : Ambient) (h : ∀ j, observe j x = observe j y) : x = y :=
  Prod.ext (Prod.mk.inj (h 0)).1 (digits_separate x.2 y.2 fun j => (Prod.mk.inj (h j)).2)

def normSq (x : Axis → ℤ) := ∑ i, x i ^ 2

def raw {j r : ℕ} (x : InBox j r) : Axis → ℤ := fun i => (x i).val

def meshPoint {j r : ℕ} (x : InBox j r) : Axis → ℝ :=
  fun i => ((x i : ℤ) : ℝ) / radius j r

def toCube (x : Axis → ℝ) : Cube := fun i => Set.projIcc (-1) 1 (by norm_num) (x i)

lemma continuous_toCube : Continuous toCube :=
  continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)

lemma meshPoint_cube {j r : ℕ} (x : InBox j r) (i : Axis) :
    (toCube (meshPoint x) i).val = meshPoint x i := by
  have h : meshPoint x i ∈ Set.Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [meshPoint,abs_div,abs_of_nonneg (show 0 ≤ (radius j r : ℝ) by positivity)]
    exact (div_le_one (Nat.cast_pos.mpr (radius_pos j r))).mpr (in_box _ (x i).prop)
  exact congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) h)

structure Cylinders where
  residues : ∀ j, Finset (Digits j)
  nonempty : ∀ j, (residues j).Nonempty

namespace Cylinders

variable (A : Cylinders)

def lattice (j r : ℕ) : Finset (InBox j r) :=
  Finset.univ.filter fun x =>
    (radius j r : ℤ)^2 ≤ 4 * normSq (raw x) ∧ normSq (raw x) ≤ (radius j r : ℤ)^2 ∧
      record j (raw x) ∈ A.residues j

lemma representative (j : ℕ) :
    ∃ a : Axis → ℕ, (∀ i, a i < System.modulus j) ∧
      record j (fun i => (a i : ℤ)) ∈ A.residues j := by
  obtain ⟨t,ht⟩ := A.nonempty j
  obtain ⟨x,rfl⟩ := record_surjective j t
  let m : ℤ := System.modulus j
  have hm : 0 < m := by unfold m; exact_mod_cast modulus_pos j
  let a (i : Axis) := (x i % m).toNat
  have ha (i) : (a i : ℤ) = x i % m := Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')
  refine ⟨a,fun i => ?_,?_⟩
  · exact Int.ofNat_lt.mp (show (a i : ℤ) < m by rw [ha]; exact Int.emod_lt_of_pos _ hm)
  have he : record j x = record j (fun i => (a i : ℤ)) := by
    apply (record_eq _ _ _).mpr
    intro i
    rw [ha, Int.emod_def,sub_sub_cancel]
    exact dvd_mul_right _ _
  exact he ▸ ht

private lemma cube_norm {u : ℤ} (hu : 0 ≤ u) (x : Axis → ℤ)
    (hx : ∀ i, 2*u ≤ x i ∧ x i ≤ 3*u) :
    (16*u)^2 ≤ 4 * normSq x ∧ normSq x ≤ (16*u)^2 := by
  have ha : ∑ _i : Axis, (2*u)^2 ≤ normSq x :=
    Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (by omega) (hx i).1 _)
  have hb : normSq x ≤ ∑ _i : Axis, (3*u)^2 :=
    Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (by have := (hx i).1; omega) (hx i).2 _)
  have hc : Fintype.card Axis = 20 := by decide
  simp only [Finset.sum_const, Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat] at ha hb
  constructor <;> nlinarith [sq_nonneg u]

theorem lattice_card (j r : ℕ) : (r+1)^20 ≤ (A.lattice j r).card := by
  obtain ⟨a,ha,he⟩ := A.representative j
  let m := System.modulus j
  let u := m * (r+1)
  have hm : 0 < m := modulus_pos j
  have hr : radius j r = 16*u := by unfold u radius m; ring
  let x (w : Axis → Fin (r+1)) (i : Axis) := 2*u + m * (w i).val + a i
  have hbound (w : Axis → Fin (r+1)) (i : Axis) :
      2*u ≤ x w i ∧ x w i ≤ 3*u := by
    have hh : m * ((w i).val + 1) ≤ u := Nat.mul_le_mul_left _ (w i).isLt
    rw [Nat.mul_add, Nat.mul_one] at hh
    have : a i < m := ha i
    unfold x
    omega
  let g (w : Axis → Fin (r+1)) (i : Axis) : ↥(interval j r) :=
    ⟨(x w i : ℤ), Finset.mem_Icc.mpr (by have := hbound w i; omega)⟩
  have hmem (w : Axis → Fin (r+1)) : g w ∈ A.lattice j r := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hn := cube_norm (u := (u : ℤ)) (by positivity) (fun i => (x w i : ℤ))
      (fun i => by exact_mod_cast hbound w i)
    have hr' : (radius j r : ℤ) = 16 * u := by exact_mod_cast hr
    refine ⟨hr'.symm ▸ hn.1, hr'.symm ▸ hn.2, ?_⟩
    have hk : record j (raw (g w)) = record j (fun i => (a i : ℤ)) := by
      apply (record_eq _ _ _).mpr
      intro i
      change (m : ℤ) ∣ (x w i : ℤ) - a i
      refine ⟨2*((r:ℤ)+1)+(w i).val,?_⟩
      unfold x u
      push_cast
      ring
    exact hk.symm ▸ he
  have hi : Function.Injective g := by
    intro v w hv
    funext i
    have ht : x v i = x w i := by
      exact_mod_cast (show (x v i : ℤ) = (x w i : ℤ) from congrArg Subtype.val (congrFun hv i))
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel (Nat.add_right_cancel ht)))
  have h := Fintype.card_le_of_injective (fun w => (⟨g w, hmem w⟩ : ↥(A.lattice j r)))
    (fun v w eq => hi (congrArg Subtype.val eq))
  simpa [Fintype.card_fun,Axis] using h

theorem lattice_pos (j r : ℕ) : 0 < (A.lattice j r).card :=
  lt_of_lt_of_le (by positivity) (A.lattice_card j r)

def indexEquiv (j r : ℕ) :
    Fin ((A.lattice j r).card - 1 + 1) ≃ ↥(A.lattice j r) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe,Nat.sub_add_cancel (A.lattice_pos j r)])

def site (j r : ℕ) : Fin ((A.lattice j r).card - 1 + 1) ↪ InBox j r :=
  (A.indexEquiv j r).toEmbedding.trans (Function.Embedding.subtype _)

def grid (j r : ℕ) : Arc.Grid ((A.lattice j r).card - 1 + 1) where
  side := interval j r
  radius := radius j r
  large := by
    have h := modulus_pos j
    rw [radius,mul_assoc]
    have hp : 1 ≤ System.modulus j * (r+1) := Nat.mul_pos h (Nat.succ_pos r)
    omega
  bounded := in_box
  embed := (A.site j r).trans (Equiv.curry _ _ _).toEmbedding

def lists : Lists Ambient Finite44.Quaternionic.Vec where
  size j r := (A.lattice j r).card - 1
  point j r i := (toCube (meshPoint (A.site j r i)),
    fun l => ((A.site j r i l : ℤ) : ScalarRing))
  vector j r := (A.grid j r).lattice

theorem nonzero (j r : ℕ) (i : Fin (A.lists.size j r + 1)) : A.lists.vector j r i ≠ 0 := by
  intro h
  have hz (l : Axis) : (A.site j r i l).val = 0 := by
    have he := congrArg (fun x : Finite44.Quaternionic.Vec => entries (x l.1) l.2) h
    change entries (latticePoint ((A.grid j r).embed i l.1)) l.2 = entries 0 l.2 at he
    rw [entries_latticePoint,show entries 0 l.2 = 0 by
      obtain ⟨p,q⟩ := l
      fin_cases q <;> rfl] at he
    change ((A.site j r i l : ℤ) : ℝ) = 0 at he
    exact_mod_cast he
  have ha : (radius j r : ℤ)^2 ≤ 4 * normSq (raw (A.site j r i)) :=
    (Finset.mem_filter.mp (A.indexEquiv j r i).prop).2.1
  have he : normSq (raw (A.site j r i)) = 0 := by simp [normSq,raw,hz]
  rw [he,mul_zero] at ha
  exact (pow_pos (show (0:ℤ) < radius j r by exact_mod_cast radius_pos j r) 2).not_ge ha

theorem size_bound (j r : ℕ) :
    ((A.grid j r).radius : ℝ)^20 / ((A.lists.size j r + 1 : ℕ):ℝ) ≤
      (16 * (System.modulus j:ℝ))^20 := by
  have h : (A.lists.size j r + 1) = (A.lattice j r).card :=
    Nat.sub_add_cancel (A.lattice_pos j r)
  rw [h,div_le_iff₀ (Nat.cast_pos.mpr (A.lattice_pos j r))]
  have hs : ((↑(r+1 : ℕ) : ℝ)^20) ≤ (A.lattice j r).card := by
    exact_mod_cast A.lattice_card j r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
  change (radius j r : ℝ)^20 ≤ _
  rw [radius,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_pow]

end Cylinders
end FiniteBorsuk.Hurwitz.Lattice
