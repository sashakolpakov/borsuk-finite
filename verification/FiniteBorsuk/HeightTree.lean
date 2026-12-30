import FiniteBorsuk.HeightAggregate

/-!
Construction of all sixteen layers starting with a single terminal
table. The proof of mass conservation works on the ordinary nested
real cubes. Empty cells require no choices of representatives.
-/
noncomputable section
open MeasureTheory Set PointCount PointCount.Scales Truncation Filter
open scoped Classical
namespace FiniteBorsuk.Height

namespace Mass
variable {i : ℕ}

def zero (i : ℕ) : Mass i where
  val _ := 0
  bounds _ := ⟨le_rfl,(pow_pos (r_pos i) _).le⟩
  meets _ h := (h rfl).elim

/-- Integrating a bounded function on each cube gives a legal table
once each nonzero value has a shell witness in the same cube. -/
def fromField (i : ℕ) (f : Space → ℝ) (mf : Measurable f)
    (hf : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (witness : ∀ x, f x ≠ 0 → ∃ y ∈ shell, addr i y = addr i x) : Mass i where
  val u := ∫ x in sideBox i u, f x
  bounds u := by
    have : IsFiniteMeasure (volume.restrict (sideBox i u)) :=
      isFiniteMeasure_restrict.mpr (side_finite i u)
    have hi : IntegrableOn f (sideBox i u) :=
      Integrable.of_bound mf.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hf x).1]
        exact (hf x).2)
    refine ⟨integral_nonneg fun x => (hf x).1,?_⟩
    have hm := integral_mono hi (integrable_const (1:ℝ)) (fun x => (hf x).2)
    rw [setIntegral_const,smul_eq_mul,mul_one,side_measure] at hm
    exact hm
  meets u ne := by
    by_contra none
    apply ne
    have eq : EqOn f (fun _ => 0) (sideBox i u) := by
      intro x hx
      by_contra hx'
      obtain ⟨y,hy,e⟩ := witness x hx'
      exact none ⟨y,hy,addr_iff.mpr (e.trans (addr_iff.mp hx))⟩
    rw [setIntegral_congr_fun (side_measurable i u) eq,integral_zero]

def coarser (p : Mass (i+1)) : Mass i :=
  fromField i p.density p.measurable p.range (by
    intro x ne
    obtain ⟨y,hy,hb⟩ := p.meets (addr (i+1) x) (fun h => ne (by rw [density,h,zero_div]))
    exact ⟨y,hy,addr_iff.mp (next_box hb)⟩)

variable {ι : Type} [Fintype ι] [Nonempty ι]

def combine (p : ι → Mass i) : Mass i where
  val u := avg (fun t => (p t).val u)
  bounds u := by
    have l := avg_le (fun t => ((p t).bounds u).1)
    have h := avg_le (fun t => ((p t).bounds u).2)
    rw [avg_const] at l h
    exact ⟨l,h⟩
  meets u h := by
    by_contra none
    have all (t : ι) : (p t).val u = 0 := by
      by_contra hn
      exact none ((p t).meets _ hn)
    apply h
    simp_rw [all,avg_const]

end Mass

variable {J : ℕ} [NeZero J]
abbrev Table (J i : ℕ) := Tags (J^i) → Mass i

def parent {i : ℕ} (q : Table J (i+1)) : Table J i := fun t =>
  Mass.combine (fun v => (q (extend J i (t,v))).coarser)

def descend (q : Table J 16) (i : ℕ) : Table J i :=
  if _h : i < 16 then parent (descend q (i+1))
  else if e : i = 16 then e.symm ▸ q
  else fun _ => Mass.zero i
termination_by 16-i

theorem descend_end (q : Table J 16) : descend q 16 = q := by
  rw [descend,dite_eq_right (by decide),dite_eq_left rfl]

def layers (q : Table J 16) : Layers J where
  data := descend q
  conserve i hi t u := by
    conv_lhs => rw [descend,dite_eq_left hi]
    rfl

theorem terminal (q : Table J 16) :
    (layers q).F 16 = avg (fun t => ∫ x, (q t).density x) / V := by
  unfold Layers.F
  have end_eq : (layers q).data 16 = q := descend_end q
  rw [end_eq]
  congr 1
  apply congrArg avg
  funext t
  apply integral_congr_ae
  exact Eventually.of_forall fun x => min_eq_left ((q t).range x).2

end FiniteBorsuk.Height
