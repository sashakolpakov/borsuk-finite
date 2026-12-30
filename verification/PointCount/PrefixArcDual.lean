import PointCount.PrefixLinear

/-!
The pairing in the seven free positions of the sieve chart is perfect
over any residue ring over which the chart is a hyperbolic splitting.
The proof uses two orthogonal projections rather than a determinant of
a chosen Gram matrix. The second difference of the original integer dot
products is the same pairing multiplied by 4R², including at powers of two.
-/

set_option autoImplicit false
namespace PointCount.Prefix
open Configuration

variable {m w g : Int} {u v : Vector9}

structure Split (m : Int) (u v : Vector9) : Prop where
  nullU : m ∣ dot u u
  nullV : m ∣ dot v v
  pair : m ∣ dot u v - 1

theorem Split.down (h : Split m u v) {d : Int} (hd : d ∣ m) : Split d u v :=
  ⟨Int.dvd_trans hd h.nullU,Int.dvd_trans hd h.nullV,Int.dvd_trans hd h.pair⟩

private def axis (i : Fin 9) : Vector9 := fun j => if j = i then 1 else 0

private theorem axis_dot (i : Fin 9) (x : Vector9) : dot (axis i) x = x i := by
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 from by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [dot,axis,List.finRange_succ]

private def proj (u v : Vector9) (i : Fin 9) :=
  plus (plus (axis i) (-u i) v) (-v i) u

private theorem proj_orth (h : Split m u v) (i : Fin 9) :
    Orth m u v (proj u v i) := by
  obtain ⟨a,ha⟩ := h.nullU
  obtain ⟨b,hb⟩ := h.nullV
  obtain ⟨c,hc⟩ := h.pair
  constructor
  · rw [proj,dot_plus,dot_plus,axis_dot,dot_sym v u]
    exact ⟨-u i*c-v i*a,by grind⟩
  · rw [proj,dot_plus,dot_plus,axis_dot]
    exact ⟨-u i*b-v i*c,by grind⟩

private theorem coord_test (h : Split m u v) (k : Basis m u v w g)
    {x : Vector9} (hx : Orth m u v x) (i : Fin 9) :
    m ∣ dot (lift u v w g (read (eta u v) (proj u v i))) x - x i := by
  have ha := (k.section (proj_orth h i)).left x
  have hb : m ∣ dot (proj u v i) x - x i := by
    obtain ⟨a,ha⟩ := hx.1
    obtain ⟨b,hb⟩ := hx.2
    rw [proj,dot_plus,dot_plus,axis_dot,dot_sym v x,dot_sym u x]
    exact ⟨-u i*b-v i*a,by grind⟩
  have hf := Int.dvd_add ha hb
  rw [show ∀ a b c : Int, a-b+(b-c) = a-c from by intros; omega] at hf
  exact hf

theorem Split.perfect (h : Split m u v) (k : Basis m u v w g) (x y : Param)
    (he : ∀ z : Param, m ∣ dot (lift u v w g z) (lift u v w g x) -
      dot (lift u v w g z) (lift u v w g y)) : Cong m x y := by
  apply k.same.mp
  intro i
  have hx := coord_test h k (k.orth x) i
  have hy := coord_test h k (k.orth y) i
  have hh := Int.dvd_sub (he (read (eta u v) (proj u v i))) (Int.dvd_sub hx hy)
  rw [show ∀ a b c d : Int, a-b-(a-c-(b-d)) = c-d from by intros; omega] at hh
  exact hh

def shift (u v : Vector9) (w g R : Int) (o : Param) (n : Vector9) (b : Param) :=
  plus (chart u v w g (plus o R b)) 1 n

private theorem shift_diff (u v : Vector9) (w g R : Int) (o : Param) (n : Vector9)
    (b c : Param) : ∃ t : Int,
    diff (shift u v w g R o n b) (shift u v w g R o n c) =
      plus (plus (fun _ => 0) (2*R) (diff (lift u v w g b) (lift u v w g c))) t v := by
  let z := fun a => lift u v w g (plus o R a)
  refine ⟨-2 * dot (z b) (z b) + 2 * dot (z c) (z c),?_⟩
  funext i
  simp only [z,shift,chart,psi,lift_plus,diff,plus]
  grind

private theorem delta_dot {x y : Vector9} (hx : m ∣ dot x v)
    (hy : m ∣ dot y v) (hv : m ∣ dot v v) (a b R : Int) :
    m ∣ dot (plus (plus (fun _ => 0) (2*R) x) a v)
        (plus (plus (fun _ => 0) (2*R) y) b v) - 4*R^2 * dot x y := by
  obtain ⟨e,he⟩ := hx
  obtain ⟨f,hf⟩ := hy
  obtain ⟨g,hg⟩ := hv
  have hz (z : Vector9) : dot (fun _ => 0) z = 0 := by simp [dot,List.finRange_succ]
  rw [dot_plus,dot_plus,hz,dot_plus',dot_plus',dot_plus',dot_plus',
      dot_sym x (fun _ => 0),dot_sym v (fun _ => 0),hz,hz,dot_sym v y]
  exact ⟨2*R*b*e + a*2*R*f + a*b*g, by grind⟩

theorem mixed_dot (h : Split m u v) (k : Basis m u v w g)
    (R : Int) (o : Param) (n p : Vector9) (x y b c : Param) :
    m ∣ dot (diff (shift u v w g R o n x) (shift u v w g R o n y))
          (diff (shift u v w g R o p b) (shift u v w g R o p c)) -
      4*R^2 * dot (diff (lift u v w g x) (lift u v w g y))
        (diff (lift u v w g b) (lift u v w g c)) := by
  obtain ⟨a,ha⟩ := shift_diff u v w g R o n x y
  obtain ⟨t,ht⟩ := shift_diff u v w g R o p b c
  rw [ha,ht,← lift_diff,← lift_diff]
  exact delta_dot (k.orth _).2 (k.orth _).2 h.nullV a t R

end PointCount.Prefix
