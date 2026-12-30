import PointCount.PrefixCount

/-!
Linear lifting and translation of boxes. The resulting exact row
counts apply to the quadratic test in the perpendicular complement,
using the standard Euclidean form on the nine coordinates after lifting.
-/

set_option autoImplicit false
namespace PointCount.Prefix
open Configuration

private theorem row_plus (x y : Param) (r a b c d e f : Int) :
    row (a+r*d) (b+r*e) (c+r*f) (plus x r y) =
      plus (row a b c x) r (row d e f y) := by
  funext i
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 from by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem tail_plus (x y : Param) (t : Vector9) (r : Int) :
    tail t (plus x r y) = tail t x + r * tail t y := by
  have h := row_plus x y r 0 0 0 0 0 0
  simp only [Int.mul_zero,Int.add_zero] at h
  rw [tail,h,dot_plus]
  rfl

theorem lift_plus (u v : Vector9) (w g : Int) (x y : Param) (r : Int) :
    lift u v w g (plus x r y) = plus (lift u v w g x) r (lift u v w g y) := by
  simp only [lift]
  rw [← row_plus]
  congr 1
  all_goals
    simp only [thdCoord,fstCoord,sndCoord,tail_plus,plus]
    grind

theorem lift_diff (u v : Vector9) (w g : Int) (x y : Param) :
    lift u v w g (diff x y) = diff (lift u v w g x) (lift u v w g y) :=
  lift_plus _ _ _ _ _ _ _

theorem q_diff_symm (x y : Vector9) :
    dot (diff x y) (diff x y) = dot (diff y x) (diff y x) := by
  rw [diff,diff,sq_plus,sq_plus,dot_sym x y]
  grind

theorem count_translate {n : Nat} (o a : Vec n) (m : Nat) (P : Vec n → Prop) :
    count o m (fun y => P (diff y a)) = count (diff o a) m P := by
  have e : box (diff o a) m = (box o m).map (fun y => diff y a) := by
    rw [box,box,List.map_map]
    apply congrArg (fun f => (codes m n).map f)
    funext d i
    simp only [Function.comp_apply,diff,plus]
    omega
  rw [count,count,e]
  unfold select
  rw [List.filter_map,List.length_map]
  rfl

end PointCount.Prefix
