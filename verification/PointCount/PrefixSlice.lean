import PointCount.PrefixNullCount

/-!
Two free coordinates give the residues on a null pair. The second
direction can vanish at two, but after division by its scalar D it
still has a unit coordinate. This lets us impose the parity of the
norm and the unit scalar-product condition simultaneously.
-/

set_option autoImplicit false
namespace PointCount.Prefix
open Configuration Pairs

structure Slice (m : Nat) (u v P V W : Vector9) (D : Int) : Prop where
  nulls : NullPair m u v P V
  selector : (m : Int) ∣ 2^36 * (D-1)
  scale : V = fun i => D * W i
  u5 : u 5 = 0
  u8 : u 8 = 0
  v5 : v 5 = 0
  v8 : v 8 = 0
  P5 : P 5 = 1
  P8 : P 8 = 0
  W5 : W 5 = 0
  W8 : W 8 = 1

namespace Slice
variable {m : Nat} {u v P V W : Vector9} {D : Int}

def E (i : Fin 9) : Vector9 := fun j => if i = j then 1 else 0

theorem E5 (x : Vector9) : dot (E 5) x = x 5 := by
  rw [dot,show List.finRange 9 = [0,1,2,3,4,5,6,7,8] from rfl]
  simp [E]

theorem E8 (x : Vector9) : dot (E 8) x = x 8 := by
  rw [dot,show List.finRange 9 = [0,1,2,3,4,5,6,7,8] from rfl]
  simp [E]

def origin (P W x : Vector9) : Pair := fun i => if i = 0 then dot x P else dot x W

def bit (P W x : Vector9) : Int := dot x x + dot x P + dot x W + 1

def move (P W x : Vector9) (p : Pair) :=
  plus (plus x (p 0 - dot x P) (E 5)) (p 1 - dot x W) (E 8)

theorem orth (h : Slice m u v P V W D) {x : Vector9} (hx : Orth m u v x) (p : Pair) :
    Orth m u v (move P W x p) := by
  have e5 : Orth m u v (E 5) := by simp [Orth,E5,h.u5,h.v5]
  have e8 : Orth m u v (E 8) := by simp [Orth,E8,h.u8,h.v8]
  exact (hx.plus e5 _).plus e8 _

theorem pairP (h : Slice m u v P V W D) (x : Vector9) (p : Pair) :
    dot (move P W x p) P = p 0 := by
  rw [move,dot_plus,dot_plus,E8,E5,h.P5,h.P8]
  grind

theorem pairW (h : Slice m u v P V W D) (x : Vector9) (p : Pair) :
    dot (move P W x p) W = p 1 := by
  rw [move,dot_plus,dot_plus,E8,E5,h.W5,h.W8]
  grind

theorem pairV (h : Slice m u v P V W D) (x : Vector9) (p : Pair) :
    dot (move P W x p) V = D * p 1 := by
  have eq (z : Vector9) : dot z V = D * dot z W := by
    rw [h.scale]
    unfold dot
    induction List.finRange 9 with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      grind
  rw [eq,h.pairW]

private theorem even_prod (r : Int) : 2 ∣ r^2-r := by
  by_cases h : 2 ∣ r
  · rw [show r^2-r=r*(r-1) by grind]
    exact Int.dvd_mul_of_dvd_left h
  · rw [show r^2-r=r*(r-1) by grind]
    exact Int.dvd_mul_of_dvd_right (show 2 ∣ r-1 by omega)

private theorem even_move (x : Vector9) {p : Pair} (hp : Cong 2 p (parity (bit P W x))) :
    2 ∣ dot (move P W x p) (move P W x p) := by
  have a : 2 ∣ p 0-1 := hp 0
  have b : 2 ∣ p 1-bit P W x := hp 1
  unfold bit at b
  have c := even_prod (p 0-dot x P)
  have d := even_prod (p 1-dot x W)
  rw [move,sq_plus,sq_plus,E5,E8,show E 8 8 = 1 from rfl,show E 5 5 = 1 from rfl]
  simp only [Int.mul_one,Int.mul_assoc]
  omega

theorem ready (h : Slice m u v P V W D) (hm : 0 < m) (x : Vector9) {p : Pair}
    (hp : p ∈ good (origin P W x) m (bit P W x)) :
    NullPair.Ready m P V (move P W x p) := by
  have eq := mem_good.mp hp
  refine ⟨even_move x eq.2.1,?_⟩
  rw [h.pairP,h.pairV]
  exact adjusted hm eq.2.2 (eq.2.1 0) D 36 h.selector

theorem pair_cong (h : Slice m u v P V W D) {x y : Vector9} {p q : Pair}
    (eq : Cong m (move P W x p) (move P W y q)) : Cong m p q := by
  intro i
  rcases show i = 0 ∨ i = 1 from by omega with rfl|rfl
  · simpa only [h.pairP] using eq.left P
  · simpa only [h.pairW] using eq.left W

end Slice
end PointCount.Prefix
