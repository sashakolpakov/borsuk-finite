import PointCount.Sieve

/-!
The arithmetic chart in Section 7. Write M = 2q. A complement vector
modulo q suffices for the chart with output modulus M, even though the
quadratic test uses modulus 2M. No primality hypotheses or division by
two in a residue ring are needed.
-/

set_option autoImplicit false
namespace PointCount.Prefix
open Configuration

abbrev Vec (n : Nat) := Fin n → Int

def Cong {n : Nat} (m : Int) (x y : Vec n) : Prop := ∀ i, m ∣ x i - y i

def plus {n : Nat} (x : Vec n) (t : Int) (y : Vec n) : Vec n :=
  fun i => x i + t * y i

def diff {n : Nat} (x y : Vec n) : Vec n := plus x (-1) y

variable {n : Nat} {m r q : Int} {a b c : Vec n} {u v x y z t : Vector9}

theorem Cong.refl (m : Int) (a : Vec n) : Cong m a a := by
  intro i
  simp

theorem Cong.symm (h : Cong m a b) : Cong m b a := by
  intro i
  rw [← Int.neg_sub]
  exact Int.dvd_neg.mpr (h i)

theorem Cong.trans (h : Cong m a b) (g : Cong m b c) : Cong m a c := by
  intro i
  rw [show a i - c i = (a i - b i) + (b i - c i) by omega]
  exact Int.dvd_add (h i) (g i)

theorem Cong.down (h : Cong m a b) (d : r ∣ m) : Cong r a b :=
  fun i => Int.dvd_trans d (h i)

theorem Cong.repr (h : Cong m a b) : ∃ c, a = plus b m c := by
  refine ⟨fun i => (a i - b i) / m, ?_⟩
  funext i
  simp only [plus, Int.mul_comm m, Int.ediv_mul_cancel (h i)]
  omega

theorem dot_sym (x y : Vector9) : dot x y = dot y x := by
  simp only [dot, Int.mul_comm]

theorem dot_plus (x : Vector9) (a : Int) (y z : Vector9) :
    dot (plus x a y) z = dot x z + a * dot y z := by
  unfold dot plus
  induction List.finRange 9 with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

theorem dot_plus' (x y : Vector9) (a : Int) (z : Vector9) :
    dot x (plus y a z) = dot x y + a * dot x z := by
  rw [dot_sym, dot_plus, dot_sym y, dot_sym z]

theorem sq_plus (x : Vector9) (a : Int) (y : Vector9) :
    dot (plus x a y) (plus x a y) = dot x x + 2*a*dot x y + a^2 * dot y y := by
  rw [dot_plus, dot_plus', dot_plus', dot_sym y x]
  grind

theorem Cong.left (h : Cong m x y) (v : Vector9) : m ∣ dot x v - dot y v := by
  obtain ⟨a, rfl⟩ := h.repr
  rw [dot_plus]
  exact ⟨dot a v, by omega⟩

theorem Cong.sq (h : Cong m x y) : m ∣ dot x x - dot y y := by
  have ex := Int.dvd_add (h.left x) (h.left y)
  rw [dot_sym y x] at ex
  rw [show dot x x - dot y y = dot x x - dot x y + (dot x y - dot y y) by omega]
  exact ex

theorem Cong.sq_even (h : Cong (2*q) x y) : 4*q ∣ dot x x - dot y y := by
  obtain ⟨a, rfl⟩ := h.repr
  rw [sq_plus]
  exact ⟨dot y a + q * dot a a, by grind⟩

/-- The conditions on a pair of fixed integral representatives. -/
structure Frame (q : Int) (u v : Vector9) : Prop where
  nullU : 4*q ∣ dot u u
  nullV : 4*q ∣ dot v v
  pair : 2*q ∣ dot u v - 1

def Allowed (q : Int) (u v x : Vector9) : Prop :=
  (2*q ∣ dot x v - 1) ∧ Cong 2 x u ∧ (4*q ∣ dot x x)

def Orth (q : Int) (u v b : Vector9) : Prop := (q ∣ dot b u) ∧ (q ∣ dot b v)

def psi (u v b : Vector9) : Vector9 := plus (plus u 2 b) (-2 * dot b b) v

theorem Allowed.of_cong (h : Allowed q u v y) (g : Cong (2*q) x y) : Allowed q u v x := by
  have p := Int.dvd_add (g.left v) h.1
  have s := Int.dvd_add g.sq_even h.2.2
  refine ⟨?_, (g.down (Int.dvd_mul_right _ _)).trans h.2.1, ?_⟩
  · rwa [show dot x v - dot y v + (dot y v - 1) = dot x v - 1 by omega] at p
  · rwa [show dot x x - dot y y + dot y y = dot x x by omega] at s

theorem Frame.image (h : Frame q u v) (hb : Orth q u v x) : Allowed q u v (psi u v x) := by
  obtain ⟨a,ha⟩ := h.pair
  obtain ⟨b,hb'⟩ := h.nullU
  obtain ⟨c,hc⟩ := h.nullV
  obtain ⟨⟨d,hd⟩,⟨e,he⟩⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · rw [psi, dot_plus, dot_plus]
    exact ⟨a+e-4*dot x x*c, by grind⟩
  · intro i
    exact ⟨x i - dot x x * v i, by unfold psi plus; grind⟩
  · rw [psi, sq_plus, sq_plus, dot_plus, dot_sym u x]
    exact ⟨b+d-2*dot x x*(a+e)+4*(dot x x)^2*c, by grind⟩

theorem psi_cong (u v : Vector9) (h : Cong q x y) : Cong (2*q) (psi u v x) (psi u v y) := by
  intro i
  obtain ⟨a,ha⟩ := h i
  obtain ⟨b,hb⟩ := h.sq
  exact ⟨a-b*v i, by unfold psi plus; grind⟩

theorem Frame.same (h : Frame q u v) (hx : Orth q u v x) (hy : Orth q u v y) :
    Cong (2*q) (psi u v x) (psi u v y) ↔ Cong q x y := by
  refine ⟨fun g => ?_, psi_cong u v⟩
  have e := g.left u
  obtain ⟨a,ha⟩ := h.pair
  obtain ⟨b,hb⟩ := hx.1
  obtain ⟨c,hc⟩ := hy.1
  unfold psi at e
  simp only [dot_plus, dot_sym v u] at e
  obtain ⟨d,hd⟩ := e
  have sq : q ∣ dot x x - dot y y := by
    apply Int.dvd_of_mul_dvd_mul_left (a := 2) (by decide)
    exact ⟨b-c-d-2*a*(dot x x - dot y y), by grind⟩
  obtain ⟨s,hs⟩ := sq
  intro i
  obtain ⟨e,he⟩ := g i
  unfold psi plus at he
  apply Int.dvd_of_mul_dvd_mul_left (a := 2) (by decide)
  exact ⟨e+s*v i, by grind⟩

/-- Lift by first halving x-u as an integer vector and then eliminating
the component along v. This needs orthogonality only modulo q. -/
theorem Frame.preimage (h : Frame q u v) (hx : Allowed q u v x) :
    ∃ b, Orth q u v b ∧ Cong (2*q) x (psi u v b) := by
  obtain ⟨a,ha⟩ := h.pair
  obtain ⟨b,hb⟩ := h.nullU
  obtain ⟨c,hc⟩ := h.nullV
  obtain ⟨⟨d,hd⟩,par,⟨e,he⟩⟩ := hx
  obtain ⟨y,rfl⟩ := par.repr
  rw [dot_plus] at hd
  rw [sq_plus, dot_sym u y] at he
  have ly : dot y v = q*(d-a) := by grind
  have sy : dot y u + dot y y = q*(e-b) := by grind
  let z := plus y (-dot y u) v
  have sz : dot z z + dot y u = q * (e-b - 2*dot y u*(d-a) + 4*(dot y u)^2*c) := by
    rw [show z = _ from rfl, sq_plus]
    grind
  refine ⟨z, ⟨?_,?_⟩, ?_⟩
  · rw [show z = _ from rfl, dot_plus, dot_sym v u]
    exact ⟨-2*a*dot y u, by grind⟩
  · rw [show z = _ from rfl, dot_plus]
    exact ⟨d-a-4*dot y u*c, by grind⟩
  · intro i
    refine ⟨(e-b - 2*dot y u*(d-a) + 4*(dot y u)^2*c) * v i, ?_⟩
    simp only [psi, plus]
    rw [show z i = y i + (-dot y u)*v i from rfl]
    grind

/-- The arithmetic dot-product law, with modulus M = 2q. -/
theorem Frame.pairing (h : Frame q u v) (hx : Orth q u v x) (hy : Orth q u v y) :
    2*q ∣ dot (psi u v x) (psi u v y) + 2 * dot (diff x y) (diff x y) := by
  obtain ⟨a,ha⟩ := h.pair
  obtain ⟨b,hb⟩ := h.nullU
  obtain ⟨c,hc⟩ := h.nullV
  obtain ⟨⟨d,hd⟩,⟨e,he⟩⟩ := hx
  obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := hy
  rw [psi, psi, diff, sq_plus, dot_plus, dot_plus, dot_plus', dot_plus', dot_plus',
    dot_plus', dot_plus', dot_plus', dot_sym v u, dot_sym v y, dot_sym u y]
  exact ⟨2*b+d+f-2*dot x x*(a+g)-2*dot y y*(a+e)+8*dot x x*dot y y*c, by grind⟩

end PointCount.Prefix
