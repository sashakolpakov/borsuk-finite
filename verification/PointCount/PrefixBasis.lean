import PointCount.Prefix

/-!
Explicit seven coordinates on the modular perpendicular complement.
Only two modular inverses are needed, both verified on the published
data in PrefixSieve. Positions are numbered starting at zero.
-/

set_option autoImplicit false
namespace PointCount.Prefix
open Configuration

abbrev Param := Vec 7

def eta (u v : Vector9) : Vector9 := fun i => v 2 * u i - u 2 * v i

def det (e : Vector9) := e 0 * e 0 + e 1 * e 1

structure Basis (q : Int) (u v : Vector9) (w g : Int) : Prop where
  unit : q ∣ v 2 * w - 1
  inv : q ∣ det (eta u v) * g - 1

variable {m q w g : Int} {u v x y : Vector9} {b c : Param}

def read (e x : Vector9) : Param :=
  fun i => if i = 0 then e 0 * x 1 - e 1 * x 0 else x ⟨i.val+2, by omega⟩

def row (a b c : Int) (z : Param) : Vector9 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else
    z ⟨i.val-2, by omega⟩

def tail (e : Vector9) (b : Param) := dot (row 0 0 0 b) e

def fstCoord (e : Vector9) (g : Int) (b : Param) :=
  g * (-e 0 * tail e b - e 1 * b 0)

def sndCoord (e : Vector9) (g : Int) (b : Param) :=
  g * (-e 1 * tail e b + e 0 * b 0)

def thdCoord (e v : Vector9) (w g : Int) (b : Param) :=
  -w * (fstCoord e g b * v 0 + sndCoord e g b * v 1 + tail v b)

/-- The free coordinates are e₀x₁−e₁x₀ and x₃ through x₈. -/
def lift (u v : Vector9) (w g : Int) (b : Param) : Vector9 :=
  let e := eta u v
  row (fstCoord e g b) (sndCoord e g b) (thdCoord e v w g b) b

theorem Basis.down (h : Basis q u v w g) (d : m ∣ q) : Basis m u v w g :=
  ⟨Int.dvd_trans d h.unit, Int.dvd_trans d h.inv⟩

theorem dot_eta (x u v : Vector9) :
    dot x (eta u v) = v 2 * dot x u - u 2 * dot x v := by
  unfold dot eta
  induction List.finRange 9 with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

private theorem row_dot (a b c : Int) (z : Param) (x : Vector9) :
    dot (row a b c z) x = a*x 0 + b*x 1 + c*x 2 + tail x z := by
  rw [tail, dot, dot, show List.finRange 9 = [0,1,2,3,4,5,6,7,8] from rfl]
  simp [row]
  <;> grind

private theorem eta_zero (u v : Vector9) : eta u v 2 = 0 := by
  unfold eta
  grind

private theorem unit_cancel {a b z : Int} (unit : q ∣ a*b-1) (h : q ∣ a*z) : q ∣ z := by
  have e := Int.dvd_sub (Int.dvd_mul_of_dvd_left (c := b) h)
    (Int.dvd_mul_of_dvd_left (c := z) unit)
  rwa [show a*z*b-(a*b-1)*z = z by grind] at e

theorem Basis.orth (h : Basis q u v w g) (b : Param) :
    Orth q u v (lift u v w g b) := by
  let e := eta u v
  have h₁ : q ∣ dot (lift u v w g b) v := by
    obtain ⟨k,hk⟩ := h.unit
    simp only [lift, row_dot, thdCoord]
    exact ⟨-k * (fstCoord e g b * v 0 + sndCoord e g b * v 1 + tail v b), by
      unfold e
      grind⟩
  have h₂ : q ∣ dot (lift u v w g b) (eta u v) := by
    obtain ⟨k,hk⟩ := h.inv
    unfold det at hk
    simp only [lift, row_dot, eta_zero, fstCoord, sndCoord]
    exact ⟨-k * tail (eta u v) b, by grind⟩
  rw [dot_eta] at h₂
  have h₃ := Int.dvd_add h₂ (Int.dvd_mul_of_dvd_right (b := u 2) h₁)
  rw [Int.sub_add_cancel] at h₃
  exact ⟨unit_cancel h.unit h₃,h₁⟩

private theorem read_row (e : Vector9) (a b c : Int) (z : Param) (i : Fin 7) (ne : i ≠ 0) :
    read e (row a b c z) i = z i := by
  rcases show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 from by omega with
    rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Basis.recover (h : Basis q u v w g) (b : Param) :
    Cong q (read (eta u v) (lift u v w g b)) b := by
  intro i
  by_cases hi : i = 0
  · subst i
    obtain ⟨k,hk⟩ := h.inv
    unfold det at hk
    change q ∣ eta u v 0 * sndCoord (eta u v) g b - eta u v 1 * fstCoord (eta u v) g b - b 0
    unfold fstCoord sndCoord
    exact ⟨k * b 0, by grind⟩
  · simp only [lift, read_row _ _ _ _ _ _ hi, Int.sub_self, Int.dvd_zero]

theorem read_cong (e : Vector9) (h : Cong q x y) : Cong q (read e x) (read e y) := by
  intro i
  by_cases hi : i = 0
  · subst i
    obtain ⟨a,ha⟩ := h 0
    obtain ⟨b,hb⟩ := h 1
    simp only [read, ite_true]
    exact ⟨e 0 * b - e 1 * a, by grind⟩
  · simp only [read, ite_eq_right hi]
    exact h _

private theorem tail_cong (e f : Vector9) (h : Cong q (read e x) (read e y)) :
    q ∣ tail f (read e x) - tail f (read e y) := by
  apply Cong.left
  intro i
  unfold row
  split <;> first | simp | split
  all_goals first | simp | split
  all_goals first | simp | exact h _

private theorem read_reassemble (e x : Vector9) :
    x = row (x 0) (x 1) (x 2) (read e x) := by
  funext i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem read_dot (e x v : Vector9) :
    dot x v = x 0*v 0 + x 1*v 1 + x 2*v 2 + tail v (read e x) := by
  calc
    _ = dot (row (x 0) (x 1) (x 2) (read e x)) v := congrArg (fun z => dot z v) (read_reassemble e x)
    _ = _ := row_dot _ _ _ _ _

private theorem dot_cut (e f : Vector9) (h : Cong q (read e x) (read e y))
    (h₁ : q ∣ dot x f) (h₂ : q ∣ dot y f) :
    q ∣ (x 0-y 0)*f 0 + (x 1-y 1)*f 1 + (x 2-y 2)*f 2 := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  obtain ⟨c,hc⟩ := tail_cong e f h
  rw [read_dot e] at ha hb
  exact ⟨a-b-c, by grind⟩

theorem Basis.unique (h : Basis q u v w g) (hx : Orth q u v x) (hy : Orth q u v y)
    (same : Cong q (read (eta u v) x) (read (eta u v) y)) : Cong q x y := by
  have orth (z : Vector9) (hz : Orth q u v z) : q ∣ dot z (eta u v) := by
    rw [dot_eta]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hz.1) (Int.dvd_mul_of_dvd_right hz.2)
  obtain ⟨a,ha⟩ := dot_cut _ _ same (orth x hx) (orth y hy)
  rw [eta_zero] at ha
  obtain ⟨b,hb⟩ := same 0
  change (eta u v 0 * x 1 - eta u v 1 * x 0) - (eta u v 0 * y 1 - eta u v 1 * y 0) = _ at hb
  have h₀ : q ∣ x 0 - y 0 := by
    apply unit_cancel h.inv
    unfold det
    exact ⟨a*eta u v 0 - b*eta u v 1, by grind⟩
  have h₁ : q ∣ x 1 - y 1 := by
    apply unit_cancel h.inv
    unfold det
    exact ⟨a*eta u v 1 + b*eta u v 0, by grind⟩
  have h₂ : q ∣ x 2 - y 2 := by
    apply unit_cancel h.unit
    obtain ⟨c,hc⟩ := h₀
    obtain ⟨d,hd⟩ := h₁
    obtain ⟨f,hf⟩ := dot_cut _ _ same hx.2 hy.2
    exact ⟨f-c*v 0-d*v 1, by grind⟩
  intro i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 from by omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h₀
  · exact h₁
  · exact h₂
  · exact same 1
  · exact same 2
  · exact same 3
  · exact same 4
  · exact same 5
  · exact same 6

theorem Basis.section (h : Basis q u v w g) (hx : Orth q u v x) :
    Cong q (lift u v w g (read (eta u v) x)) x :=
  h.unique (h.orth _) hx (h.recover _)

theorem Basis.same (h : Basis q u v w g) :
    Cong q (lift u v w g b) (lift u v w g c) ↔ Cong q b c := by
  refine ⟨fun eq => (h.recover b).symm.trans ((read_cong _ eq).trans (h.recover c)),
    fun eq => h.unique (h.orth b) (h.orth c) ((h.recover b).trans (eq.trans (h.recover c).symm))⟩

def chart (u v : Vector9) (w g : Int) (a : Param) : Vector9 := psi u v (lift u v w g a)

theorem Frame.chart_same (h : Frame q u v) (k : Basis q u v w g) :
    Cong (2*q) (chart u v w g b) (chart u v w g c) ↔ Cong q b c :=
  (h.same (k.orth _) (k.orth _)).trans k.same

theorem Frame.allowed_iff (h : Frame q u v) (k : Basis q u v w g) :
    Allowed q u v x ↔ ∃ b : Param, Cong (2*q) x (chart u v w g b) := by
  constructor
  · intro hx
    obtain ⟨z,hz,eq⟩ := h.preimage hx
    exact ⟨read (eta u v) z, eq.trans (psi_cong u v (k.section hz).symm)⟩
  · rintro ⟨b,e⟩
    exact (h.image (k.orth b)).of_cong e

end PointCount.Prefix
