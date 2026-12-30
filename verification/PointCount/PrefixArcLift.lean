import PointCount.PrefixArcDual

/-!
Lifting the integral data to higher powers of the old primes.
One step doubles all precision exponents, also at two. We keep
the extra factor of two in the nullity of both vectors.
-/
set_option autoImplicit false

namespace PointCount.Prefix
open Configuration

variable {m t w g : Int} {u v x y : Vector9}

structure Strong (m : Int) (u v : Vector9) : Prop where
  normU : 2*m ∣ dot u u
  normV : 2*m ∣ dot v v
  pair : m ∣ dot u v - 1

theorem Strong.split (h : Strong m u v) : Split m u v :=
  ⟨Int.dvd_trans (Int.dvd_mul_left 2 m) h.normU,
   Int.dvd_trans (Int.dvd_mul_left 2 m) h.normV,h.pair⟩

theorem Strong.down (h : Strong m u v) (d : t ∣ m) : Strong t u v :=
  ⟨Int.dvd_trans (Int.mul_dvd_mul_left 2 d) h.normU,
   Int.dvd_trans (Int.mul_dvd_mul_left 2 d) h.normV,Int.dvd_trans d h.pair⟩

theorem Cong.dot (hx : Cong m x u) (hy : Cong m y v) :
    m ∣ Configuration.dot x y - Configuration.dot u v := by
  have a := hx.left y
  have b := hy.left u
  rw [dot_sym y u,dot_sym v u] at b
  have e := Int.dvd_add a b
  rw [show ∀ a b c : Int, a-b+(b-c) = a-c from by intros; omega] at e
  exact e

theorem product_cong {a b c d : Int} (h : m ∣ a-b) (k : m ∣ c-d) :
    m ∣ a*c-b*d := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨t,ht⟩ := k
  exact ⟨z*c+b*t,by grind⟩

theorem eta_cong (hu : Cong m x u) (hv : Cong m y v) :
    Cong m (eta x y) (eta u v) := by
  intro i
  have a := product_cong (hv 2) (hu i)
  have b := product_cong (hu 2) (hv i)
  have e := Int.dvd_sub a b
  rw [show ∀ a b c d : Int, a-b-(c-d) = a-c-(b-d) from by intros; omega] at e
  exact e

theorem det_cong (hu : Cong m x u) (hv : Cong m y v) :
    m ∣ det (eta x y) - det (eta u v) := by
  have h := eta_cong hu hv
  have a := product_cong (h 0) (h 0)
  have b := product_cong (h 1) (h 1)
  have e := Int.dvd_add a b
  rw [show ∀ a b c d : Int, a-b+(c-d) = a+c-(b+d) from by intros; omega] at e
  exact e

theorem transfer_one {a b : Int} (h : m ∣ a-b) (k : m ∣ b-1) :
    m ∣ a-1 := by
  have e := Int.dvd_add h k
  rwa [show a-b+(b-1) = a-1 by omega] at e

theorem Basis.transfer {a b : Int} (h : Basis m u v w g)
    (hu : Cong m x u) (hv : Cong m y v) (hw : m ∣ a-w) (hg : m ∣ b-g) :
    Basis m x y a b :=
  ⟨transfer_one (product_cong (hv 2) hw) h.unit,
   transfer_one (product_cong (det_cong hu hv) hg) h.inv⟩

theorem Strong.transfer (h : Strong m u v) (even : 2 ∣ m)
    (hu : Cong m x u) (hv : Cong m y v) : Strong m x y := by
  have sq {a b : Vector9} (e : Cong m a b) (f : 2*m ∣ dot b b) : 2*m ∣ dot a a := by
    obtain ⟨b',rfl⟩ := e.repr
    rw [sq_plus]
    obtain ⟨s,hs⟩ := f
    obtain ⟨r,hr⟩ := even
    exact ⟨s + dot b b' + r*dot b' b',by grind⟩
  exact ⟨sq hu h.normU,sq hv h.normV,transfer_one (hu.dot hv) h.pair⟩

private theorem inv_lift {a b : Int} (h : m ∣ a*b-1) :
    m*m ∣ a*(b*(2-a*b))-1 := by
  obtain ⟨t,ht⟩ := h
  exact ⟨-t*t,by grind⟩

private theorem correctNull (h : Strong m u v) :
    ∃ x : Vector9, Cong m x u ∧ 2*(m*m) ∣ dot x x := by
  obtain ⟨a,ha⟩ := h.normU
  obtain ⟨b,hb⟩ := h.normV
  obtain ⟨c,hc⟩ := h.pair
  refine ⟨plus u (-m*a) v,?_,?_⟩
  · intro i
    exact ⟨-a*v i,by simp only [plus]; grind⟩
  · rw [sq_plus]
    exact ⟨-a*c + m*a^2*b,by grind⟩

/-- Enlarge the frame precision from m to m². -/
theorem Strong.square (h : Strong m u v) (k : Basis m u v w g) :
    ∃ x y a b, Cong m x u ∧ Cong m y v ∧ Strong (m*m) x y ∧ Basis (m*m) x y a b := by
  have hr : Strong m v u := ⟨h.normV,h.normU,by rw [dot_sym];exact h.pair⟩
  obtain ⟨X,hX,nX⟩ := correctNull h
  obtain ⟨Y,hY,nY⟩ := correctNull hr
  have unit := transfer_one (hX.dot hY) h.pair
  let l := 1-dot X Y
  let V := plus Y l Y
  have he : Cong m V v := by
    apply Cong.trans _ hY
    intro i
    obtain ⟨a,ha⟩ := unit
    exact ⟨-a*Y i,by simp only [V,l,plus];grind⟩
  have hs : Strong (m*m) X V := by
    refine ⟨nX,?_,?_⟩
    · rw [show V = plus Y l Y from rfl, sq_plus]
      obtain ⟨a,ha⟩ := nY
      exact ⟨a+2*l*a+l^2*a,by grind⟩
    · rw [show V = plus Y l Y from rfl, dot_plus']
      obtain ⟨a,ha⟩ := unit
      exact ⟨-a*a,by simp only [l];grind⟩
  have k' := k.transfer (a:=w) (b:=g) hX he (by simp) (by simp)
  exact ⟨X,V,_,_,hX,he,hs,inv_lift k'.unit,inv_lift k'.inv⟩

theorem congr_read_left {a b : Vector9} (x : Vector9) (h : Cong m a b) :
    Cong m (read a x) (read b x) := by
  intro i
  by_cases hi : i = 0
  · simp only [read,hi,↓reduceIte]
    obtain ⟨r,hr⟩ := h 0
    obtain ⟨s,hs⟩ := h 1
    exact ⟨r*x 1 - s*x 0,by grind⟩
  · simp [read,hi]

theorem chart_transfer {a b : Int} (hu : Cong m x u) (hv : Cong m y v)
    (k : Basis m u v w g) (k' : Basis m x y a b) (z : Param) :
    Cong m (chart x y a b z) (chart u v w g z) := by
  let l := lift x y a b z
  have orth (r s : Vector9) (h : Cong m r s) (hr : m ∣ dot l r) : m ∣ dot l s := by
    have d := h.left l
    rw [dot_sym r l,dot_sym s l] at d
    have e := Int.dvd_sub hr d
    rwa [show dot l r - (dot l r-dot l s) = dot l s by omega] at e
  have hl : Cong m l (lift u v w g z) := by
    apply k.unique ⟨orth _ _ hu (k'.orth z).1,orth _ _ hv (k'.orth z).2⟩ (k.orth _)
    exact ((congr_read_left l (eta_cong hu hv)).symm.trans (k'.recover z)).trans (k.recover z).symm
  intro i
  obtain ⟨r,hr⟩ := hu i
  obtain ⟨s,hs⟩ := hl i
  obtain ⟨t,ht⟩ := product_cong hl.sq (hv i)
  change m ∣ psi x y l i - psi u v (lift u v w g z) i
  simp only [psi,plus]
  exact ⟨r+2*s-2*t,by grind⟩

end PointCount.Prefix

namespace PointCount.Prefix
open Configuration

theorem Split.transfer {m : Int} {u v x y : Vector9} (h : Split m u v)
    (hu : Cong m x u) (hv : Cong m y v) : Split m x y := by
  have e (a b : Int) (h : m ∣ a-b) (k : m ∣ b) : m ∣ a := by
    have hh := Int.dvd_add h k
    rwa [show a-b+b=a by omega] at hh
  exact ⟨e _ _ hu.sq h.nullU,e _ _ hv.sq h.nullV,transfer_one (hu.dot hv) h.pair⟩

theorem fresh_frame (a b c d m : Int) (h : a^2+b^2+c^2+d^2 = m-1) :
    ∃ (x y : Vector9), Split m x y ∧ Basis m x y 1 1 := by
  let y : Vector9 := fun i =>
    if i = 2 then 1 else if i = 3 then a else if i = 4 then b else
      if i = 5 then c else if i = 6 then d else 0
  let x : Vector9 := fun i => if i=0 then 1 else if i=2 then 0 else -y i
  refine ⟨x,y,⟨⟨1,?_⟩,⟨1,?_⟩,⟨-1,?_⟩⟩,⟨?_,?_⟩⟩
  · simp [dot,x,y,List.finRange_succ]
    grind
  · simp [dot,y,List.finRange_succ]
    grind
  · simp [dot,x,y,List.finRange_succ]
    grind
  · simp [y]
  · simp [det,eta,x,y]

end PointCount.Prefix
