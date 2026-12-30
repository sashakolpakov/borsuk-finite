import PointCount.PrefixSlice

/-!
Populate the chart with distinct inputs to the correction map. The
first five parameters can be recovered from their residues after the
two-coordinate move. For every choice of the five parameters at least
m²/8 pairs remain, prior to the correction with multiplicity m/4.
-/

set_option autoImplicit false
namespace PointCount.Prefix.Slice
open Configuration Pairs Bipartite
variable {m : Nat} {u v P V W : Vector9} {D w g : Int}

private abbrev Tuple (m : Nat) := Fin 5 → Fin m

private def position (i : Fin 5) : Fin 7 :=
  if h : i.val < 3 then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩

private def ins (z : Vec 5) : Param :=
  fun i => if h : i.val < 3 then z ⟨i.val,by omega⟩ else
    if h' : i.val = 3 ∨ i.val = 6 then 0 else z ⟨i.val-1,by omega⟩

private theorem ins_pos (z : Vec 5) (i : Fin 5) : ins z (position i) = z i := by
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 from by omega with
    rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem move_pos (x e P W : Vector9) (p : Pair) (i : Fin 5) :
    read e (move P W x p) (position i) = read e x (position i) := by
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 from by omega with
    rfl|rfl|rfl|rfl|rfl <;> simp +decide [read,position,move,plus,E]

private def base (u v : Vector9) (w g : Int) (d : Tuple m) :=
  lift u v w g (ins (digits d))

private theorem recover (k : Basis m u v w g) (d : Tuple m) (P W : Vector9) (p : Pair) :
    Cong m (fun i => read (eta u v) (move P W (base u v w g d) p) (position i))
      (digits d) := by
  intro i
  simp only [move_pos,base]
  simpa only [ins_pos] using k.recover (ins (digits d)) (position i)

private noncomputable def pairs (P W x : Vector9) (m : Nat) :=
  good (origin P W x) m (bit P W x)

private noncomputable def population (u v P W : Vector9) (w g : Int)
    (L : List (Tuple m)) :=
  L.flatMap fun d => (pairs P W (base u v w g d) m).map (fun p => (d,p))

private theorem population_lower (hm : 0 < m) (even : 2 ∣ m)
    (u v P W : Vector9) (w g : Int) (L : List (Tuple m)) :
    L.length * m^2 ≤ 8 * (population u v P W w g L).length := by
  unfold population
  induction L with
  | nil => simp
  | cons d ds ih =>
    rw [List.length_cons,Nat.add_mul,Nat.one_mul,List.flatMap_cons,
      List.length_append,List.length_map,Nat.mul_add,Nat.add_comm (_ * m^2)]
    exact Nat.add_le_add (lower hm even _ _) ih

/-- Kernel mean bound, expressed using an integer count on any box of side m. -/
theorem mean (h : Slice m u v P V W D) (k : Basis m u v w g)
    (hm : 0 < m) (dv : 4 ∣ m) (o : Param) :
    m^7 ≤ 2*m*count o m (Test m u v w g) := by
  let L := population u v P W w g (codes m 5)
  let F := fun a : Tuple m × Pair => move P W (base u v w g a.1) a.2
  have nd : L.Nodup := by
    apply flat_unique (codes_nodup m 5)
    · intro d _
      exact map_unique (nodup _ _ _) _ (fun _ _ _ _ eq => (Prod.mk.inj eq).2)
    · intro d _ e _ z hd he
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hd
      obtain ⟨p',_,eq⟩ := List.mem_map.mp he
      exact (Prod.mk.inj eq.symm).1
  have mem (d : Tuple m) (p : Pair) (hp : (d,p) ∈ L) :
      p ∈ pairs P W (base u v w g d) m := by
    obtain ⟨e,_,h'⟩ := List.mem_flatMap.mp hp
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact hq
  have orth : ∀ a ∈ L, Orth m u v (F a) := fun _ _ => h.orth (k.orth _) _
  have valid : ∀ a ∈ L, NullPair.Ready m P V (F a) :=
    fun a ha => h.ready hm _ (mem a.1 a.2 ha)
  have inj : ∀ a ∈ L, ∀ b ∈ L, Cong m (F a) (F b) → a = b := by
    rintro ⟨d,p⟩ hd ⟨e,q⟩ he eq
    have cred : d = e := by
      apply digits_inj
      exact (recover k d P W p).symm.trans ((show Cong m _ _ from
        fun i => read_cong (eta u v) eq (position i)).trans (recover k e P W q))
    subst e
    have g₁ := (mem_good.mp (mem d p hd)).1
    have g₂ := (mem_good.mp (mem d q he)).1
    exact congrArg (fun x => (d,x)) (g₁.eq g₂ (h.pair_cong eq))
  have lo : m^7 ≤ 8 * L.length := by
    have r := population_lower hm (Nat.dvd_trans (by decide) dv) u v P W w g (codes m 5)
    rw [codes_length,← Nat.pow_add] at r
    exact r
  have hi := h.nulls.compressed_count k hm dv L nd F orth valid inj o
  refine Nat.le_trans lo (Nat.le_trans (Nat.mul_le_mul_left 8 hi) ?_)
  rw [← Nat.mul_assoc,show 8*(m/4)=2*m by have := Nat.mul_div_cancel' dv; omega]
  exact Nat.le_refl _
end PointCount.Prefix.Slice
