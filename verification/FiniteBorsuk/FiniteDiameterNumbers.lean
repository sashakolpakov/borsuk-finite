import FiniteBorsuk.FiniteDiameter
import FiniteBorsuk.RealSharpRates
import FiniteBorsuk.Finite44

/-! Identify the maximum defined via small covers in Section 1 with
the uniform coloring minimum used in the growth-rate corollary. -/
open Set Metric
open scoped Classical
namespace FiniteBorsuk.FiniteDiameter
open RealSharp
variable {d : ℕ}

theorem numbers_eq (hd : 0 < d) : bFin d = finiteBorsukNumber d := by
  have top := bFin_greatest hd
  obtain ⟨S,hS,hp,hb⟩ := top.1
  have pos : 0 < bFin d := by
    have ne : S.Nonempty := by
      by_contra! h
      rw [h,diam_empty] at hp
      exact hp.false
    obtain ⟨x,hx⟩ := ne
    obtain ⟨c⟩ := (cover_iff hS hp).mp (minimum_cover hS hp).1
    exact hb ▸ Nat.zero_lt_of_lt (c ⟨x,hx⟩).isLt
  apply le_antisymm
  · rw [← hb]
    apply (minimum_cover hS hp).2
    obtain ⟨f,hf⟩ := borsuk_minimum d S hS
    apply (cover_iff hS hp).mpr
    refine ⟨SimpleGraph.Coloring.mk (fun x => f x.val) ?_⟩
    intro x y e h
    have ne : x.val ≠ y.val := by
      intro eq
      change dist x.val y.val = diam S at e
      rw [eq,dist_self] at e
      exact hp.ne e
    exact (hf _ x.property _ y.property h ne).ne e
  · apply Nat.sInf_le (s := {k | borsukColorable d k})
    intro T ht
    let i : Fin (bFin d) := ⟨0,pos⟩
    by_cases h : 0 < diam T
    · have le : minimum T h ≤ bFin d := top.2 ⟨T,ht,h,rfl⟩
      obtain ⟨c⟩ := SimpleGraph.Colorable.mono le ((cover_iff ht h).mp (minimum_cover ht h).1)
      refine ⟨fun x => if hx : x ∈ T then c ⟨x,hx⟩ else i,?_⟩
      intro x hx y hy eq _
      simp only [dif_pos hx,dif_pos hy] at eq
      exact lt_of_le_of_ne (dist_le_diam_of_mem ht.isBounded hx hy) (fun he =>
        c.valid (show (graph T h).Adj ⟨x,hx⟩ ⟨y,hy⟩ from he) eq)
    · exact ⟨fun _ => i,fun _ hx _ hy _ ne => (h ((dist_pos.mpr ne).trans_le
        (dist_le_diam_of_mem ht.isBounded hx hy))).elim⟩

theorem lower_bound (hd : 44 ≤ d) : d + 2 ≤ bFin d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨S,hs,e,h⟩ := finite_borsuk k
  have hp : 0 < diam S := by rw [e]; positivity
  have bound : minimum S hp ≤ bFin (44+k) :=
    (bFin_greatest (by omega : 0 < 44+k)).2 ⟨S,hs,hp,rfl⟩
  have big : ¬minimum S hp ≤ 45+k := fun le =>
    h ((cover_iff hs hp).mpr (SimpleGraph.Colorable.mono le
      ((cover_iff hs hp).mp (minimum_cover hs hp).1)))
  omega

end FiniteBorsuk.FiniteDiameter
