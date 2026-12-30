import FiniteBorsuk.HeightLattice
import PointCount.PrefixTotals

noncomputable section
open PointCount SieveData Prefix Configuration Set MeasureTheory
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq

variable {i : ℕ}

set_option maxRecDepth 4096 in
theorem sites_size (hi : i ≤ 16) {k : ℕ} (hk : 0 < k) (t : Tags (J^i)) :
    128*M^2*(J^i)^7 * (sites (M*k) i t).card = (M*k)^9 := by
  have eq : (sites (M*k) i t).card = Prefix.count 0 (M*k)
      (InPrefix M (J^i) Paper.prefixChart (digits t)) := by
    unfold Prefix.count
    rw [← List.toFinset_card_of_nodup (select_nodup (box_nodup _ _) _)]
    apply congrArg Finset.card
    ext a
    rw [sites,HeightArc.mem_permitted,List.mem_toFinset,mem_select,Prefix.mem_box]
  exact (congrArg (fun c => 128*M^2*(J^i)^7 * c) eq).trans
    (Paper.prefix_grid_density (i := i) (t := k) hi hk 0 (digits t))

end FiniteBorsuk.Height
