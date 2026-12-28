module

public import FiniteBorsuk.MatrixSplitCount
public import FiniteBorsuk.MatrixSplitChart

/-!
# Congruence counts on the split chart group

The map from the triples used to count additive fibers is a bijection of
sets. Vanishing of their three reductions is exactly membership in the
kernel of the chart group reduction.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Split

variable {k b n m h : ℕ}

def tripleEquivPoint (k b n : ℕ) : Triple k b n ≃ Point k b (ZMod n) where
  toFun p := ⟨p.1.1, p.2, p.1.2⟩
  invFun x := ((x.Z, x.T), x.W)
  left_inv _ := rfl
  right_inv _ := rfl

variable [NeZero n]

def point_configs (b : ℕ) (d : m ∣ n) (L : Block k k n →+ (Fin h → ZMod n)) :
    Finset (Point k b (ZMod n)) :=
  (configs b d L).map (tripleEquivPoint k b n).toEmbedding

@[simp] theorem mem_point_configs (x : Point k b (ZMod n)) (d : m ∣ n)
    (L : Block k k n →+ (Fin h → ZMod n)) :
    x ∈ point_configs b d L ↔
      L ((2 : ZMod n) • C x) = 0 ∧ Point.map (ZMod.castHom d (ZMod m)) x = 1 := by
  have he : Point.map (ZMod.castHom d (ZMod m)) x = 1 ↔
      reduce d x.Z = 0 ∧ reduce d x.W = 0 ∧ reduce d x.T = 0 := by
    constructor
    · intro h
      exact ⟨congrArg Point.Z h, congrArg Point.W h, congrArg Point.T h⟩
    · rintro ⟨hZ, hW, hT⟩
      apply Point.ext
      · exact hZ
      · exact hW
      · exact hT
  rw [point_configs, Finset.mem_map_equiv, he]
  exact mem_configs

theorem point_count [NeZero m] (b : ℕ) (d : m ∣ n)
    (L : Block k k n →+ (Fin h → ZMod n)) :
    Fintype.card (Point k b (ZMod n)) ≤ (point_configs b d L).card * n^h * m^(2*k*b+k*k) := by
  rw [point_configs, Finset.card_map, ← Fintype.card_congr (tripleEquivPoint k b n)]
  exact split_count b d L

end FiniteBorsuk.MatrixModel.Split
