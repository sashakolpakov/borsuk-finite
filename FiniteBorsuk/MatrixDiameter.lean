module

public import FiniteBorsuk.MatrixPresentation

/-!
# Diameter pairs for a binary bilinear form

For every form one common map on all nonzero matrices realizes the
simultaneous pairing equations at distance √2. Its target dimension
uses the exact rank. The map need not be injective.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Signed

variable {u q t : ℕ} (hq : 2^u = q+1) (B : BinaryForm u t)

set_option synthInstance.maxHeartbeats 80000 in
theorem diameter_map (ℓ : ℕ) :
    ∃ f : Mat (rows q t) ℓ → Space (rankBase q ^ t * ℓ^2),
      (∀ X, X ≠ 0 → ‖f X‖ = 1) ∧
      ∀ X Y, X ≠ 0 → Y ≠ 0 →
        dist (f X) (f Y) ≤ Real.sqrt 2 ∧
        (dist (f X) (f Y) = Real.sqrt 2 ↔ Forbidden (generators hq B) X Y) := by
  obtain ⟨D,hD,hr⟩ := factor (kernel_psd hq B)
  let g := embed (V := Blocks D ℓ) (d := rankBase q ^ t * ℓ^2)
    (by rw [dim_blocks,hr,kernel_rank_eq])
  exact ⟨point g, fun _ hx => point_norm g (W_ne_zero hD (identity_span hq B) hx),
    fun _ _ hx hy => point_dist hD (identity_span hq B) g hx hy⟩

theorem obstruction_of_sample {ι : Type*} [Fintype ι] {ℓ m : ℕ}
    (X : ι → Mat (rows q t) ℓ) (hX : ∀ i, X i ≠ 0)
    {w : ι → ℝ} {a : ℝ} (htotal : 0 < ∑ i, w i)
    (hind : ∀ s : Finset ι, Independent (generators hq B) X s →
      ∑ i ∈ s, w i ≤ a * ∑ i, w i)
    (hm : 0 < m) (hgap : (m : ℝ) * a < 1) :
    NeedsMore (rankBase q ^ t * ℓ^2) m :=
  reduction (kernel_psd hq B) (identity_span hq B) (by rw [kernel_rank_eq])
    hX htotal hind hm hgap

end FiniteBorsuk.MatrixModel.Signed
