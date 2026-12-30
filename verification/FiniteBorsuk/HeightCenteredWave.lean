import FiniteBorsuk.HeightLattice
import FiniteBorsuk.HeightArcIntegral
import FiniteBorsuk.HeightArcSpace

/-!
# The real approximation on a retained rational arc

Uniform averaging uses the actual allowed residue classes modulo L.
At fixed rational center r we retain its arithmetic character and
apply the real oscillatory integral at frequency t to the occupancies.
-/

noncomputable section
open PointCount SieveData Configuration
open scoped Classical
namespace FiniteBorsuk.Height.Centered
open HeightArc.Smooth RealTransfer.Arc

def rho (i : ℕ) : ℝ := 1 / (128 * (M:ℝ)^2 * ((J:ℝ)^i)^7)

def gridSum (A B : Finset Vector9) (L i : ℕ) (o : Tags (J^i)) (r : Center) (t : ℝ) : ℂ :=
  (∑ a ∈ sites L i o, ∑ b ∈ sites L i o,
    Sampling.wave (dot a b) (r.val:ℝ) * localIntegral
      (fun z => (occupancy A L a z : ℂ)) (fun z => (occupancy B L b z : ℂ)) t) /
         ((sites L i o).card:ℂ)^2

end FiniteBorsuk.Height.Centered
