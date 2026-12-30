import FiniteBorsuk.HeightLower
import FiniteBorsuk.HeightSiteAverage

/-! The principal contribution before multiplying by R². For a
larger grid modulus this is the corresponding comparison integral. -/
noncomputable section
open PointCount SieveData Configuration MeasureTheory Scales
open scoped RealInnerProductSpace Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq
local instance : NeZero J := ⟨Paper.J_pos.ne'⟩

def childSites (L i : ℕ) (t : Tags (J^i)) (u : Tags J) :=
  sites L (i+1) (extend J i (t,u))

def childMean (A : Finset Vector9) (L i : ℕ) (t : Tags (J^i)) (u : Tags J) :=
  siteField A L (i+1) (extend J i (t,u))

def mainTerm (A B : Finset Vector9) (L i : ℕ) (t : Tags (J^i)) :=
  digitLaw.total fun u v =>
    pairMass incidence (childMean A L i t u) (childMean B L i t v)

variable {C : List Vector9} {i : ℕ} {x y : Space} {t : Tags (J^i)}

theorem nearby_major (h : C.Sublist Paper.A) (hi : i < 16) (x : Space) (u : Tags J) :
    Majorizes i x ((trimmedSet h).observed (i+1) (extend J i (t,u)))
      (childMean (nearby C i t x).toFinset M i t u) :=
  ⟨site_measurable _ _ _ _,site_range Paper.prefix_modulus_pos _ _ _,
    fun _ hz => (empirical_site h hi u hz).ge⟩

theorem mainTerm_lower (h : C.Sublist Paper.A) (hi : i < 16)
    (hx : x ∈ (empirical h).good i t) (hy : y ∈ (empirical h).good i t)
    (hne : ‖x‖ = ‖y‖) (ho : ⟪x,y⟫ = 0) :
    lambda * (41/10^18) * s i ^ 17 ≤
      mainTerm (nearby C i t x).toFinset (nearby C i t y).toFinset M i t :=
  principal_lower (fun u => (empirical h).data (i+1) (extend J i (t,u)))
    (fun u => (trimmedSet h).observed (i+1) (extend J i (t,u))) digitLaw
    ((empirical h).childField_measurable i t) (fun _ => field_measurable _ _ _ _)
    (fun u => (trimmedSet h).observed_range (i := i+1) hi (extend J i (t,u)))
    (fun u => (trimmedSet h).mass_formula (i+1) hi (extend J i (t,u)))
    hx hy hne ho (nearby_major h hi x) (nearby_major h hi y)

end FiniteBorsuk.Height
