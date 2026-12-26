import SectionConjecture.LogBound.AbelianPanel.Displacement
import SectionConjecture.LogBound.AbelianPanel.Calibration
import SectionConjecture.LogBound.AbelianPanel.Comparison

/-!
# Reading the two-section periods by a path on an auxiliary group

One path supplies compatible rational and complex functionals.
Pullback in the Hall followed by specialization to the complex fibre
transports the period comparison to the marked pair.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Geo AGp Module

namespace SectionConjecture.LogBound.AbelianPanel

section
variable {H : Hall} {X Z : SchFT H.A} {s₀ s₁ : SFT.base (Sp H.A) ⟶ X}
    {t₀ t₁ : SFT.base (Sp H.A) ⟶ Z} {p : X ⟶ Z} (h₀ : s₀ ≫ p = t₀) (h₁ : s₁ ≫ p = t₁)

lemma pullB_boundary (s : (Sp H.A).pt ℂ) (R : Type) [CommRing R] (r : R) :
    pullB s R 1 (onSections h₀ h₁)
      (δB s R (difference t₀ t₁) (show (0 : ℤ) + 1 = 1 from rfl) (unitB s R r)) =
    δB s R (difference s₀ s₁) (show (0 : ℤ) + 1 = 1 from rfl) (unitB s R r) := by
  unfold onSections pullB δB
  rw [← δS_pullS, pullS_id, LinearMap.id_apply]

end

namespace TwoMarks

variable {A : Type} [CommRing A] {s : A →+* ℂ}
    {X : SchFT ℂ} {x : Option Unit → (SFT.base (Sp ℂ) ⟶ X)}
    {U V : Cell (SchFT A)} (f : V ⟶ U) (g : Along (cell x) V (Sp.map s))
    (p : Route x (Sp.pt (RingHom.id ℂ)))

/-- Read a Betti class by pulling it back to the auxiliary fibre. -/
def reading (R : Type) [CommRing R] : U.HB (Sp.pt s) R 1 →ₗ[R] R :=
  (read x _ R p).comp ((g.pullB R 1 (hol_pt_comp (RingHom.id_comp s))).comp (pullB _ R 1 f))

lemma reading_cast (y : U.HB (Sp.pt s) ℚ 1) :
    reading f g p ℂ (U.coeffB (Sp.pt s) 1 (algebraMap ℚ ℂ) y) = (reading f g p ℚ y : ℂ) := by
  simp only [reading, LinearMap.comp_apply, ← coeffB_pullB, ← Along.coeffB_pullB]
  exact read_coeff _ _ _ _ (algebraMap ℚ ℂ) _

lemma reading_period [Geo.Comparison] (y : U.HN 1) (w : (X.markCell x).HD 1)
    (hw : (cell x).fromN 1 (g.pullN 1 (pullN 1 f y)) = pullD 1 (toMarks x) w) :
    reading f g p ℂ (U.periodN s 1 y) =
      read x (Sp.pt (RingHom.id ℂ)) ℂ p
        (pullB _ ℂ 1 (toMarks x) ((X.markCell x).period (RingHom.id ℂ) 1 w)) := by
  simp only [reading, LinearMap.comp_apply]
  rw [← period_pull, Along.pullB_periodN_complex, hw, period_pullD]

end TwoMarks

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms toForm

variable {H : Hall} {G : AGp (Sp H.E)} (v : H.Mark)
    (Y : G.pt (Sp.pt (algebraMap H.E H.A)))
    [ExpTheory] (z : G.Lie (base H)) (hz : G.exp (base H) z = atMark G Y v)

/-- Use the specified logarithm as displacement at this mark. -/
def logRoute : TwoMarks.Route (fieldMarks Y (H.eval v)) (Sp.pt (RingHom.id ℂ)) :=
  TwoMarks.lineRoute (T := fibreGroup G v) _ _ _ (exp_displacement v Y z hz)

/-- The path integral of a pulled-back invariant form is its value on
the specified logarithm, with ground-field coordinates unchanged. -/
lemma read_log [Geo.Comparison] (h : G.Good) (hb : G.Balanced (base H))
    (ℓ : Dual H.E G.ratLie) :
    let x : Option Unit → (SFT.base (Sp ℂ) ⟶ (fibreGroup G v).alg) := fieldMarks Y (H.eval v)
    TwoMarks.read x (Sp.pt (RingHom.id ℂ)) ℂ (logRoute v Y z hz)
        (pullB _ ℂ 1 (TwoMarks.toMarks x)
          (((fibreGroup G v).alg.markCell x).period (RingHom.id ℂ) 1
            (pairForm (SFT.markMap x) 1 (atFibre (fibreCart G v) ℓ) 0))) =
      extendDual (base H) ℓ z := by
  have ht := h.of_cart (fibreCart G v)
  exact (TwoMarks.read_line (T := fibreGroup G v) _ _ _ (exp_displacement v Y z hz) ht
    (atFibre_closed (fibreCart G v) ℓ) (fibre_line_exact (fibreCart G v) (fibre_base H) h ht hb ℓ)).trans
    (by rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply])

end SectionConjecture.LogBound.AbelianPanel
