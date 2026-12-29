import SectionConjecture.LogBound.KummerPanel.LegendreLine
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Arc
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Root
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Sector

/-!
# The original Legendre sector with multiplier c

Use the same formal arc x = c X over every base point. On the disk
where |c w| < 1 all regular functions on the Legendre line have the
expected Laurent sums.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open LaurentSeries

variable {E : IntermediateField ℚ ℂ} (c : Eˣ)

local notation "c₀" => algebraMap E ℂ (c : E)

private theorem linear_base {A : Type} [CommRing A] [Algebra E A] (k : E) :
    pull c (1 : Aˣ) (algebraMap E (line E).A k) =
      algebraMap A (chart (algebraMap E A c) 1).L (algebraMap E A k) := pull_base ..

private theorem linear_X {A : Type} [CommRing A] [Algebra E A] :
    pull c (1 : Aˣ) ((line E).X ()) =
      algebraMap A (chart (algebraMap E A c) 1).L (algebraMap E A c) *
        (chart (algebraMap E A c) 1).z := linear c

def arc : (line E).A →+* ℂ⸨X⸩ :=
  ((chart (algebraMap E E c) 1).mer (algebraMap E ℂ) 1).comp (pull c (1 : Eˣ))

theorem arc_base (k : E) :
    arc c (algebraMap E _ k) = HahnSeries.C (algebraMap E ℂ k) := by
  rw [arc, RingHom.comp_apply, linear_base, Tab.mer_base, Algebra.algebraMap_self,
    RingHom.id_apply]
  rfl

theorem arc_X : arc c ((line E).X ()) =
    HahnSeries.C c₀ * algebraMap (PowerSeries ℂ) ℂ⸨X⸩ PowerSeries.X := by
  rw [arc, RingHom.comp_apply, linear_X, map_mul, Tab.mer_base, Tab.mer_z,
    PNat.one_coe, pow_one, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

theorem arc_constant {A : Type} [CommRing A] [Algebra E A]
    (x : Sol (algebraMap E ℂ) A) :
    ((chart (algebraMap E A c) 1).mer x.toRingHom 1).comp (pull c (1 : Aˣ)) = arc c := by
  apply (line E).ext_ring
  · intro k
    rw [RingHom.comp_apply, linear_base, Tab.mer_base, Sol.coe_toRingHom, x.commutes, arc_base]
    rfl
  · rintro ⟨⟩
    rw [RingHom.comp_apply, linear_X, map_mul, Tab.mer_base, Sol.coe_toRingHom, x.commutes,
      Tab.mer_z, PNat.one_coe, pow_one, arc_X]
    rfl

theorem tracks {r : ℝ} {v : LaurentSeries.punctured r → (line E).A →+* ℂ}
    (hb : ∀ w k, v w (algebraMap E _ k) = algebraMap E ℂ k)
    (hw : ∀ w, v w ((line E).X ()) = c₀ * w.val) : Tracks v (arc c) := by
  apply tracks_localization (Submonoid.powers (line E).poly)
  intro w p
  change HasSumAt (arc c ((line E).alg p)) w.val (v w ((line E).alg p))
  induction p using MvPolynomial.induction_on with
  | C k =>
    rw [Plain.alg_apply, MvPolynomial.aeval_C, hb, arc_base]
    exact HasSumAt.C _
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    exact hp.add hq
  | mul_X p i hp =>
    cases i
    rw [map_mul, map_mul, map_mul, ← Plain.X, hw, arc_X]
    refine hp.mul ((HasSumAt.C _).mul ?_ w.property.1) w.property.1
    simpa [LaurentSeries.coe_algebraMap] using
      HasSumAt.polynomial (Polynomial.X : Polynomial ℂ) w.val

/-- The marked values on a sector already witness convergence on
the entire punctured disk. -/
theorem sums {r : ℝ} (x : Puiseux.sector r → Sol (algebraMap E ℂ) (line E).A)
    (hx : ∀ z, x z ((line E).X ()) = c₀ * Puiseux.q z.val) :
    Ready (arc c) r ∧ ∀ z a, HasSumAt (arc c a) (Puiseux.q z.val) (x z a) := by
  choose j hj using (surj_lid (r := r))
  let v (w : LaurentSeries.punctured r) := (x (j w)).toRingHom
  have hw (w : LaurentSeries.punctured r) : v w ((line E).X ()) = c₀ * w.val :=
    (hx (j w)).trans (congrArg (c₀ * ·) (congrArg Subtype.val (hj w)))
  have h := tracks c (v := v) (fun w => (x (j w)).commutes) hw
  refine ⟨h.ready, fun z a => ?_⟩
  have e : v (lid z) = (x z).toRingHom := by
    apply (line E).ext_ring
    · intro k
      exact ((x (j (lid z))).commutes k).trans ((x z).commutes k).symm
    · rintro ⟨⟩
      exact (hw _).trans (hx z).symm
  have t := h (lid z) a
  rw [e] at t
  exact t

end SectionConjecture.LogBound.KummerPanel.Legendre
