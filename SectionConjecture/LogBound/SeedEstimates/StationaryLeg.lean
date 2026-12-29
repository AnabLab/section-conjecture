import SectionConjecture.LogBound.SeedEstimates.CapFamily
import SectionConjecture.LogBound.SeedEstimates.PassiveMarks
import SectionConjecture.LogBound.SeedEstimates.StationaryEq
import SectionConjecture.LogBound.SeedEstimates.ClearBridge

/-!
# The passive path on two prescribed stationary rays

Trmark 194–212 and 426–433. The two cap disks may have been chosen
independently. Interpolate their logarithms before lifting to the
open mark fixed by the issued source.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CuspLine

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped unitInterval

variable [Current]

private theorem on_family {Z : Hall} {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    (m : Z.A →+* W) (r : I → E.RootDiagram) (family : E.Family (fun t => (r t).ray))
    {x y : R →+* ℂ} {u v : W →+* ℂ} {a b : Ray E.A}
    (h : E.Runs a x u) (k : E.Runs b y v) {z : Z.Mark}
    (last : v.comp m = (Z.loc z).toRingHom)
    (θ : Path x y) (base : ∀ t, (r t).x = θ t)
    (start : a = (r 0).ray ∧ u = (r 0).u) (finish : b = (r 1).ray ∧ v = (r 1).u) :
    ∃ (w : Z.Mark) (first : u.comp m = (Z.loc w).toRingHom)
      (γ : Path.Homotopic.Quotient w z),
      send m first last (E.up h k (sail θ)) = Z.sail (γ.map Z.loc) := by
  have hx := (base 0).trans θ.source
  have hy := (base 1).trans θ.target
  obtain ⟨rfl, rfl⟩ := start
  obtain ⟨rfl, rfl⟩ := finish
  subst x y
  obtain ⟨w, first, γ, _, leg⟩ := RootedSweep.RoomCap.passive_marks m r family last θ base
  exact ⟨w, first, .mk γ, leg⟩

variable {J : Hall} (C : Cage J) (hc : C.cusp) (d : ℕ+)

local notation "E" => rooted C hc d

/-- Lift the original face path to the punctured line, arriving
at the prescribed mark, without changing either endpoint ray. -/
theorem stationary_leg
    {x y : J.A →+* ℂ} {u v : (edge C hc).Deck d →+* ℂ} {a b : Ray (E).A}
    (h : (E).Runs a x u) (k : (E).Runs b y v)
    {τ₀ τ₁ : ℂ} (θ : Path x y) {z : C.W.Mark}
    (last : v.comp (projection C hc d) = (C.W.loc z).toRingHom)
    (left : ∀ t i, a.point t (passive C hc d i) = x i)
    (right : ∀ t i, b.point t (passive C hc d i) = y i)
    (log₀ : ∀ t, a.z t = rayLog τ₀ t / (d.val : ℂ))
    (log₁ : ∀ t, b.z t = rayLog τ₁ t / (d.val : ℂ)) :
    ∃ (w : C.W.Mark) (first : u.comp (projection C hc d) = (C.W.loc w).toRingHom)
      (γ : Path.Homotopic.Quotient w z),
      send (projection C hc d) first last ((E).up h k (sail θ)) =
        C.W.sail (γ.map C.W.loc) := by
  obtain ⟨p, cl⟩ := clear_bridge C hc θ (stationary_clear C hc d h left log₀)
    (stationary_clear C hc d k right log₁)
  let r (t : I) := cap C hc d continuous_const (cl t)
  have fam : (E).Family (fun t => (r t).ray) :=
    cap_family C hc d (fun _ => continuous_const) cl p.continuous
      (θ.continuous.comp continuous_fst)
  refine on_family _ r fam h k last θ (fun _ => rfl) ?_ ?_
  · exact stationary_eq_at C hc d h left log₀ θ.source p.source (cl 0)
  · exact stationary_eq_at C hc d k right log₁ θ.target p.target (cl 1)

end SectionConjecture.LogBound.SeedEstimates.CuspLine
