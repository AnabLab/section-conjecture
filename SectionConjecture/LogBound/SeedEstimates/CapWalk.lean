import SectionConjecture.LogBound.SeedEstimates.PortPrefix
import SectionConjecture.LogBound.SeedEstimates.TupleReturn

/-!
# Transport between two stationary ends of an ordered cap

Trmark 189–211. The ordered tuple is fixed, but the two families
of arcs can be based at different points on the face. The walk
on the open line determines the change between the two prefixes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration Tangent Transport
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems
open RootedSweep

variable {D Z : Hall} {O : VariationTuple} {R W : Type} [CommRing R] [CommRing W]
    {E : Edge R W} {a : Ray E.A} {b : R →+* ℂ}
    (sq : ∀ j, UnitSquare E (O.B j).edge)
    {α : ∀ j, Arc (O.B j)}

/-- The data from one endpoint used by a square, independently
of the arcs on the other endpoint. -/
structure AtOrigin (b : R →+* ℂ) (a : Ray E.A) (o : Origin (withArcs O α)) : Prop where
  face (j) : b.comp (sq j).face = (α j).base.toRingHom
  sends (j) : (sq j).Sends a (o.ray j)

variable {τ z : ℂ} {f : (withArcs O α).RayLift (RingHom.id ℂ) 0 τ}
    {H : Correction (withArcs O α)} {r : ℝ} {order : ℕ+}

theorem at_origin (p : End f H z) {u : W →+* ℂ} (h : E.Runs a b u)
    (clear : Clear f H r) (hz : ‖z‖ ≤ r)
    (cap : AlongCap E f H z b a sq order) :
    AtOrigin (O := O) sq b a (α := α) p.origin where
  face j := (cap.face j).trans (f j).via.symm
  sends := cap.sends p h clear hz

variable [Current] {a₀ : Ray E.A} {b₀ : R →+* ℂ} {u₀ u : W →+* ℂ}
    {I : Type} [Fintype I] [DecidableEq I] (V : TensorPresentation O I)
    (ports : ∀ j, Pass Z (O.U j)) (m : Z.A →+* W)
    (maps : ∀ j, m.comp (ports j).ψ = (sq j).openMap)
    (h₀ : E.Runs a₀ b₀ u₀) (h : E.Runs a b u)
    {x y : Z.Mark} (i : u₀.comp m = (Z.loc x).toRingHom) (k : u.comp m = (Z.loc y).toRingHom)
    {β : ∀ j, Arc (O.B j)}
    {s : Origin (withArcs O α)} {t : Origin (withArcs O β)}
    (hs : AtOrigin (O := O) sq b₀ a₀ (α := α) s)
    (ht : AtOrigin (O := O) sq b a (α := β) t)
    (sx : s.mark = projected O ports x) (ty : t.mark = projected O ports y)

include maps sx ty in
/-- The exact walk, with no change of the markings over either end. -/
theorem cap_walk (γ : Tangent.Route b₀ b) :
    (composite_integral V ports).trZ x y (send m i k (E.up h₀ h γ)) =
      V.tr (x := s.mark) (y := t.mark) (fun j =>
        (O.B j).edge.up (s.runs j) (t.runs j) (send (sq j).face (hs.face j) (ht.face j) γ)) := by
  have src (j) : u₀.comp (sq j).openMap = O.loc s.mark j := by
    rw [sx]
    exact tuple_loc ports m x i _ maps j
  have dst (j) : u.comp (sq j).openMap = O.loc t.mark j := by
    rw [ty]
    exact tuple_loc ports m y k _ maps j
  refine (tuple_walks m x y i k V ports _ _ sx ty _ maps src dst _).trans ?_
  apply congrArg V.tr
  funext j
  have nz : (O.B j).edge.t ≠ 0 := by
    intro zero
    have ne := ((O.B j).edge.loc_unit.map (O.loc t.mark j)).ne_zero
    exact ne (by rw [zero, map_zero, map_zero])
  exact (sq j).send_up nz h₀ h (s.runs j) (t.runs j) (hs.face j) (ht.face j)
    (src j) (dst j) (hs.sends j) (ht.sends j) γ

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
