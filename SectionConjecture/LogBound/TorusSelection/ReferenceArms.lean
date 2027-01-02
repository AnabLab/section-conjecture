import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths
import SectionConjecture.LogBound.SeedEstimates.DeskRoutePasses

/-!
# One field map for the arms of the auxiliary section

Trmark 164–211. The base point on the line need not be generic. It
suffices that the arm maps on the auxiliary section factor through
a common hall at a generic point. A loop on the desk then induces
one field map on all the arms. In particular the invariant vector
shifted to the auxiliary mark is fixed at every finite precision.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix

noncomputable section

variable {H D : Hall} {R₀ : Type} [CommRing R₀]
  (κ : H.A →+* R₀) {u : R₀ →+* ℂ} {s : H.Mark} (hs : u.comp κ = (H.loc s).toRingHom)
  {O : VariationTuple} (f : ∀ j, Pass H (O.U j))
  (b : D.A →+* R₀) {m : D.Mark} (hb : u.comp b = (D.loc m).toRingHom)
  (gen : Function.Injective (D.loc m))
  (g : ∀ j, Hom D (O.U j)) (factor : ∀ j, κ.comp (f j).ψ = b.comp (g j).ψ)

include hs hb gen factor in
/-- Pull the loop back to each arm through the same intermediate point. -/
theorem desk_along (γ : EtalePathAction.Line u u) :
    let x : O.Mark := fun j => (f j).lift s
    ∃ (φ : ℂ →+* ℂ) (w : O.Along φ x x),
      (fun j => (f j).sendLift s s (deskRoute κ hs hs γ)) = w.route := by
  intro x
  have loc (j) : (g j).pt (D.loc m) = (O.U j).loc (x j) := by
    apply Sol.ext
    intro z
    have e := desk_lift (f j) κ hs
    rw [factor, ← RingHom.comp_assoc, hb] at e
    exact RingHom.congr_fun e z
  obtain ⟨φ, c, he⟩ := D.via_full gen gen (deskRoute b hb hb γ)
  have w : O.Along φ.toRingHom x x := by
    intro j
    ext z
    change φ ((O.U j).loc (x j) z) = (O.U j).loc (x j) z
    rw [← loc]
    exact c _
  refine ⟨φ.toRingHom, w, funext fun j => ?_⟩
  have sent : (g j).send (loc j) (loc j) (deskRoute b hb hb γ) =
      deskRoute (κ.comp (f j).ψ) (desk_lift (f j) κ hs) (desk_lift (f j) κ hs) γ := by
    have e : u.comp (b.comp (g j).ψ) = ((O.U j).loc (x j)).toRingHom :=
      (factor j) ▸ desk_lift (f j) κ hs
    refine Eq.trans ?_ (deskRoute_congr (factor j).symm e e
      (desk_lift (f j) κ hs) (desk_lift (f j) κ hs) γ)
    exact mapEtalePath_comp_of_eq _ _ _ (Sp.map_comp _ _) _ _ _ _ _ _ _
  rw [sendLift_deskRoute, ← sent, ← he]
  exact (g j).send_via (loc j) (loc j) φ.toRingHom c

local instance : Digit := ⟨2, Nat.prime_two⟩

include hs hb gen factor in
/-- Shift an invariant vector to the chosen mark before reducing. -/
theorem desk_invariant {I : Type} [DecidableEq I] [Fintype I] (V : TensorPresentation O I)
    {X : ArithmeticSystem 2 H I} (h : X.Integral)
    (proj : ∀ s t (r : H.Route (H.loc s) (H.loc t)), h.trZ s t r =
      V.tr (x := fun j => (f j).lift s) (y := fun j => (f j).lift t)
        (fun j => (f j).sendLift s t r))
    (ds : O.Same O.cp (fun j => (f j).lift s)) {v : I → ℤ} (hv : V.InvariantVector v)
    (n : ℕ) (γ : EtalePathAction.Line u u) :
    (ArithmeticSystem.toDigitRing n (h.trZ s s (deskRoute κ hs hs γ))).val *ᵥ
      (fun i => (((V.shift ds).val *ᵥ v) i : ZMod (2 ^ n))) =
      fun i => (((V.shift ds).val *ᵥ v) i : ZMod (2 ^ n)) := by
  obtain ⟨φ, w, hw⟩ := desk_along κ hs f b hb gen g factor γ
  rw [proj, hw]
  exact invariant_level V ds ds w hv n

end
end SectionConjecture.LogBound.SeedEstimates.RootedSweep
