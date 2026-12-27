import SectionConjecture.LogBound.TraceCharts.SheetAlgebras

/-!
# The same room points after extension of the central base

Trmark 189–209. A marking issued over an integral spread is evaluated
on a translated cover that may have several components.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts.SheetAlgebras

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds

variable {A G U E Ω : Type} [CommRing A] [Group G] [CommRing U] [CommRing E]
  [CommRing Ω] {C : PuncturedLineData A} {c : A} {F : Torsor C.B G} {e : ℕ+}

/-- On extension of the spread, the point sets of a central sheet
are equivalent, with identical readings of every room function. -/
theorem extend_sheet (r : Room c F e) {b : A →+* U} {b' : A →+* E}
    (h : ClearOver C c b) (h' : ClearOver C c b') (f : U →+* E)
    (comm : f.comp b = b') (χ : E →+* Ω) :
    ∃ q : Sol (χ.comp f) (Sheet r h) ≃ Sol χ (Sheet r h'),
      ∀ x z, q x (res r h' z) = x (res r h z) := by
  -- After `f`, the central map over `b` is the central map over `b'`, by uniqueness.
  have hc : f.comp (central r h) = central r h' := by
    refine central_unique r h' _ ?_
    rw [RingHom.comp_assoc, central_rail, ← comm]
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom,
      Polynomial.hom_eval₂, map_zero]
  have hχ : (χ.comp f).comp (central r h) = χ.comp (central r h') := by
    rw [RingHom.comp_assoc, hc]
  -- Changing the map that indexes `Sol` along an equality keeps every evaluation.
  have cast_apply {φ ψ : r.D →+* Ω} (eq : φ = ψ) (y : Sol φ r.E) (z : r.E) :
      Equiv.cast (congrArg (fun φ => Sol φ r.E) eq) y z = y z := by
    subst eq
    rfl
  refine ⟨(solEquiv r h (χ.comp f)).trans
    ((Equiv.cast (congrArg (fun φ => Sol φ r.E) hχ)).trans (solEquiv r h' χ).symm),
    fun x z => ?_⟩
  calc _ = Equiv.cast (congrArg (fun φ => Sol φ r.E) hχ) (solEquiv r h (χ.comp f) x) z := by
        rw [Equiv.trans_apply, Equiv.trans_apply, ← solEquiv_apply r h' χ,
          Equiv.apply_symm_apply]
    _ = x (res r h z) := (cast_apply hχ _ z).trans (solEquiv_apply r h (χ.comp f) x z)

end SectionConjecture.LogBound.TraceCharts.SheetAlgebras
