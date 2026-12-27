import SectionConjecture.LogBound.TorusSelection.Setup
import SectionConjecture.LogBound.TorusCharts.MarkedVertices

/-!
# The marked cover at the fixed tower

Trperiod 387–412 and trmark 95–119, 175–186. Choose the open for the
scalar functions at zero, before specifying the generic marking field.
Then take prime-to-2p torsion in the restricted open and interpolate
paths with the actual fixed section and tower generators.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

open SAV AV Vertical TorusCharts MvPolynomial
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G X m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- Start with a nonempty scalar open on the projected universal
extension, before the choice of the generic marking field. -/
theorem scalar_open (l : o.Charts f.π.toProjector) :
    ∃ (U : ScalarOpen l.φ.W.family) (a : U.At 0),
      IsDomain (MvPolynomial (Fin f.π.a) U.C.R) ∧
      ∀ i, evaluate a.χ (U.t.values 0) (U.z i) = 1 := by
  obtain ⟨U, a, h⟩ := ScalarOpen.exists_at l.φ.W.family 0
  exact ⟨U, a, U.domain a, h⟩

/-- A single centre for the given finite family. Its order constraint
and spread are fixed before prescribing the paths at the lifts. Every
path request gives a presentation in the generators of this very tower. -/
theorem Setup.centred_spread (e : Setup l) {U : ScalarOpen l.φ.W.family} (a : U.At 0)
    (K L : Type) [Field K] [Field L] [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
    [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (s : Set L) (hs : s.Finite) :
    ∃ B : Centre U (2 * p) K L, s ⊆ Set.range B.M.e ∧
      (∀ y ∈ s, y ≠ 0 → ∃ u : B.ringˣ, B.M.e u = y) ∧
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      ∀ {J I H : Type} [Finite J] [Fintype I] [Fintype H] (D : B.Paths J I H) (σ : k →+* ℂ),
        Nonempty (D.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨B, hreg, hu⟩ := Centre.choose a (Nat.mul_pos (by decide : 0 < 2) hp) K s hs
  refine ⟨B, hreg, hu, ?_, B.card, fun D σ => D.translate σ l.sectionAtZero _ e.gen⟩
  exact (Nat.card_pos_iff.mp (by rw [B.card]; exact Module.finrank_pos)).1

end SectionConjecture.LogBound.TorusSelection
