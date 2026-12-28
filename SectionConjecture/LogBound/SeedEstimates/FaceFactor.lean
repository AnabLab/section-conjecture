import SectionConjecture.LogBound.SeedEstimates.FaceSheet
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Tags

/-!
# Horizontal factors determined by the finite sheet

A reading of a full level frame from the central sheet is specified
on a single fibre and commutes with its loops. Descend this map
before choosing an algebraic sheet. Then the same algebra map gives
both the regular section and its original centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift

open AlgebraicGeometry OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open HodgeBounds PuiseuxBounds EtalePathAction TraceCharts SheetAlgebras

variable {S : Bottom} {M : MarkedChart S}
    [ConnectedSpace (PrimeSpectrum S.A)]
    (r : Room S.c M.F M.e) (c : ClearOver S.C S.c (RingHom.id S.A))
    {R G : Type} [CommRing R] [Group G] [Algebra R S.A] (T : Torsor R G)

local notation "D" => T.baseChange S.A
local notation "b" => algebraMap R S.A

/-- The descent is common to all sheets. No choice of a translate or
an embedding of the receiver is involved here. -/
theorem factor_of_loops {x : S.A →+* ℂ}
    (f : Sol x (Sheet r c) → Sol x (D).A)
    (loops : ∀ (p : Line x x) s, sol p (f s) = f (sol p s)) :
    ∃ φ : (D).A →ₐ[S.A] Sheet r c,
      (∀ s, s.comp φ = f s) ∧
      ∀ (U : Coords S) {E : Type} [CommRing E] {β : S.A →+* E}
        (h : ClearOver S.C S.c β) {χ : E →+* qbar} (δ : Sol χ (Sheet r h))
        (base : M.q = χ.comp β),
        let L := fromSheet U M r h δ base
        ∃ ι : Sol (L.faceBase.comp b) T.A,
          (∀ a, ι a = Sol.tensorEquiv ((L.faceSheet c).comp φ) a) ∧
          ∀ (t : Sol M.q (Sheet r c)), (∀ x, t (res r c x) = δ (res r h x)) →
            ∀ a, MvPowerSeries.constantCoeff (L.faceTaylor (ι a)) =
              Sol.tensorEquiv (t.comp φ) a := by
  obtain ⟨φ, hφ⟩ := EtalePathAction.full f loops
  refine ⟨φ, hφ, ?_⟩
  intro U E _ β h χ δ base L
  refine ⟨Sol.tensorEquiv ((L.faceSheet c).comp φ), fun _ => rfl, ?_⟩
  intro t ht a
  have same : L.facePoint c = t := by
    apply (solEquiv r c M.q).injective
    exact Sol.ext fun x => (fromSheet_res U M c r h δ base x).trans (ht x).symm
  exact congrArg (fun s : Sol M.q (Sheet r c) => Sol.tensorEquiv (s.comp φ) a) same

end SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift
