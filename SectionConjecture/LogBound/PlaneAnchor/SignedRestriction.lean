import SectionConjecture.LogBound.PlaneAnchor.CentralInfinity
import SectionConjecture.LogBound.PlaneAnchor.IncidenceLift
import SectionConjecture.LogBound.AbelianPanel.RelativeForms

/-!
# Preserving the signed values of an affine representative

The three summands of the source are étale. A one-form on the affine
curve therefore gives a relative cocycle with boundary cochain zero.
Its underlying class extends by the two-chart calculation. The cone
sequence corrects the lift on the same marked source.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems Geo
open AbelianPanel PlaneTest

variable {H : Hall} {I : IncidenceSpread H} [Etale I.O.π] [Etale I.A.π]
  {o a B : Type} [Fintype o] [Fintype a] [Fintype B]
  {Y : I.Face o a B}

local notation "T" => SFT.base (Sp H.A)

private theorem signed_source_degree_one (O A : SchFT H.A) [Etale O.π] [Etale A.π] :
    Subsingleton ((((single O).plus (single A)).plus (single T)).coh (NΓ H.A) |>.E 1) := by
  have : Etale (T).π := by change Etale (𝟙 _); infer_instance
  refine ⟨fun x y => (cohEEquiv _ (NΓ H.A) 1).injective ?_⟩
  funext i
  rcases i with ((i | i) | i)
  · exact (NΓ_subsingleton_high O (i := 1) (fun _ => by simp [O.π.rdim_of_etale])).allEq _ _
  · exact (NΓ_subsingleton_high A (i := 1) (fun _ => by simp [A.π.rdim_of_etale])).allEq _ _
  · exact (NΓ_subsingleton_high T (i := 1) (fun _ => by simp [(T).π.rdim_of_etale])).allEq _ _

/-- Extend an affine representative, preserving its signed boundary cochain in cohomology. -/
theorem AffinePart.represent_of_extension (U : AffinePart Y) (P Q : MvPolynomial (Fin 2) H.A)
    (b : (single I.C).HN 1)
    (hb : pullN 1 (singleMap U.j) b = Column.ringClass U.V (U.differential P Q)) :
    ∃ z, U.Represents P Q z := by
  have := U.smooth
  have := signed_source_degree_one (H := H) I.O I.A
  let α := (cohSingleIso (NΓ H.A) U.V).inv.f 1 ((toNΓ U.V).f 1 (U.differential P Q))
  have hα : ((single U.V).coh (NΓ H.A)).Cycle α := by
    apply Cx.Cycle.map
    exact (NΓ_subsingleton_high U.V (i := 1 + 1) (fun x => by rw [U.dim]; decide)).allEq _ _
  let x := intoN (Cell.cone U.g) (relativeClass (NΓ H.A) U.g α)
  have hx : pullN 1 (inCone U.g) x = pullN 1 (singleMap U.j) b := by
    unfold x
    rw [intoN_restrict, restrict_relativeClass _ _ hα, hb]
    rfl
  obtain ⟨z, hz, -⟩ := incidence_lift U.g I.cone (singleMap U.j) U.sq x b hx
  have hc := relativeClass_cycle (NΓ H.A) U.g hα
  refine ⟨z, hc.map (cohConeIso (NΓ H.A) U.g).inv, hz.trans ?_⟩
  unfold x relativeClass
  rw [Cx.Hom.H_cl _ hc]
  rfl

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread
