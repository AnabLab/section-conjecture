import SectionConjecture.LogBound.PlaneAnchor.IncidencePlane
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.Betti.ManifoldRank
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-!
# Topology of the central plane curve

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721, use Betti regularity
of the entire singular fibre and the closed embedding given by the
original projective coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory PlaneEquation PlaneTest
open OAI.NumberTheory.Transcendence Analytic Betti PeriodBounds MarkedSystems

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J) {B : Type} [Fintype B] [DecidableEq B]
    [DecidableEq S.o] [DecidableEq S.a] (e : Rows S B ≃ FrameLabels d)

/-- The complete central fibre is Betti regular even at its nodes.
Its projection to the plane is a closed embedding at every mark. -/
theorem Restriction.central_regular (s : J.Mark) :
    BettiRegular (r.I.Z.pt (J.seat (J.loc s))) ∧
      BettiRegular ((PSpace (Fin 3)).pt ℂ) ∧
      Topology.IsClosedEmbedding ((r.face e).view s) := by
  have := AnRegular.assembled
  refine ⟨r.I.Z.bettiRegular _, ?_, ?_⟩
  · have := CManifold.metrizableSpace_of_lindelof (CP (Fin 3))
    exact BettiRegular.manifold (X := CP (Fin 3))
  let q := (r.z.comp (SFT.Cart.ofIso W.m)).cast (Category.comp_id _)
  have : IsProper r.I.Z.π := MorphismProperty.of_isPullback (P := @IsProper) q.pb
    (inferInstanceAs (IsProper (model W.a).π))
  have : CompactSpace (r.I.Z.pt (J.seat (J.loc s))) :=
    r.I.Z.π.compactSpace_an (J.seat (J.loc s))
  exact (r.planeView (J.loc s)).continuous.isClosedEmbedding (r.planeView_injective (J.loc s))

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
