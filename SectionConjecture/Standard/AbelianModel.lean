import OAI.NumberTheory.Transcendence.Geo.Spread.UnifAGp
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import OAI.NumberTheory.Transcendence.MixedTate.AV.Division
import OAI.NumberTheory.Transcendence.Proofs.GeometricComparisons
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.DivConnected
import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-!
# Spreading the Tate representation

For the arithmetic part of the homothety argument for (11.4), an abelian variety
in characteristic zero admits a model over a finitely generated integral ring.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open AGp Filter Spread

/-- An abelian variety in characteristic zero spreads out to an abelian scheme over a
finitely generated subring of its field of definition. -/
theorem exists_integral_abelian_model {F : Type} [Field F] [CharZero F]
    {A : AGp (Sp F)} (hA : A.AbVar) :
    ∃ (R : Subalgebra ℤ F), Algebra.FiniteType ℤ R ∧
      ∃ (B : AGp (Sp R)), B.AbVar ∧ Nonempty (Cart (Sp.map R.val.toRingHom) A B) := by
  classical
  have : BasicFacts.{0} := BasicFacts.assembled
  let S := (RingTower.fg ℤ F).spec
  obtain ⟨L, g, ⟨u⟩⟩ := (spread_agp S A (by change IsFP A.alg.π; constructor)).exists
  obtain ⟨M, hM, hb⟩ := ((u.alg.spread _ hA.smooth).and
    (u.alg.spread _ hA.projective)).from_scope.exists
  let R := Algebra.adjoin ℤ (M : Set F)
  let B : AGp (Sp R) := g.val (Scope.up hM ⊥)
  let c : Cart (Sp.map R.val.toRingHom) A B := u.cart (i := Scope.up hM ⊥) (j := ⊤) le_top
  have sm : Smooth B.alg.π := (hb ⊥).1
  have pr : IsProjective B.alg.π := (hb ⊥).2
  have : IsProper B.alg.π := IsProjective.isProper _
  have : IsDominant (Sp.map R.val.toRingHom) := Deligne.dominant_sp_map _ Subtype.val_injective
  refine ⟨R, Algebra.FiniteType.adjoin_of_finite M.finite_toSet, B,
    ⟨⟨sm, geom_conn_of_dom B.alg.π.isOpenMap c ?_⟩, pr⟩, ⟨c⟩⟩
  intro n hn
  rw [← AGp.end_natCast]
  exact (hA.toGood.division (Nat.cast_ne_zero.mpr hn)).2.2

end SectionConjecture.Standard
