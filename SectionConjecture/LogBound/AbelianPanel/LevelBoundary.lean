import SectionConjecture.LogBound.AbelianPanel.BoundaryRow
import SectionConjecture.LogBound.PeriodFlags.InvariantCart
import SectionConjecture.LogBound.PeriodFlags.RowTransport
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TransportLaws

/-!
# The boundary row on the level field

For #2719, #2721, abelian row 7g. The original scalar open may have
a larger constant field than the descended panel. Compare in a common
field by applying both connection matrices to the same tangent vectors.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies FlagInterpolation
open AGp Cell Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

open PeriodFlags

variable {H : Hall} {h : ℕ} {F K W : Type} [Field F] [Field K] [Field W]
    [CharZero F] [CharZero K] [CharZero W]

private theorem matrix_of_coordinates (T : FlagData F h) (P : Panel 2 H (Unit ⊕ Fin h))
    (φ : H.A →+* F)
    (he : ∀ j, P.matrix φ (T.δ j) = boundaryConnection (T.dlog (T.δ j)))
    (δ : Derivation ℚ F F) :
    P.matrix φ δ = boundaryConnection (T.dlog δ) := by
  ext u v
  let a : Derivation ℚ F F →ₗ[F] F :=
    (LinearMap.applyₗ (R := F) (forms φ (P.conn u v))) ∘ₗ
      (KaehlerDifferential.linearMapEquivDerivation ℚ F).symm.toLinearMap
  let b : (Fin h → F) →ₗ[F] F := match u, v with
    | .inl _, .inr i => LinearMap.proj i
    | _, _ => 0
  have hb (z : Fin h → F) : boundaryConnection z u v = b z := by
    cases u <;> cases v <;> rfl
  rw [hb]
  change a δ = b (T.dlog δ)
  rw [T.span δ, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul, map_smul, ← hb, ← he]
  rfl

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k K] [Algebra k W] [Algebra K W] [IsScalarTower k K W] [Algebra F W]
  [CharZero H.E] [Algebra.IsAlgebraic ℚ H.E] [Algebra H.E W]
  {G : AGp (Sp H.E)} {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
  {L : C(H.Mark, E.total.Lie (base H))}
  {J : AGp (Sp k)} {u : Sp k ⟶ Sp H.E}

/-- The boundary row can be verified in a common overfield. It suffices to
compare the generic sections there and the two ordered matrices of first jets. -/
theorem Standard.matrix_cart {a : Basis (Fin h) ℚ ((single G.alg).HB (base H) ℚ 1)}
    (std : Standard E Z a L)
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (φ : H.A →+* F)
    (hφ : (Sp.pt (algebraMap H.E H.A)).map ((algebraMap F W).comp φ) =
      Sp.pt (algebraMap H.E W))
    (cart : Cart u J E.total)
    (e : u.pt (Sp.pt (algebraMap k W)) = Sp.pt (algebraMap H.E W))
    (x : J.pt (Sp.pt (algebraMap k K)))
    (hgen : E.total.map ((algebraMap F W).comp φ) hφ Z =
      cart.pt e (J.map (algebraMap K W) (by simp [IsScalarTower.algebraMap_eq k K W]) x))
    (T : FlagData F h) (S : FlagData K h)
    (hy : ∀ i, algebraMap F W (T.y i) = algebraMap K W (S.y i))
    (hl : ∀ j i, algebraMap F W (T.dlog (T.δ j) i) = algebraMap K W (S.dlog (S.δ j) i))
    (hform : ∀ d i, S.dlog d i = (overBase k d).liftKaehlerDifferential
      (invariant ((cart.liftBasis std.b).coord i) x))
    (δ : Derivation ℚ F F) :
    std.F.P.matrix φ δ = boundaryConnection (T.dlog δ) := by
  refine matrix_of_coordinates T _ φ ?_ δ
  intro j
  obtain ⟨D, hD, hs⟩ := T.joint_derivation S hy j
  suffices (std.F.P.matrix φ (T.δ j)).map (algebraMap F W) =
      (boundaryConnection (T.dlog (T.δ j))).map (algebraMap F W) by
    exact Matrix.ext fun i l => (algebraMap F W).injective (congrFun (congrFun this i) l)
  rw [Panel.Roll.matrix_comm _ φ _ _ D (fun x => (hD x).symm), std.matrix_eq hL _ hφ,
    hgen, ← boundaryRow_eq_boundaryConnection, ← boundaryRow_eq_boundaryConnection,
    boundaryRow_map _ _ (map_zero _)]
  congr 1
  funext i
  rw [Function.comp_apply, hl, hform, invariant_cart, ← map_invariant, contract_map _ D hs]

end SectionConjecture.LogBound.AbelianPanel
