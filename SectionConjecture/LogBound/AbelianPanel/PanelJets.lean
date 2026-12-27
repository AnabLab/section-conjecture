import SectionConjecture.LogBound.AbelianPanel.LevelBoundary
import SectionConjecture.LogBound.PeriodFlags.JetDescent

/-!
# Logarithmic derivatives after choosing the abelian panel

For #2719 and #2721. The adapted basis can be chosen after the
number-field model. Its jet matrix in the smaller field is read off
from the boundary row of the panel itself.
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

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k K] [Algebra k W] [Algebra K W] [IsScalarTower k K W] [Algebra F W]
  [CharZero H.E] [Algebra.IsAlgebraic ℚ H.E] [Algebra H.E W]
  {G : AGp (Sp H.E)} {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
  {L : C(H.Mark, E.total.Lie (base H))}
  {J : AGp (Sp k)} {u : Sp k ⟶ Sp H.E}

/-- Only the ordered torus coordinates are used from T. The first
derivatives of the actual logarithm, in the panel's own Lie basis,
come from its connection evaluated on their dual derivations. -/
theorem Standard.jet_desk {a : Basis (Fin h) ℚ ((single G.alg).HB (base H) ℚ 1)}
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
    (hform : ∀ d i, S.dlog d i = (overBase k d).liftKaehlerDifferential
      (invariant ((cart.liftBasis std.b).coord i) x))
    (σ : F →+* K) (agree : ∀ t, algebraMap K W (σ t) = algebraMap F W t)
    (ind : AlgebraicIndependent ℚ S.y) :
    ∃ T' : FlagData F h, T'.y = T.y ∧ JetOver σ T' S := by
  refine JetOver.descend S ind σ T.y ?_
    (fun j i => std.F.P.matrix φ (T.δ j) (.inl ()) (.inr i)) ?_
  · intro i
    exact (algebraMap K W).injective ((agree _).trans (hy i))
  intro j i
  obtain ⟨D, hD, hs⟩ := T.joint_derivation S hy j
  apply (algebraMap K W).injective
  rw [agree]
  have hr := Panel.Roll.matrix_comm std.F.P φ (algebraMap F W) (T.δ j) D
    (fun x => (hD x).symm)
  rw [std.matrix_eq hL _ hφ, hgen] at hr
  have he := congrArg (fun M => M (.inl ()) (.inr i)) hr
  rw [hform]
  refine he.trans ?_
  rw [← boundaryRow_eq_boundaryConnection]
  simp only [boundaryRow, Matrix.of_apply]
  rw [invariant_cart, ← map_invariant, contract_map _ D hs]

end SectionConjecture.LogBound.AbelianPanel
