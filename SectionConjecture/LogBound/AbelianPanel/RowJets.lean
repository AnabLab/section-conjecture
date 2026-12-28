import SectionConjecture.LogBound.AbelianPanel.LevelBoundary
import SectionConjecture.LogBound.PeriodFlags.JetDescent
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CommonSpread

/-!
# The abelian panel on the joint fraction desk

For #2719 and #2721. Apply the comparison of boundary rows to the
actual scalar generic point and the two `JetOver` readings used in
`DeskList.at_centre`. No model of the entire scalar open over the
Hall's field of constants is needed.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies FlagInterpolation
open AGp Cell Module Matrix MvPolynomial SAV

namespace SectionConjecture.LogBound.AbelianPanel

open PeriodFlags TorusCharts Vertical

variable {k K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {Gav : AbVar k} {n : ℕ} {V : Universal Gav n} (U : ScalarOpen V.family)
    [Field K] [CharZero K] [Algebra k K] [Algebra K ℂ] [Algebra k ℂ] [IsScalarTower k K ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    {H : Hall}
    {G : AGp (Sp H.E)} {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))} {u : Sp k ⟶ Sp H.E}
    {F F₀ : IntermediateField ℚ ℂ}

/-- The exact `row` of `generated_with_coordinates` in the level field.
Only the group with its extension and the section have to descend. -/
theorem Standard.matrix_level
    {a : Basis (Fin (n + (model Gav).dim)) ℚ ((single G.alg).HB (base H) ℚ 1)}
    (std : Standard E Z a L)
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (D : Desk F) (p : Pass D H)
    (cart : Cart u V.E.total E.total)
    (e : u.pt (Sp.pt (algebraMap k ℂ)) = Sp.pt (algebraMap H.E ℂ))
    (hgen : atMark E.total Z (p.lift D.zero) =
      cart.pt e (V.E.total.map (algebraMap K ℂ)
        (by simp [IsScalarTower.algebraMap_eq k K ℂ]) (U.generic K)))
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    {t : FlagData F₀ (n + (model Gav).dim)}
    {T : FlagData F (n + (model Gav).dim)} {σ : F₀ →+* K} {i : F₀ ≤ F}
    (orig : JetOver σ t (U.flagData hh hinj (cart.liftBasis std.b)))
    (level : JetOver (IntermediateField.inclusion i).toRingHom t T)
    (hσ : ∀ w : F₀, algebraMap K ℂ (σ w) = w.val)
    (δ : Derivation ℚ F F) :
    (std.F.P.pull p).matrix D.val δ = boundaryConnection (T.dlog δ) := by
  rw [Panel.pull_matrix std.F.sound]
  have eq : (algebraMap F ℂ).comp (D.val.comp p.ψ) = H.eval (p.lift D.zero) := by
    rw [p.eval_lift, ← D.embed_comp]
    rfl
  have he : (Sp.pt (algebraMap H.E H.A)).map ((algebraMap F ℂ).comp (D.val.comp p.ψ)) =
      base H := eq.symm ▸ map_eval (p.lift D.zero)
  refine std.matrix_cart hL (D.val.comp p.ψ) he cart e (U.generic K) ?_ T
    (U.flagData hh hinj (cart.liftBasis std.b)) ?_ ?_ (fun _ _ => rfl) δ
  · rw [← hgen]
    exact DFunLike.congr_fun (AGp.map_congr (G := E.total) (h := he)
      (h' := map_eval (p.lift D.zero)) eq) Z
  · intro j
    rw [← level.coord, ← orig.coord, hσ]
    rfl
  · intro j l
    rw [← level.log, ← orig.log, hσ]
    rfl

end SectionConjecture.LogBound.AbelianPanel
