import SectionConjecture.LogBound.AbelianPanel.PanelJets
import SectionConjecture.LogBound.AbelianPanel.ChartField
import SectionConjecture.LogBound.AbelianPanel.RowJets

/-!
# A Betti basis and logarithm for the descended abelian section

For #2719 and #2721. Keep the ranks of the original Lie algebra and
the new Betti frame in the same coordinate set. Allow any prescribed
initial lift of the section under the exponential.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies FlagInterpolation
open AGp Cell Module Matrix MvPolynomial SAV

namespace SectionConjecture.LogBound.AbelianPanel

open TorusCharts Vertical PeriodFlags

variable {H : Hall} {Y : AGp (Sp H.E)} {B : Y.VecExt}
    {k : Type} [Field k] {J : AGp (Sp k)} {u : Sp k ⟶ Sp H.E} {h : ℕ}

/-- Interpret the Betti frame in the original index set. -/
theorem betti_of_cart (hY : Y.AbVar) (hB : B.Universal)
    (b : Cart u J B.total) (a : Basis (Fin h) k J.ratLie) :
    Nonempty (Basis (Fin h) ℚ ((single Y.alg).HB (base H) ℚ 1)) := by
  have := ExpTheory.assembled
  have := hY.toGood.connected (base H)
  obtain ⟨m, -⟩ := hY.exists_mark_dim (base H)
  let t := Module.finBasisOfFinrankEq H.E B.total.ratLie
    ((matching_rank B hY hB m.betti).trans (Fintype.card_fin _))
  let p := b.liftBasis t
  have eq := (finrank_eq_card_basis p).symm.trans (finrank_eq_card_basis a)
  exact ⟨m.betti.reindex (Fintype.equivOfCardEq eq)⟩

/-- Keep the given initial logarithm when constructing the panel. -/
theorem marked_standard (hY : Y.AbVar) (hB : B.Universal)
    (Z : B.total.pt (Sp.pt (algebraMap H.E H.A)))
    (a : Basis (Fin h) ℚ ((single Y.alg).HB (base H) ℚ 1)) :
    (∃ c, B.total.exp (base H) c = atMark B.total Z H.zero) ∧
    ∀ c, B.total.exp (base H) c = atMark B.total Z H.zero →
      ∃ L : C(H.Mark, B.total.Lie (base H)),
        L H.zero = c ∧ (∀ v, B.total.exp (base H) (L v) = atMark B.total Z v) ∧
        Nonempty (Standard B Z a L) := by
  have := ExpTheory.assembled
  have := AGp.GeometryTheory.assembled
  have g := B.good hY.toGood
  have := g.connected (base H)
  refine ⟨g.exp_surjective (base H) _, ?_⟩
  intro c hc
  obtain ⟨L, zero, log⟩ := exists_log B.total Z c hc
  exact ⟨L, zero, log, standard B Z hY hB a L log⟩

section

variable {k K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {Gav : AbVar k} {n : ℕ} {V : Universal Gav n} (U : ScalarOpen V.family)
    [Field K] [CharZero K] [Algebra k K] [Algebra K ℂ] [Algebra k ℂ] [IsScalarTower k K ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    {H : Hall}
    {G : AGp (Sp H.E)} {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))} {u : Sp k ⟶ Sp H.E}
    {F F₀ : IntermediateField ℚ ℂ}

/-- On the chosen generic desk use only the coordinates of the preliminary
torus data. The resulting logarithmic jets now refer to the adapted basis. -/
theorem Standard.scalar_jets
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
    (T : FlagData F (n + (model Gav).dim))
    (σ : F →+* K) (coord : ∀ i, σ (T.y i) = U.coords K i)
    (hσ : ∀ w : F, algebraMap K ℂ (σ w) = w.val) :
    ∃ t : FlagData F (n + (model Gav).dim),
      t.y = T.y ∧ JetOver σ t (U.flagData hh hinj (cart.liftBasis std.b)) := by
  have eq : (algebraMap F ℂ).comp (D.val.comp p.ψ) = H.eval (p.lift D.zero) := by
    rw [p.eval_lift, ← D.embed_comp]
    rfl
  have he : (Sp.pt (algebraMap H.E H.A)).map ((algebraMap F ℂ).comp (D.val.comp p.ψ)) =
      base H := eq.symm ▸ map_eval (p.lift D.zero)
  refine std.jet_desk hL _ he cart e (U.generic K) ?_ T
    (U.flagData hh hinj (cart.liftBasis std.b)) ?_ (fun _ _ => rfl) σ hσ
    (U.coords_independent hh hinj)
  · rw [← hgen]
    exact DFunLike.congr_fun (AGp.map_congr (G := E.total) (h := he)
      (h' := map_eval (p.lift D.zero)) eq) Z
  · intro j
    exact ((hσ _).symm.trans (congrArg (algebraMap K ℂ) (coord j)))

end

end SectionConjecture.LogBound.AbelianPanel
