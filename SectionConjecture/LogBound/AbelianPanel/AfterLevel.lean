import SectionConjecture.LogBound.AbelianPanel.RowJets
import SectionConjecture.LogBound.SeedEstimates.LevelJets

/-!
# The abelian boundary row after choosing the common level

For #2719 and #2721. Use the original panel at the common level mark.
The level may change the field and the desk. Its evaluation on the
original Hall must agree, without any equality of choices of lifts.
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

open SeedEstimates.CircleSeed.GeometricTree.Ordinary

local notation "d₀" => n + AGp.dim (model Gav)

/-- Apply to the pass and the desk returned by the joint tests. The
same level flag data give the ordered coordinates, the boundary row
and the second jet comparison for the marking spread. -/
theorem Standard.after_level
    {a : Basis (Fin (n + (model Gav).dim)) ℚ ((single G.alg).HB (base H) ℚ 1)}
    (std : Standard E Z a L)
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (D : Desk F₀) (p : Pass D H) (hp : Function.Surjective p.ψ)
    (frac : letI := D.val.toAlgebra; IsFractionRing D.A F₀)
    (cart : Cart u V.E.total E.total)
    (e : u.pt (Sp.pt (algebraMap k ℂ)) = Sp.pt (algebraMap H.E ℂ))
    (hgen : atMark E.total Z (p.lift D.zero) =
      cart.pt e (V.E.total.map (algebraMap K ℂ)
        (by simp [IsScalarTower.algebraMap_eq k K ℂ]) (U.generic K)))
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    {t : FlagData F₀ (n + (model Gav).dim)}
    {σ : F₀ →+* K}
    (orig : JetOver σ t (U.flagData hh hinj (cart.liftBasis std.b)))
    (hσ : ∀ w : F₀, algebraMap K ℂ (σ w) = w.val)
    {R : Type} [CommRing R] (α : H.A ≃+* R)
    (φ : MvPolynomial (Fin d₀) ℚ →+* R) (hφ : φ.Etale)
    (y : Fin d₀ → H.Aˣ) (hy : ∀ j, α (y j) = φ (X j))
    (ht : ∀ j, t.y j = D.val (p.ψ (y j)))
    (B : Desk F) (q : Pass B H) (hq : q.ψ.Etale)
    (field : letI := B.val.toAlgebra; IsFractionRing B.A F)
    (read : ∀ z, (B.val (q.ψ z)).val = (D.val (p.ψ z)).val) :
    ∃ (i : F₀ ≤ F) (T : FlagData F d₀),
      JetOver (IntermediateField.inclusion i).toRingHom t T ∧
      (∀ j, T.y j = B.val (q.ψ (y j))) ∧
      ∀ δ, (std.F.P.pull q).matrix B.val δ = boundaryConnection (T.dlog δ) := by
  have ind : AlgebraicIndependent ℚ t.y := by
    apply AlgebraicIndependent.of_comp σ.toRatAlgHom
    rw [show σ.toRatAlgHom ∘ t.y = U.coords K from funext orig.coord]
    exact U.coords_independent hh hinj
  obtain ⟨i, T, level, coord⟩ :=
    level_jets p hp frac q hq read field α φ hφ y hy t ht ind
  refine ⟨i, T, level, coord, std.matrix_level U hL B q cart e ?_ hh hinj orig level hσ⟩
  rw [← hgen]
  have eq : H.eval (q.lift B.zero) = H.eval (p.lift D.zero) := by
    rw [q.eval_lift, p.eval_lift, ← B.embed_comp, ← D.embed_comp]
    exact RingHom.ext read
  exact DFunLike.congr_fun (AGp.map_congr (G := E.total) (h := map_eval (q.lift B.zero))
    (h' := map_eval (p.lift D.zero)) eq) Z

/-- Choose a single mark before taking the common test desk above
it. Its projection agrees on the original regular functions. This
fixes the algebraic readings for every later principal restriction
through this mark. It does not prescribe a path to the mark. -/
theorem Standard.at_level_mark
    {a : Basis (Fin (n + (model Gav).dim)) ℚ ((single G.alg).HB (base H) ℚ 1)}
    (std : Standard E Z a L)
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (D : Desk F₀) (p : Pass D H) (hp : Function.Bijective p.ψ)
    (frac : letI := D.val.toAlgebra; IsFractionRing D.A F₀)
    (cart : Cart u V.E.total E.total)
    (e : u.pt (Sp.pt (algebraMap k ℂ)) = Sp.pt (algebraMap H.E ℂ))
    (hgen : atMark E.total Z (p.lift D.zero) =
      cart.pt e (V.E.total.map (algebraMap K ℂ)
        (by simp [IsScalarTower.algebraMap_eq k K ℂ]) (U.generic K)))
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    {t : FlagData F₀ (n + (model Gav).dim)}
    {σ : F₀ →+* K}
    (orig : JetOver σ t (U.flagData hh hinj (cart.liftBasis std.b)))
    (hσ : ∀ w : F₀, algebraMap K ℂ (σ w) = w.val)
    {R : Type} [CommRing R] (α : H.A ≃+* R)
    (φ : MvPolynomial (Fin d₀) ℚ →+* R) (hφ : φ.Etale)
    (y : Fin d₀ → H.Aˣ) (hy : ∀ j, α (y j) = φ (X j))
    (ht : ∀ j, t.y j = D.val (p.ψ (y j)))
    {J : Hall} (f : Pass J H) (hf : f.ψ.Etale) :
    ∃ x : J.Mark, Function.Injective (J.loc x).toRingHom ∧
      (∀ a, J.loc x (f.ψ a) = (D.val (p.ψ a)).val) ∧
      ∀ {M : IntermediateField ℚ ℂ} (B : Desk M)
        (_ : letI := B.val.toAlgebra; IsFractionRing B.A M)
        (g : Pass B J), g.Principal →
        (∀ a, (B.val (g.ψ a)).val = J.loc x a) →
        (∀ w : M, IsAlgebraic K w.val) ∧
        ∃ (i : F₀ ≤ M) (T : FlagData M d₀),
          JetOver (IntermediateField.inclusion i).toRingHom t T ∧
          (∀ j, T.y j = B.val ((f.comp g).ψ (y j))) ∧
          ∀ δ, (std.F.P.pull (f.comp g)).matrix B.val δ = boundaryConnection (T.dlog δ) := by
  let v := σ.comp (D.val.comp p.ψ)
  obtain ⟨x, hx, eval⟩ := level_above f hf p v σ (fun _ => rfl) hσ hp.1
  have same (a) : J.loc x (f.ψ a) = (D.val (p.ψ a)).val := (eval a).trans (hσ _)
  refine ⟨x, hx, same, ?_⟩
  intro M B field g hg read
  exact ⟨level_after f hf v x eval field g hg read,
    std.after_level U hL D p hp.2 frac cart e hgen hh hinj orig hσ α φ hφ y hy ht B
      (f.comp g) (RingHom.Etale.stableUnderComposition _ _ hf hg.etale)
      field (fun a => (read (f.ψ a)).trans (same a))⟩

end SectionConjecture.LogBound.AbelianPanel
