import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import SectionConjecture.LogBound.SeedEstimates.ReturnedArity
import SectionConjecture.LogBound.TorusExpansion.SpreadAgreement
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative

/-!
# Reading the scalar and level charts in the same complex field

The two pairs of identities are exactly the coord and log projections
of the two JetOver witnesses. The level field need not contain the
ground field of the original abelian variety.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open SAV AV Vertical PeriodFlags TorusCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {F₀ F : IntermediateField ℚ ℂ} {h m : ℕ}

theorem PeriodFlags.FlagData.level_agreement {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
    {t : FlagData F₀ m} {S : FlagData F m} {U : FlagData K m} {σ : F₀ →+* K} {i : F₀ ≤ F}
    (dim : h = m)
    (orig_y : ∀ j, σ (t.y j) = U.y j)
    (orig_log : ∀ j l, σ (t.dlog (t.δ j) l) = U.dlog (U.δ j) l)
    (lev_y : ∀ j, (IntermediateField.inclusion i).toRingHom (t.y j) = S.y j)
    (lev_log : ∀ j l, (IntermediateField.inclusion i).toRingHom (t.dlog (t.δ j) l) =
      S.dlog (S.δ j) l)
    (hσ : ∀ x, algebraMap K ℂ (σ x) = x.val) :
    (∀ j, ((S.inArity dim).y j).val = algebraMap K ℂ ((U.inArity dim).y j)) ∧
    (∀ j l, ((S.inArity dim).dlog ((S.inArity dim).δ j) l).val =
      algebraMap K ℂ ((U.inArity dim).dlog ((U.inArity dim).δ j) l)) := by
  subst h
  change (∀ j, (S.y j).val = algebraMap K ℂ (U.y j)) ∧
    (∀ j l, (S.dlog (S.δ j) l).val = algebraMap K ℂ (U.dlog (U.δ j) l))
  constructor
  · intro j
    rw [← lev_y, ← orig_y, hσ] <;> rfl
  · intro j l
    rw [← lev_log, ← orig_log, hσ] <;> rfl

/-- Use the composition of the three passes in the sector tests. -/
theorem PeriodFlags.FlagData.composite_row {H J S : Hall} {D : Desk F}
    (p : Pass S H) (f : Pass J S) (g : Pass D J)
    (X : Panel 2 H (Unit ⊕ Fin h)) (T : FlagData F h)
    (row : ∀ δ, ((X.pull p).pull (f.comp g)).matrix D.val δ = boundaryConnection (T.dlog δ)) :
    ∀ δ, (X.pull (p.comp (f.comp g))).matrix D.val δ = boundaryConnection (T.dlog δ) := by
  intro δ
  rw [Panel.pull_comp]
  exact row δ

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {W : Vertical.Universal G n}
    {U : ScalarOpen W.family} {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L] [Algebra K ℂ]

set_option maxHeartbeats 400000 in
/-- Apply to the first equality of DeskList.on_spread, with the
marking field embedded in ℂ using the chosen generic values. -/
theorem TorusCharts.Centre.level_overlap (B : Centre U N K L)
    (hh : (U.restrict B.M.b).h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    (j : L →+* ℂ)
    (base : ∀ a : MvPolynomial (Fin n) U.C.R,
      j (algebraMap K L (algebraMap (MvPolynomial (Fin n) U.C.R) K a)) =
        algebraMap K ℂ (algebraMap (MvPolynomial (Fin n) U.C.R) K a))
    (D : Desk F) (ι : D.A →+* B.ring)
    (desk : ∀ y, j (B.M.e (ι y)) = (D.val y).val) :
    letI : Algebra (MvPolynomial (Fin n) (U.restrict B.M.b).C.R) K :=
      inferInstanceAs (Algebra (MvPolynomial (Fin n) U.C.R) K)
    ∀ x y, algebraMap K ℂ ((U.restrict B.M.b).toField hh hinj x) = (D.val y).val →
      algebraMap (Localization.Away B.chart.h) B.ring x = ι y := by
  letI : Algebra (MvPolynomial (Fin n) (U.restrict B.M.b).C.R) K :=
    inferInstanceAs (Algebra (MvPolynomial (Fin n) U.C.R) K)
  let ρ := (algebraMap K ℂ).comp (algebraMap (MvPolynomial (Fin n) U.C.R) K)
  letI := ρ.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) (U.restrict B.M.b).C.R) ℂ :=
    inferInstanceAs (Algebra (MvPolynomial (Fin n) U.C.R) ℂ)
  have hi : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) ℂ) :=
    (algebraMap K ℂ).injective.comp hinj
  have eq : (U.restrict B.M.b).toField hh hi =
      (algebraMap K ℂ).comp ((U.restrict B.M.b).toField hh hinj) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (U.restrict B.M.b).h)
    apply RingHom.ext
    intro x
    exact ((U.restrict B.M.b).toField_algebraMap hh hi x).trans
      (congrArg (algebraMap K ℂ) ((U.restrict B.M.b).toField_algebraMap hh hinj x)).symm
  intro x y he
  exact B.generic_overlap hh hi j (RingHom.id ℂ) base ((algebraMap F ℂ).comp D.val) ι
    desk x y ((RingHom.congr_fun eq x).trans he)

/-- With the tape frame itself, the transformed endpoint reduces to
the recorded coordinates. -/
theorem TorusExpansion.same_panel_slots {r : ℕ} {M : Type} [AddCommGroup M] [Module k M]
    (D : Module.Basis (Fin r) k M) (E : Fin r ≃ Fin h) (dim : h = m)
    (ψ : k →+* ℂ) (x : Fin h → ℂ) (j : Fin h) :
    ∑ l, ψ ((D.reindex (E.trans (finCongr dim))).coord (finCongr dim j) (D (E.symm l))) *
      x l = x j := by
  subst h
  simp [Module.Basis.coord_apply, Module.Basis.repr_reindex_apply, Module.Basis.repr_self,
    Finsupp.single_apply, apply_ite, ite_mul]

end SectionConjecture.LogBound
