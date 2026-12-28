import SectionConjecture.LogBound.SeedEstimates.ArcLevelData

/-!
# Reading the panel row on the final tape desk

Take the connection row at the generic mark of the unshifted panel.
The translation of the logarithm has identity de Rham matrix, so the
same row gives the shifted panel on every subsequent desk. The pass to
the original Hall need only induce the same generic evaluation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open SAV AV Vertical TorusCharts PeriodFlags

variable {F₀ F : IntermediateField ℚ ℂ} {H J : Hall} {h r : ℕ}
    {D : Desk F} {D' : Desk F}

set_option maxHeartbeats 400000 in
/-- Apply to the map from the shifted to the unshifted standard panel.
For a pointed refinement take `r' := r.comp (Desk.arrow hD)` and
`read := fun a => Desk.arrow_val hD (r.ψ a)`. -/
theorem PeriodFlags.FlagData.tape_desk_row
    {X Y : Panel 2 H (Unit ⊕ Fin h)} (hX : X.Sound) (hY : Y.Sound)
    (u : X.Map Y) (hd : u.dR = 1) (r : Pass D H) (r' : Pass D' H)
    (read : ∀ a, D'.val (r'.ψ a) = D.val (r.ψ a)) (S : FlagData F h)
    (row : ∀ δ, (Y.pull r).matrix D.val δ = boundaryConnection (S.dlog δ)) :
    (∀ δ, (Y.pull r').matrix D'.val δ = boundaryConnection (S.dlog δ)) ∧
    (∀ δ, (X.pull r').matrix D'.val δ = boundaryConnection (S.dlog δ)) := by
  have same : D'.val.comp r'.ψ = D.val.comp r.ψ := RingHom.ext read
  have unshifted (δ : Derivation ℚ F F) :
      Y.matrix (D'.val.comp r'.ψ) δ = boundaryConnection (S.dlog δ) := by
    rw [same, ← Panel.pull_matrix hY r D.val δ]
    exact row δ
  constructor
  · intro δ
    rw [Panel.pull_matrix hY, unshifted]
  · intro δ
    have zero : (1 : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) F).map δ = 0 := by
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply, e]
    have eq := u.commutes hX hY (D'.val.comp r'.ψ) δ
    rw [hd, Matrix.map_one _ (map_zero _) (map_one _), zero, Matrix.mul_one,
      add_zero, Matrix.one_mul] at eq
    rw [Panel.pull_matrix hX, ← eq, unshifted]

namespace TorusCharts.ScalarOpen

variable {k K : Type} [Field k] [Field K] [Algebra K ℂ]
    {G : AbVar k} {n : ℕ} {V : Vertical.Universal G n} (U : ScalarOpen V.family)
    [Algebra (MvPolynomial (Fin n) U.C.R) K] (b : MvPolynomial (Fin n) U.C.R)
    (hh : U.h ≠ 0) (hh' : (U.restrict b).h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))

set_option maxHeartbeats 400000 in
/-- The chart comparison needed at the lifted origin. The hypotheses
`val` and `agree` are the two scalar-desk equations. Use the mark and
the reading returned by the level construction for `same` and `read`. -/
theorem tape_chart (D₀ : Desk F₀) (p₀ : Pass D₀ H)
    (f : H.A →+* Localization.Away U.h) (τ : F₀ →+* K)
    (val : ∀ a, τ (D₀.val (p₀.ψ a)) = U.toField hh hinj (f a))
    (agree : ∀ t, algebraMap K ℂ (τ t) = t.val)
    (p : Pass J H) (x : J.Mark)
    (same : ∀ a, J.loc x (p.ψ a) = (D₀.val (p₀.ψ a)).val)
    (g : Pass D J) (read : ∀ a, (D.val (g.ψ a)).val = J.loc x a)
    (e : D ≤ D') :
    letI : Algebra (MvPolynomial (Fin n) (U.restrict b).C.R) K :=
      inferInstanceAs (Algebra (MvPolynomial (Fin n) U.C.R) K)
    ∀ a, algebraMap K ℂ ((U.restrict b).toField hh' hinj
        (IsLocalization.Away.awayToAwayRight (P := Localization.Away (U.h * b)) U.h b (f a))) =
      (D'.val (((p.comp g).comp (Desk.arrow e)).ψ a)).val := by
  letI : Algebra (MvPolynomial (Fin n) (U.restrict b).C.R) K :=
    inferInstanceAs (Algebra (MvPolynomial (Fin n) U.C.R) K)
  have eq : ((U.restrict b).toField hh' hinj).comp
      (IsLocalization.Away.awayToAwayRight (P := Localization.Away (U.h * b)) U.h b) = U.toField hh hinj := by
    apply IsLocalization.ringHom_ext (Submonoid.powers U.h)
    apply RingHom.ext
    intro t
    simp only [RingHom.comp_apply]
    rw [IsLocalization.Away.awayToAwayRight_eq, ScalarOpen.toField_algebraMap,
      ScalarOpen.toField_algebraMap]
  intro a
  change algebraMap K ℂ ((((U.restrict b).toField hh' hinj).comp
    (IsLocalization.Away.awayToAwayRight (P := Localization.Away (U.h * b)) U.h b)) (f a)) =
    (D'.val ((Desk.arrow e).ψ (g.ψ (p.ψ a)))).val
  rw [eq, ← val, agree, Desk.arrow_val, read, same]

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] [CharZero K] [Algebra k K]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]

set_option maxHeartbeats 400000 in
/-- Both tape identities on the smaller open, in the actual ordering
of the variables. The four jet equations are the coord and log fields
of the initial and level JetOver witnesses. -/
theorem tape_level (dim : h = n + (Vertical.model G).dim) (E : Fin r ≃ Fin h)
    (D₀ : Module.Basis (Fin r) k V.E.total.ratLie)
    (B : Module.Basis (Fin (n + (Vertical.model G).dim)) k V.E.total.ratLie)
    (basis : B = D₀.reindex (E.trans (finCongr dim)))
    {t : FlagData F₀ (n + (Vertical.model G).dim)} {S : FlagData F (n + (Vertical.model G).dim)}
    {σ : F₀ →+* K} {i : F₀ ≤ F}
    (orig_y : ∀ j, σ (t.y j) = (U.flagData hh hinj B).y j)
    (orig_log : ∀ j l, σ (t.dlog (t.δ j) l) =
      (U.flagData hh hinj B).dlog ((U.flagData hh hinj B).δ j) l)
    (lev_y : ∀ j, (IntermediateField.inclusion i).toRingHom (t.y j) = S.y j)
    (lev_log : ∀ j l, (IntermediateField.inclusion i).toRingHom (t.dlog (t.δ j) l) =
      S.dlog (S.δ j) l)
    (hσ : ∀ x, algebraMap K ℂ (σ x) = x.val) :
    letI : Algebra (MvPolynomial (Fin n) (U.restrict b).C.R) K :=
      inferInstanceAs (Algebra (MvPolynomial (Fin n) U.C.R) K)
    letI : IsScalarTower k (MvPolynomial (Fin n) (U.restrict b).C.R) K :=
      inferInstanceAs (IsScalarTower k (MvPolynomial (Fin n) U.C.R) K)
    letI : Algebra.IsAlgebraic (MvPolynomial (Fin n) (U.restrict b).C.R) K :=
      inferInstanceAs (Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K)
    let T := ((U.restrict b).flagData hh' hinj
      (D₀.reindex (E.trans (finCongr dim)))).inArity dim
    (∀ j, ((S.inArity dim).y j).val = algebraMap K ℂ (T.y j)) ∧
    (∀ j l, ((S.inArity dim).dlog ((S.inArity dim).δ j) l).val =
      algebraMap K ℂ (T.dlog (T.δ j) l)) := by
  subst B
  exact FlagData.level_agreement (U := U.flagData hh hinj
    (D₀.reindex (E.trans (finCongr dim)))) (t := t) (S := S) (i := i)
    dim orig_y orig_log lev_y lev_log hσ

end TorusCharts.ScalarOpen
end SectionConjecture.LogBound
