import SectionConjecture.LogBound.LegendreBlock.Pure
import SectionConjecture.LogBound.LegendreBlock.Pairing
import SectionConjecture.LogBound.LegendreBlock.Guard
import SectionConjecture.LogBound.LegendreBlock.Rich

/-!
# The identity at the auxiliary section

When the two pullbacks coincide along the marked section, conjugation
fixes the integral identity. It is in Hodge degree zero on that
section. Use its orbit to generate the integral variation on the cage.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients Transport FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix
open scoped Kronecker

/-- Identity in target, source order. -/
def diagonal : Fin 2 × Fin 2 → ℤ := fun p => if p.1 = p.2 then 1 else 0

/-- Conjugation fixes this vector over both coefficient fields. -/
theorem fixes {K : Type} [Field K] (M : GL (Fin 2) K) :
    (glTens (M, glDual M)).val *ᵥ (fun i => (diagonal i : K)) =
      fun i => (diagonal i : K) := by
  funext ⟨i,j⟩
  rw [glTens_val, glDual_val]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    transpose_apply, diagonal, apply_ite Int.cast, Int.cast_one, Int.cast_zero]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (M.val * (M⁻¹).val) i j = _
  rw [Units.mul_inv, one_apply]

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {H S : Hall}
    {L : Coeff (LegendreFamily.line E).H (Fin 2)}
    {f₁ f₂ : Pass S (LegendreFamily.line E).H}

/-- The equality required here includes the lifts of the section.
The same identity works as an arithmetic and a Hodge section. -/
theorem identity_guard (good : L.Good) (j : Pass H S)
    (same : f₁.comp j = f₂.comp j) :
    ((system (hom_good L f₁ f₂ good)).pull j).Guards diagonal where
  invariant x y r := by
    change ((((L.toArithmeticSystem.pull f₂).tensor
      (L.toArithmeticSystem.pull f₁).dual).pull j).tr x y r).val *ᵥ _ = _
    rw [ArithmeticSystem.pull_tensor, ArithmeticSystem.pull_dual,
      ← ArithmeticSystem.pull_comp, ← ArithmeticSystem.pull_comp, same,
      ArithmeticSystem.tensor_tr, ArithmeticSystem.dual_tr]
    exact fixes _
  hodge x := by
    refine ⟨?_, ?_, ?_⟩
    · intro σ _
      funext p
      change σ (diagonal p : ℂ) = _
      exact map_intCast σ _
    · change _ ∈ stepW _ (hom L f₁ f₂).w 0
      rw [hom_weight, stepW, ite_eq_left le_rfl]
      trivial
    · have mark : f₁.lift (j.lift x) = f₂.lift (j.lift x) :=
        congrArg (fun g => (g : Pass H (LegendreFamily.line E).H).lift x) same
      change _ ∈ (hom L f₁ f₂).flag (j.lift x) 0
      refine ⟨fun p => (diagonal p : ℂ), ?_, ?_⟩
      · rintro ⟨i, k⟩ lt
        change L.grade i + -L.grade k < 0 at lt
        have ne : i ≠ k := by rintro rfl; omega
        simp [diagonal, ne]
      · rw [Matrix.mulVecLin_apply]
        rw [hom, Coeff.tensor_P, Coeff.dual_P, Coeff.pull_P, Coeff.pull_P, mark]
        exact fixes _

/-- Lift the common coefficient to the cage before computing the
span. The two arrows need only be independent on the cage. -/
theorem pulled_span {C : Cage H} (cross : HasTransverseShifts L.toArithmeticSystem)
    (u : Pass C.W S) (indep : Independent C.baseHom (f₁.comp u) (f₂.comp u)) :
    FullVerticalSpan C.baseHom ((hom L f₁ f₂).toArithmeticSystem.pull u) := by
  change FullVerticalSpan C.baseHom
    (((L.toArithmeticSystem.pull f₂).tensor (L.toArithmeticSystem.pull f₁).dual).pull u)
  rw [ArithmeticSystem.pull_tensor, ArithmeticSystem.pull_dual,
    ← ArithmeticSystem.pull_comp, ← ArithmeticSystem.pull_comp]
  exact hom_vertical cross indep

/-- The orbit of the guarded identity generates on every fibre.
The construction on the punctured line uses only smooth data. -/
theorem generated {C : Cage H} (good : L.Good) (wt : L.w = 1)
    (cross : HasTransverseShifts L.toArithmeticSystem) (u : Pass C.W S)
    (same : f₁.comp (u.comp C.gate) = f₂.comp (u.comp C.gate))
    (indep : Independent C.baseHom (f₁.comp u) (f₂.comp u)) :
    let W := (system (hom_good L f₁ f₂ good)).pull u
    W.IntegralVariation 0 ∧ (W.pull C.gate).Guards diagonal ∧ C.Generates W := by
  intro W
  have guard : (W.pull C.gate).Guards diagonal := by
    unfold W
    rw [← HodgeSystem.pull_comp]
    exact identity_guard good _ same
  have v := integral (hom_good L f₁ f₂ good) (rational f₁ f₂ good wt)
  rw [hom_weight] at v
  refine ⟨v.pull u, guard, guarded (pulled_span cross u indep) guard ?_⟩
  intro e
  have c := congrFun e (0, 0)
  simp [diagonal] at c

/-- The chart and the cage see the same arithmetic transport and
the same Hodge filtration. The orbit of the guarded identity suffices
to generate on every fibre separately. -/
theorem on_cage {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
    {C : Cage H} {f₁ f₂ : Pass B.U (LegendreFamily.line E).H}
    (good : L.Good) (wt : L.w = 1) (cross : HasTransverseShifts L.toArithmeticSystem)
    (d : Extension (B := B) (hom L f₁ f₂)) (u : Pass C.W B.U)
    (same : f₁.comp (u.comp C.gate) = f₂.comp (u.comp C.gate))
    (indep : Independent C.baseHom (f₁.comp u) (f₂.comp u)) :
    d.variation.Good ∧ d.variation.w = 0 ∧ ∃ W : HodgeSystem 2 C.W (Fin 2 × Fin 2),
      W.toArithmeticSystem = d.variation.toArithmeticSystem.pull u ∧
      (∀ x, (W.fiber x).F = d.variation.F (u.lift x)) ∧
      W.IntegralVariation 0 ∧ (W.pull C.gate).Guards diagonal ∧ C.Generates W := by
  exact ⟨d.good (hom_good L f₁ f₂ good), hom_weight .., (system (hom_good L f₁ f₂ good)).pull u,
    rfl, fun _ => rfl, generated good wt cross u same indep⟩

/-- A shift in the lifted system is already a shift on the original
chart. This direction requires no surjectivity of the chart map. -/
theorem rich_of_pull {n : Type} [Fintype n] [DecidableEq n] (u : Pass H S)
    {V : ArithmeticSystem 2 S n} (h : Rich (V.pull u)) :
    Rich V := by
  unfold Rich at *
  refine top_unique (h.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨x, y, e, rfl⟩
  exact ⟨u.lift x, u.lift y, u.overlaps e, rfl⟩

/-- The same lifting condition as on the cage gives a finite list
of generators on the chart at the specified auxiliary mark. -/
theorem on_chart {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
    {C : Cage H} {f₁ f₂ : Pass B.U (LegendreFamily.line E).H}
    (cross : HasTransverseShifts L.toArithmeticSystem)
    (u : Pass C.W B.U) (indep : Independent C.baseHom (f₁.comp u) (f₂.comp u))
    (x : B.U.Mark) (c : Option ι → E) (atOne : c none = 1)
    (place : B.open.coord (B.U.loc x) = (algebraMap E ℂ) ∘ c) :
    let R := (hom L f₁ f₂).toArithmeticSystem
    Rich R ∧
    ∃ G : VariationBase B, G.cp = x ∧ G.center none = 1 ∧ G.Generates R := by
  have h := rich_of_pull u (rich_of_vertical (pulled_span cross u indep))
  exact ⟨h, generates (B := B) h x c atOne place⟩

end
end SectionConjecture.LogBound.LegendreBlock
