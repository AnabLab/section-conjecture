import SectionConjecture.Standard.Masser
import SectionConjecture.Standard.NeronTateLimit
import SectionConjecture.Standard.Projective
import SectionConjecture.Standard.WeilHeight
import OAI.NumberTheory.Transcendence.Geo.Proj.Ample

/-!
# Néron–Tate heights and Masser's lower bound

Let `F ⊆ ℂ_[p]` be a number field and `A` an abelian variety over `F`. Embed `A` in
projective space (`Standard.AbVar.isProjective`) and let `q` be the quadratic part of the
Néron–Tate height for this embedding (`AV.neronTate`). On algebraic points `q` is a
nonnegative function satisfying the parallelogram law, it is bounded above by a linear
function of the Weil height of the coordinates in every affine chart, and by Masser it is
bounded below on nontorsion points by a negative power of the degree of a field of
definition.

Only algebraic points matter: the values of the height elsewhere are arbitrary.
The Weil height is openai/math's `Arith.affineHeight`, the absolute logarithmic
height of the tuple `(1 : x₁ : … : xₙ)`.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.Standard

noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]}

/-- Points of `A` defined over the algebraic closure of `F` in `ℂ_[p]`. -/
def AlgebraicPoint (A : AbVar F) (x : A.Point ℂ_[p]) : Prop :=
  ∃ y : A.Point (algebraicClosure F ℂ_[p]), A.map (algebraicClosure F ℂ_[p]).val y = x

/-- The properties of a Néron–Tate height used in Proposition 11.1: on algebraic
points it is a nonnegative function satisfying the parallelogram law, and in each
affine chart it is at most linear in the Weil height of the coordinates. -/
structure IsHeight (A : AbVar F) (h : A.Point ℂ_[p] → ℝ) : Prop where
  nonneg : ∀ x, AlgebraicPoint A x → 0 ≤ h x
  parallelogram : ∀ x y, AlgebraicPoint A x → AlgebraicPoint A y →
    h (x + y) + h (x - y) = 2 * h x + 2 * h y
  le_weil : ∀ (C : AV.Chart A) (s : Finset C.R), Algebra.adjoin F (s : Set C.R) = ⊤ →
    ∃ B : ℝ, ∀ g : C.R →ₐ[F] ℂ_[p], (∀ r, IsAlgebraic ℚ (g r)) →
      h (C.point g) ≤ B * (1 + OAI.NumberTheory.Transcendence.Arith.affineHeight
        fun r : s => g r)

/-- A point of a chart with algebraic coordinates is algebraic. -/
theorem algebraicPoint_chart_point {A : AbVar F} (C : AV.Chart A) (g : C.R →ₐ[F] ℂ_[p])
    (hg : ∀ r, IsAlgebraic ℚ (g r)) : AlgebraicPoint A (C.point g) := by
  have hg' : ∀ r, g r ∈ (algebraicClosure F ℂ_[p]).toSubalgebra := fun r =>
    mem_algebraicClosure_iff.mpr ((hg r).tower_top F)
  refine ⟨C.point (g.codRestrict _ hg'), ?_⟩
  rw [AV.Chart.map_point]
  rfl

/-- In an affine chart, the Weil height of the image under a morphism `m : A → A`
(the identity or `[-1]`) is at most linear in the height of the coordinates. -/
theorem exists_weilHeight_comp_le [FiniteDimensional ℚ F] {A : AbVar F} {σ : Type} [Finite σ]
    {L : A.sch.left.Line} {s : σ → A.sch.left.Raw} (hs : L.Generates s) (C : AV.Chart A)
    (m : A.sch ⟶ A.sch) (r : Finset C.R) (hr : Algebra.adjoin F (r : Set C.R) = ⊤) :
    ∃ B : ℝ, ∀ g : C.R →ₐ[F] ℂ_[p], (∀ x, IsAlgebraic ℚ (g x)) →
      AV.weilHeight s (Additive.ofMul (specMap g ≫ C.inclusion ≫ m) : A.Point ℂ_[p]) ≤
        B * (1 + Arith.affineHeight fun x : r => g x) := by
  obtain ⟨B, hB⟩ := exists_projectiveHeight_le (hs.pull (C.inclusion ≫ m).left) r hr
  refine ⟨B, fun g hg => ?_⟩
  have e : AV.schemePt (Additive.ofMul (specMap g ≫ C.inclusion ≫ m) : A.Point ℂ_[p]) =
      (C.inclusion ≫ m).left.pt ⟨(specMap g).left⟩ := by
    rfl
  simp only [AV.weilHeight, e, Scheme.pt.eval_pt]
  exact hB g hg

/-- A Néron–Tate height with Masser's lower bound: the quadratic part of the Néron–Tate
height for a projective embedding of `A`. -/
theorem exists_isHeight_masser [FiniteDimensional ℚ F] (A : AbVar F) :
    ∃ h : A.Point ℂ_[p] → ℝ, IsHeight A h ∧ ∃ c : ℝ, 0 < c ∧ ∃ κ : ℕ,
      ∀ (K : IntermediateField F ℂ_[p]) [FiniteDimensional F K] (y : A.Point K),
        ¬IsOfFinAddOrder (A.map K.val y) →
          c ≤ (Module.finrank F K : ℝ) ^ κ * h (A.map K.val y) := by
  have := AbVar.isProjective A
  obtain ⟨L, hL⟩ := IsProjective.exists_isVeryAmple A.sch.hom
  obtain ⟨σ, hσ, s, hs, hi⟩ := LineBundle.isVeryAmple_iff.mp hL
  have : IsProper (prod.lift A.sch.hom hs.hom) :=
    (IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance)
  have hcl : IsClosedImmersion (prod.lift A.sch.hom hs.hom) :=
    ⟨⟨(prod.lift A.sch.hom hs.hom).isEmbedding,
      (prod.lift A.sch.hom hs.hom).isClosedMap.isClosed_range⟩⟩
  refine ⟨AV.neronTate s, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact AV.neronTate_nonneg (tendsto_neronTate A hs y)
  · rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
    exact neronTate_parallelogram A hs y z
  · intro C r hr
    obtain ⟨C₀, hC₀⟩ := exists_abs_two_mul_neronTate_sub_le A hs
    obtain ⟨B₁, hB₁⟩ := exists_weilHeight_comp_le hs C (𝟙 _) r hr
    obtain ⟨B₂, hB₂⟩ := exists_weilHeight_comp_le hs C GrpObj.inv r hr
    refine ⟨(B₁ + B₂ + |C₀|) / 2, fun g hg => ?_⟩
    obtain ⟨y, hy⟩ := algebraicPoint_chart_point C g hg
    have h₀ := (abs_le.mp (hC₀ y)).2
    rw [hy] at h₀
    have h₁ := hB₁ g hg
    have h₂ := hB₂ g hg
    rw [Category.comp_id] at h₁
    change AV.weilHeight s (-C.point g) ≤ _ at h₂
    change AV.weilHeight s (C.point g) ≤ _ at h₁
    have ha := Arith.affineHeight_nonneg fun x : r => g x
    have hc := le_abs_self C₀
    have hc' := abs_nonneg C₀
    nlinarith
  · obtain ⟨c, hc, κ, hm⟩ := masser A hs hcl
    refine ⟨c, hc, κ, fun K _ y hy => ?_⟩
    have h := hm K y fun h => hy ((A.map K.val).isOfFinAddOrder h)
    have hD : (0 : ℝ) < (Module.finrank F K : ℝ) ^ κ :=
      pow_pos (Nat.cast_pos.mpr Module.finrank_pos) κ
    rwa [div_le_iff₀' hD] at h

end

end SectionConjecture.Standard
