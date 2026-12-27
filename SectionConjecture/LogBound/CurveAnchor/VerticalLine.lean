import OAI.AlgebraicGeometry.ZilberPink.Jacobi.InductionCriterion
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine.Analytic
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The vertical line for curve induction

Take the product with a parameter and shrink by any function which is
a unit at zero. The entire zero section survives, and continuous families
of points avoiding both the cut and zero lift to the punctured chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LegendreTest

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport

variable {S : Hall}

/-- The full parameter line, with its zero section. -/
def axis (S : Hall) : Cage S where
  holes := ∅
  aux := 0
  sep := by simp
  clear := by simp

/-- The total space viewed as a smooth affine chart over the ground field. -/
abbrev plane (S : Hall) : AffineChart S.E where
  A := (axis S).B
  smooth := .comp S.E S.A (axis S).B
  geometric := (axis S).W.geometric
  a := (axis S).W.a

private theorem poly_etale {R T : Type} [CommRing R] [CommRing T]
    (j : R →+* T) (hj : j.Etale) : (Polynomial.mapRingHom j).Etale := by
  let := j.toAlgebra
  let := Polynomial.algebra R T
  exact RingHom.Etale.isStableUnderBaseChange R T (Polynomial R) (Polynomial T) hj

open MvPolynomial

/-- Adding the parameter to the base coordinates gives an étale chart. -/
theorem chart_axis {ι : Type} {θ : ι → S.A} (ht : Charted S.E θ) :
    Charted S.E (splice (algebraMap S.A (axis S).B ∘ θ) (axis S).w) := by
  let f := (aeval (R := S.E) θ).toRingHom
  let g := algebraMap (Polynomial S.A) (axis S).B
  let j := g.comp ((Polynomial.mapRingHom f).comp
    (optionEquivLeft S.E ι).toAlgHom.toRingHom)
  have h : (aeval (R := S.E) (splice (algebraMap S.A (axis S).B ∘ θ) (axis S).w)).toRingHom =
      j := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [j, f, g, optionEquivLeft_C]
      exact IsScalarTower.algebraMap_apply S.E (Polynomial S.A) (axis S).B r
    · cases i <;> simp [j, f, g, splice, optionEquivLeft_X_none, optionEquivLeft_X_some]
      all_goals rfl
  rw [Charted,h]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective (optionEquivLeft S.E ι).bijective)
      (poly_etale f ht))
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (axis S).divisor))

private theorem et_inj {R T : Type} [CommRing R] [IsDomain R] [CommRing T] [Nontrivial T]
    {f : R →+* T} (h : f.Etale) : Function.Injective f := by
  let := f.toAlgebra
  have : Algebra.Etale R T := h
  exact FaithfulSMul.algebraMap_injective R T

private theorem reach {ι : Type} {θ : ι → S.A} (ht : Charted S.E θ)
    (Y : AffineChart S.E) (x : Hom Y.H S) (j : Hom S Y.H)
    (hj : x.comp j = Hom.id S) (t : Y.A) (h0 : j.ψ t = 0)
    (f : MvPolynomial ι S.E) (hf : f ≠ 0) :
    ∃ k : Hom S Y.H, x.comp k = Hom.id S ∧ k.ψ t = 0 ∧
      k.ψ (aeval (x.ψ ∘ θ) f) ≠ 0 := by
  refine ⟨j, hj, h0, ?_⟩
  let g : Y.A →ₐ[S.E] S.A := { j.ψ with commutes' := fun a => j.comm a }
  have e : (fun i => g ((x.ψ ∘ θ) i)) = θ := by
    funext i
    exact RingHom.congr_fun (congrArg Hom.ψ hj) (θ i)
  change g (aeval _ f) ≠ 0
  rw [comp_aeval_apply, e]
  have hinj : Function.Injective (aeval (R := S.E) θ) := et_inj ht
  exact fun h => hf (hinj (h.trans (map_zero _).symm))

private theorem lift_continuous {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {Y : AffineChart E} {t : Y.A} (a : Y.Away t)
    {T : Type} [TopologicalSpace T] (g : C(T,Y.Pt)) (h : ∀ x, g x t ≠ 0) :
    ∃ j : C(T,a.U.Pt), ∀ x, a.loc.pt (j x) = g x := by
  have ex (x) : ∃ y, a.loc.pt y = g x := by
    change g x ∈ Set.range a.loc.pt
    rw [a.range_pt]
    exact h x
  choose f hf using ex
  have cf : Continuous f := a.openImm.isOpenEmbedding.isEmbedding.continuous_iff.mpr
    ((show a.loc.pt ∘ f = g from funext hf).symm ▸ g.continuous)
  exact ⟨⟨f,cf⟩,hf⟩

/-- Take a principal open in the parameter line containing the full
zero section. The punctured open retains every continuous family on
which both the parameter and the defining function are nonzero. -/
theorem vertical {ι : Type} [Finite ι] {θ : ι → S.A} (ht : Charted S.E θ)
    (d : (plane S).A) (hd : IsUnit ((axis S).originHom.ψ d)) :
    ∃ (b : CurveInduction S) (j : Hom b.Y.H (plane S).H),
      b.x = (axis S).baseHom.comp j ∧ b.t = j.ψ (axis S).w ∧ IsUnit (j.ψ d) ∧
      ∀ (T : Type) [TopologicalSpace T] (g : C(T,(plane S).Pt)),
        (∀ r, g r d ≠ 0) → (∀ r, g r (axis S).w ≠ 0) →
        ∃ l : C(T,b.star.U.Pt), ∀ r, j.pt (b.star.loc.pt (l r)) = g r := by
  have ne : d ≠ 0 := fun h => hd.ne_zero (by rw [h,map_zero])
  obtain ⟨a⟩ := AffineChart.away (X := plane S) ne
  have hw : (axis S).w ≠ 0 := by
    intro h
    have h1 := (axis S).ptW S.a 1 (by simp [axis])
    rw [h] at h1
    exact zero_ne_one ((map_zero _).symm.trans h1)
  have hn : a.loc.ψ (axis S).w ≠ 0 := (map_ne_zero_iff _ (et_inj a.etale)).mpr hw
  obtain ⟨star⟩ := AffineChart.away (X := a.U) hn
  obtain ⟨s,hs⟩ := a.factor (axis S).originHom hd
  let x := (axis S).baseHom.comp a.loc
  have hx : x.comp s = Hom.id S := by
    unfold x
    rw [Hom.comp_assoc, hs]
    exact (axis S).retract
  have h0 : s.ψ (a.loc.ψ (axis S).w) = 0 :=
    (RingHom.congr_fun (congrArg Hom.ψ hs) _).trans ((axis S).originHom_w)
  have hc : Charted S.E (splice (x.ψ ∘ θ) (a.loc.ψ (axis S).w)) := by
    have h := (chart_axis ht).map (AffineChart.algHom a.loc) a.etale
    convert h using 1
    funext i
    cases i <;> rfl
  refine ⟨⟨a.U,x,ι,x.ψ ∘ θ,_,hc,reach ht a.U x s hx _ h0,star⟩, a.loc,
    rfl, rfl, a.inlet.unit, ?_⟩
  intro T _ g hg hw
  obtain ⟨f,hf⟩ := lift_continuous a g hg
  obtain ⟨l,hl⟩ := lift_continuous star f fun r => by
    change a.loc.pt (f r) (axis S).w ≠ 0
    rw [hf]
    exact hw r
  exact ⟨l, fun r => (congrArg a.loc.pt (hl r)).trans (hf r)⟩

end SectionConjecture.LogBound.LegendreTest
