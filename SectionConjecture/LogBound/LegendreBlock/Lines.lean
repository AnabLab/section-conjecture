import SectionConjecture.LogBound.LegendreBlock.Orbit
import SectionConjecture.LogBound.LegendreBlock.Inversion
import SectionConjecture.LogBound.LegendreBlock.Shear
import SectionConjecture.LogBound.LegendreBlock.Block

/-!
# Loops on the marked lines of a paired Legendre variation

Only the finite punctures of the two maps need to be disjoint.
Additional punctures of other maps in the display are allowed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}

/-- The chart of a single block on the chosen common marked lines. -/
structure Lines (P : MarkedLines T) (a : Pair c) extends Marking P (chart c).U where
  y : T → ℂ
  place (z : ↥P.dom) : (chart c).open.coord (base z) = splice (fun _ => y z.val.1) z.val.2
  finite (t) : (↑(P.U t) : Set ℂ)ᶜ.Finite
  apart (t) : Disjoint (punctures (c : ℂ)⁻¹ (y t)) (punctures (c : ℂ)⁻¹ 1)

namespace Lines

variable {a : Pair c} (l : Lines P a)

theorem away (z : ↥P.dom) : z.val.2 ≠ 0 ∧ l.y z.val.1 ≠ 0 := by
  have h := ((chart c).good_open _).mp ((chart c).open.good_coord (l.base z))
  rw [l.place, good_chart] at h
  exact ⟨h.2, h.1.1⟩

theorem ynz (t : T) : l.y t ≠ 0 := (l.away ⟨(t,P.aux t), P.aux_mem t⟩).2

/-- Both projections expressed in the reciprocal coordinate. -/
theorem coords (z : ↥P.dom) :
    let r := (c : ℂ)⁻¹ / z.val.2
    (line E).coord (a.x₂.pt (l.base z)) () = (inverseCoord (c : ℂ)⁻¹ (l.y z.val.1) r)⁻¹ ∧
      (line E).coord (a.x₁.pt (l.base z)) () = (inverseCoord (c : ℂ)⁻¹ 1 r)⁻¹ := by
  intro r
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast a.nz
  obtain ⟨hw, hy⟩ := l.away z
  obtain ⟨x, hx⟩ := (chart c).U.surjective (l.base z)
  have W : (chart c).U.eval x ((chart c).open.X none) = z.val.2 := by
    change (chart c).open.coord ((chart c).U.loc x) none = _
    rw [hx, l.place]; rfl
  have Y : (chart c).U.eval x ((chart c).open.X (some ())) = l.y z.val.1 := by
    change (chart c).open.coord ((chart c).U.loc x) (some ()) = _
    rw [hx, l.place]; rfl
  rw [← hx, ← a.x₁.loc_lift, ← a.x₂.loc_lift]
  change coord (a.x₂.lift x) = _ ∧ coord (a.x₁.lift x) = _
  rw [a.coord₁, a.coord₂, W, Y, inverseCoord_one]
  constructor
  · apply inv_injective
    rw [inverseCoord, inv_inv, inv_div]
    unfold r
    field_simp
    ring
  · simp [r, mul_comm]

def omitted (k : ℂ) (P : MarkedLines T) (t : T) : Set ℂ :=
  {r | r = 0 ∨ k / r ∉ P.U t}

include l in
theorem omitted_finite (t : T) : (omitted (c : ℂ)⁻¹ P t).Finite := by
  have hc : (c : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast a.nz)
  apply (((l.finite t).image (fun w => (c : ℂ)⁻¹ / w)).insert 0).subset
  rintro r (h|h)
  · exact .inl h
  · exact .inr ⟨_, h, div_div_cancel₀ hc⟩

def fibre (k : ℂ) (P : MarkedLines T) (t : T) : C(↥(omitted k P t)ᶜ, ↥P.dom) where
  toFun r := ⟨(t, k / r.val), of_not_not fun h => r.property (.inr h)⟩
  continuous_toFun := (continuous_const.prodMk
    (continuous_const.div continuous_subtype_val (fun (r : ↥(omitted k P t)ᶜ) => fun h =>
      r.property (.inl h)))).subtype_mk _

theorem fibre_coord (t : T) (r : ↥(omitted (c : ℂ)⁻¹ P t)ᶜ) :
    let z := l.base (fibre (c : ℂ)⁻¹ P t r)
    (line E).coord (a.x₂.pt z) () = (inverseCoord (c : ℂ)⁻¹ (l.y t) r.val)⁻¹ ∧
    (line E).coord (a.x₁.pt z) () = (inverseCoord (c : ℂ)⁻¹ 1 r.val)⁻¹ := by
  have h : (c : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast a.nz)
  simpa only [fibre, ContinuousMap.coe_mk, div_div_cancel₀ h] using
    l.coords (fibre (c : ℂ)⁻¹ P t r)

theorem missing (t : T) :
    punctures (c : ℂ)⁻¹ (l.y t) ⊆ omitted (c : ℂ)⁻¹ P t ∧
    punctures (c : ℂ)⁻¹ 1 ⊆ omitted (c : ℂ)⁻¹ P t := by
  have mem {r : ℂ} (h : r ∉ omitted (c : ℂ)⁻¹ P t) :
      r ∉ punctures (c : ℂ)⁻¹ (l.y t) ∧ r ∉ punctures (c : ℂ)⁻¹ 1 := by
    let u : ↥(omitted (c : ℂ)⁻¹ P t)ᶜ := ⟨r, h⟩
    have good (f : Pass (chart c).U (line E).H) :=
      (good_iff E _).mp ((line E).good_coord (f.pt (l.base (fibre (c : ℂ)⁻¹ P t u))))
    rw [outside, outside]
    constructor
    · simpa only [(l.fibre_coord t u).1, inv_ne_zero, inv_pow, Ne, inv_eq_one, inv_eq_zero]
        using good a.x₂
    · simpa only [(l.fibre_coord t u).2, inv_ne_zero, inv_pow, Ne, inv_eq_one, inv_eq_zero]
        using good a.x₁
  exact ⟨fun _ h => of_not_not fun e => (mem e).1 h, fun _ h => of_not_not fun e => (mem e).2 h⟩

/-- The two loop classes may be prescribed at once while staying
over the very same base point. -/
theorem loops (x : ↥P.dom) :
    let f := (a.x₂.pt.prodMk a.x₁.pt).comp l.base
    ∀ p : Path (f x) (f x), ∃ q : Path x x,
      (∀ s, (q s).val.1 = x.val.1) ∧ (q.map f.continuous).Homotopic p := by
  intro f
  let t := x.val.1
  let k := (c : ℂ)⁻¹
  have hc : k ≠ 0 := inv_ne_zero (by exact_mod_cast a.nz)
  let S := omitted k P t
  let g := fibre k P t
  have hit : ∃ u : ↥Sᶜ, g u = x := by
    have nz := (l.away x).1
    have h : k / x.val.2 ∉ S := by
      change ¬ (k / x.val.2 = 0 ∨ k / (k / x.val.2) ∉ P.U t)
      rw [div_div_cancel₀ hc]
      exact not_or.mpr ⟨div_ne_zero hc nz, not_not.mpr x.property⟩
    exact ⟨⟨_, h⟩, Subtype.ext (Prod.ext rfl (div_div_cancel₀ hc))⟩
  obtain ⟨u, hu⟩ := hit
  let At (z : ↥P.dom) := ∀ p : Path (f z) (f z), ∃ q : Path z z,
    (∀ s, (q s).val.1 = z.val.1) ∧ (q.map f.continuous).Homotopic p
  apply (congrArg At hu).mp
  intro p
  obtain ⟨h₁, h₂⟩ := l.missing t
  obtain ⟨q, hq⟩ := Plane.in_charts (l.omitted_finite t) (l.apart t) h₁ h₂
    (inverseChart E k (l.y t) (l.ynz t)) (inverseChart E k 1 one_ne_zero) (f.comp g)
    (by
      intro z
      have eq := l.fibre_coord t z
      apply Prod.ext
      · apply (line E).injective_coord
        funext i
        cases i
        exact eq.1.trans (inverseChart_coord E k _ (l.ynz t) (Plane.forget h₁ z)).symm
      · apply (line E).injective_coord
        funext i
        cases i
        exact eq.2.trans (inverseChart_coord E k 1 one_ne_zero (Plane.forget h₂ z)).symm) u p
  exact ⟨q.map g.continuous, fun _ => rfl, hq⟩

end Lines
end
end SectionConjecture.LogBound.LegendreBlock
