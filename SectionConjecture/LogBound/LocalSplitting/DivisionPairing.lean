import SectionConjecture.LogBound.LocalSplitting.DivisionLift
import SectionConjecture.LogBound.LocalSplitting.CorrectedDistance
import SectionConjecture.LogBound.TorusCharts.CentreFibre
import SectionConjecture.LogBound.JointPlan.Centres.LiftPairing

/-!
# Pairing every origin lift with its corrected division lift

Trmark 119–160, trperiod 982–1013. Interpolate the indicators of
the individual origin lifts before choosing the depth of the arc.
Small changes in these functions keep the lifts distinct at the
receiver. Equal fibre cardinalities then give a bijection.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open SAV AV Vertical TorusCharts Division
open OAI.NumberTheory.Transcendence JointPlan.Centres
open scoped Classical

variable {k : Type} [Field k] {D E : Type} [CommRing D] [Algebra k D]
  [CommRing E] [Algebra D E] [Module.Finite D E]

/-- An indicator at the origin, defined on the whole cover. -/
def indicator (p : D →ₐ[k] k) (x : Sol p.toRingHom E) : E :=
  (CentreFibre.interpolate (u := p) fun y : Sol p.toRingHom E => if y = x then 1 else 0).choose

theorem indicator_apply (p : D →ₐ[k] k) (x y : Sol p.toRingHom E) :
    y (indicator p x) = if y = x then 1 else 0 :=
  (CentreFibre.interpolate (u := p) fun y : Sol p.toRingHom E =>
    if y = x then 1 else 0).choose_spec y

/-- A candidate assignment close on all the indicators is bijective. -/
theorem bijective_of_indicator [Module.Free D E] [Algebra.Etale D E] [IsAlgClosed k]
    (p : D →ₐ[k] k) {v : D →+* k} (f : Sol p.toRingHom E → Sol v E)
    {K : Type} [NormedField K] (κ : k →+* K)
    (hn : ∀ x i, ‖κ (f x (indicator p i)) - κ (x (indicator p i))‖ ≤ 1 / 3) :
    Function.Bijective f := by
  let := fibreFintype p.toRingHom E
  let := fibreFintype v E
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by rw [Sol.card, Sol.card]⟩
  intro x y h
  by_contra hxy
  have hx := hn x y
  have hy := hn y y
  rw [h, indicator_apply, ite_eq_right hxy, map_zero, sub_zero] at hx
  rw [indicator_apply, ite_eq_left rfl, map_one] at hy
  have h₁ := norm_sub_le (κ (f y (indicator p y))) (κ (f y (indicator p y)) - 1)
  rw [sub_sub_cancel, norm_one] at h₁
  linarith

/-- One control on both lists also gives each separate control at
the requested accuracy, without enlarging the depth. -/
theorem Locates.both {R Z L J : Type} [CommRing R] [Algebra (MvPolynomial Z k) R] [Fintype Z]
    {qa : R →+* qbar} {l : Lift k qa (some : Z → Option Z)} {a : L → R} {b : J → R}
    {ε η R₀ : ℝ} (h : Locates l (Sum.elim a b) (min ε η) R₀) :
    Locates l a ε R₀ ∧ Locates l b η R₀ := by
  obtain ⟨r, C, hr, hε, hC⟩ := h
  exact ⟨⟨r, { C with includes := fun i => C.includes (.inl i) }, hr,
    hε.trans (min_le_left ..), hC⟩, ⟨r, { C with includes := fun i => C.includes (.inr i) },
    hr, hε.trans (min_le_right ..), hC⟩⟩

namespace PairPatch

attribute [local instance] PairPatch.ring PairPatch.alg

variable [CharZero k] [IsAlgClosed k] {G : AbVar k} {O : OriginChart G}
  {X I : Type} {d : O.R} {s : X → O.R} {δ : I → O.R} (P : PairPatch O d s δ)
  (E : Type) [CommRing E] [Algebra (Localization.Away d) E]
  [Module.Finite (Localization.Away d) E] [Module.Free (Localization.Away d) E]
  [Algebra.Etale (Localization.Away d) E] [Nontrivial E]
  (p : Localization.Away d →ₐ[k] k) (hp : P.atOrigin.toRingHom.comp P.plus.toRingHom = p.toRingHom)

local notation "m" => P.plus.toRingHom
local notation "R" => Pullback.Cover m E
local notation "inc" => algebraMap P.A R

/-- Keep any further comparison conclusion on each corrected
reading while enumerating the full division fibre exactly once. -/
theorem division_pairing (v : O.R →ₐ[k] k) (χ : k →+* qbar)
    {K : Type} [NormedField K] (ω : qbar →+* K) (Good : Sol p.toRingHom E → (R →+* qbar) → Prop)
    (h : ∀ x, ∃ qb : R →+* qbar,
      qb.comp ((inc).comp P.left.toRingHom) = χ.comp v.toRingHom ∧
      qb.comp ((inc).comp P.right.toRingHom) = χ.comp O.origin.toRingHom ∧
      (∀ i, ‖ω (qb (Pullback.fromCover m E (indicator p i))) -
        ω (Pullback.origin m P.atOrigin χ ((Pullback.fibre m P.atOrigin hp).symm x)
          (Pullback.fromCover m E (indicator p i)))‖ ≤ 1 / 3) ∧ Good x qb) :
    ∃ hv : IsUnit (v d), ∃ e : Sol p.toRingHom E ≃ Sol (Fractions.lift d v hv).toRingHom E,
      ∀ x, ∃ qb : R →+* qbar,
        qb.comp (Pullback.fromCover m E) = χ.comp (e x).toRingHom ∧ Good x qb := by
  choose qb hl hr hn hgood using h
  have hu (x : Sol p.toRingHom E) := P.division_lift E v χ (qb x) (hl x) (hr x)
  obtain ⟨x₀⟩ := LiftPairing.fibreNonempty (E := E) p.toRingHom
  obtain ⟨hv, _⟩ := hu x₀
  have hb (x : Sol p.toRingHom E) : ∃ b : Sol (Fractions.lift d v hv).toRingHom E,
      (qb x).comp (Pullback.fromCover m E) = χ.comp b.toRingHom :=
    (hu x).choose_spec.exists
  choose b hb using hb
  refine ⟨hv, Equiv.ofBijective b (bijective_of_indicator p b (ω.comp χ) ?_),
    fun x => ⟨qb x, hb x, hgood x⟩⟩
  intro x i
  have he := Pullback.origin_comp m P.atOrigin χ (RingHom.id E) hp x
  have h₁ := RingHom.congr_fun he (indicator p i)
  have h₂ := RingHom.congr_fun (hb x) (indicator p i)
  change Pullback.origin m P.atOrigin χ ((Pullback.fibre m P.atOrigin hp).symm x)
    (Pullback.fromCover m E (indicator p i)) = χ (x (indicator p i)) at h₁
  change qb x (Pullback.fromCover m E (indicator p i)) = χ (b x (indicator p i)) at h₂
  rw [RingHom.comp_apply, RingHom.comp_apply, ← h₁, ← h₂]
  exact hn x i

end PairPatch
end SectionConjecture.LogBound.LocalSplitting.Receiver
