import SectionConjecture.LogBound.TraceCharts.PairEvaluation
import SectionConjecture.LogBound.TraceCharts.TransferGerm

/-!
# Transport of the entire prescribed row order

Trmean 217–250 and 316–323. Match one Taylor reading to the actual
path on the original affine chart. Pass to the principal open, then
to the joint graph, keeping the initial order of the rows.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open AlgebraicGeometry
open SAV AV OAI.NumberTheory.Transcendence Vertical Trace TraceRows Filter Topology

variable {k : Type} [Field k] [Algebra k ℂ] {G : AbVar k} {O : OriginChart G}
variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {incl : F →+* k}
  (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
  (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)
  {g : ℕ} (ℓ : Space g ≃ₗ[ℂ] (model A).Lie (Vertical.base F ℂ))
  {n N : ℕ} {V : Vertical.Universal G n} {U : TorusCharts.ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B₀ : TorusCharts.Centre U N K L} {J I₀ H : Type} {D : B₀.Paths J I₀ H}
  {s : V.family.Normalized O} {ι : Type} {u : ι → O.R} {σ : k →+* ℂ}
  {C : D.OnCover s u σ} {Λ : Trace.Basis g} {S : Set (Space g)}

local notation "R" => Localization.Away C.P.d

variable (ev : Evaluation C Λ S) {x : Space g} (hx : x ∈ S)
    (hE : ∀ z ∈ S, ev.u z = chartValue O (pointAt hincl a ℓ z))
    {E A₀ : Type} [CommRing E] [CommRing A₀]
    [Algebra (Localization.Away C.P.d) E] [Algebra (Localization.Away C.P.d) A₀]
    [Algebra E A₀] [IsScalarTower (Localization.Away C.P.d) E A₀]
    {Y Z : Type} [TopologicalSpace Y] [Zero Y] [TopologicalSpace Z] [Zero Z]

include hE in
/-- A single reference reading agrees with the path on the entire
localized base ring. -/
theorem reference_period (p : Z → Space g) (hp : ∀ᶠ z in 𝓝 0, p z ∈ S)
    (Q : Z → A₀ →+* ℂ) (r : Z → E →+* ℂ)
    (hr : ∀ᶠ z in 𝓝 0, r z = (Q z).comp (algebraMap E A₀))
    (hsum : ∀ᶠ z in 𝓝 0,
      ((r z).comp (algebraMap R E)).comp (algebraMap O.R R) =
        chartValue O (pointAt hincl a ℓ (p z))) :
    ∀ᶠ z in 𝓝 0, (Q z).comp (algebraMap R A₀) = ev.ρ hx (p z) := by
  filter_upwards [hp, hr, hsum] with z hp hr hsum
  rw [IsScalarTower.algebraMap_eq R E A₀, ← RingHom.comp_assoc, ← hr]
  apply IsLocalization.ringHom_ext (Submonoid.powers C.P.d)
  rw [hsum, ← hE _ hp]
  refine RingHom.ext fun b => ?_
  rw [RingHom.comp_apply, ev.ρ_algebraMap, ev.site_of_mem hp]

include hE in
/-- Use the single reference row to obtain the local data of
`GraphData.assigned_at_end` along the prescribed period path. -/
theorem ordered_period_germ {m : ℕ} (v : Y → Space g) (p : Z → Space g)
    (hp : ∀ᶠ z in 𝓝 0, p z ∈ S)
    (Q : Fin m → Y → A₀ →+* ℂ) {W : Set Y} (hW : W ∈ 𝓝 0)
    (hQ : ∀ t b, ContinuousOn (fun y => Q t y b) W)
    (ha : ∀ y ∈ W, v y ∈ S ∧ ∀ {n w : ℕ} (order : Fin n ≃ Fin m × Fin w),
      ∃ a : Fin n ↪ Sol (ev.ρ hx (v y)) A₀ × Fin w,
        ∀ i, (a i).1.toRingHom = Q (order i).1 y ∧ (a i).2 = (order i).2)
    (γ : Z → Y) (hc : Continuous γ) (hγ : γ 0 = 0) (t₀ : Fin m)
    (r : Z → E →+* ℂ) (hr : ∀ᶠ z in 𝓝 0, r z = (Q t₀ (γ z)).comp (algebraMap E A₀))
    (hsum : ∀ᶠ z in 𝓝 0, ((r z).comp (algebraMap R E)).comp (algebraMap O.R R) =
        chartValue O (pointAt hincl a ℓ (p z))) :
    ∃ V ∈ 𝓝 (0 : Z), Set.MapsTo γ V W ∧ ∀ {n w : ℕ} (order : Fin n ≃ Fin m × Fin w),
      (∀ i b, ContinuousOn (fun z => Q (order i).1 (γ z) b) V) ∧
      ∀ z ∈ V, ∃ a : Fin n ↪ Sol (ev.ρ hx (p z)) A₀ × Fin w,
        ∀ i, (a i).1.toRingHom = Q (order i).1 (γ z) ∧ (a i).2 = (order i).2 := by
  obtain ⟨V, hV, hm, -, h⟩ :=
    transfer_ordered_germ (ev.ρ hx) v p Q hW hQ ha γ hc hγ t₀
      (reference_period hincl a ℓ ev hx hE p hp (Q t₀ ∘ γ) r hr hsum)
  exact ⟨V, hV, hm, h⟩

end SectionConjecture.LogBound.TraceCharts
