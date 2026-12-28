import SectionConjecture.LogBound.SeedEstimates.StopsFeet

/-!
# Neighbourhoods for the actual marked lifts

Trmark 163–220. Use the full tuple of reference base points with
a distinguished tag. Change just its entry to the displaced point.
The finite projection gives one radius and one bound, and the
chosen tag remains visible in the chart witness.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open SAV OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink
open Vertical AV TorusCharts PeriodBounds HodgeBounds MarkedSystems PuiseuxBounds
open Transport MarkedCharts TraceCharts RootedSweep HallFrames
open Filter Topology
open scoped Polynomial

local instance visitRegionDigit : Digit := ⟨2, Nat.prime_two⟩

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g N : ℕ} {U₀ : Universal G g} {U : ScalarOpen U₀.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} {σ : k →+* ℂ}
    {O : OriginChart G} {r₀ : U₀.family.Normalized O} {ι : Type} {z₀ : ι → O.R}
    {R : Type} [CommRing R] [IsDomain R]
    {f : MvPolynomial (Fin (g + (model G).dim)) k →+* H.ring} {A : RationalChart f}
    {p : H.ring[X] →+* R} {q : R →+* H.ring} {D : MovingChart A p q}
    {z : H.ring →+* ℂ} {hσ : ∀ i : k, z (f (MvPolynomial.C i)) = σ i}
    {C : Cage (D.orderedHall σ z hσ)}
    {I : Type} [Fintype I] [DecidableEq I]
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {π : T → (D.orderedHall σ z hσ).Pt} {Y : VariationTuple}
    {V : TensorPresentation Y I} {arm : ∀ j, Pass C.W (Y.U j)}
    {place : Placement C P (fun t => (π t).toRingHom)}
    {n det bound : ℕ} {F : NamedFrame V arm place n det bound}
    {n₀ : ℕ}


variable {aux : C.aux = 1}
    (u : TowerStops σ r₀ z₀ D F n₀ aux)
    {J : Type} [Finite J] (ρ : J → H.Fibre) (V₁ : J → Set T)

/-- The neighbourhoods and bounds are fixed before the moving level
or any angular argument. The chart remembers the exact reference tag. -/
def TowerStops.InRegions (D₀ r ε : ℝ) (U : J → Set T) : Prop :=
  ∀ q : (J × T) × ℂ, q.1.2 ∈ U q.1.1 → ‖q.2‖ < ε →
    AtFoot (S := D.bottom C 0 (F.levels n₀)) (B := fun _ : J => F.block)
      (Z := fun _ => Places I u.tour.m)
      (fun j => routes (u.design (ρ j)) u.tour.m) (fun _ => u.tour.order)
      (fun _ w => (π w).toRingHom) V₁ (fun _ q => q.1.2) (fun j => {q | q.1.1 = j})
      (u.X.centre ∘ word u.tour.order) u.tour.order.pos
      (fun _ => u.X.centre ∘ Sum.inr) bound D₀ r q (π q.1.2).toRingHom

set_option maxHeartbeats 400000 in
/-- All visits near the original marks, with the given labels even if
two tags lie over the same point of the fibre. -/
theorem TowerStops.neighbourhoods
    (mem : ∀ j, V₁ j ∈ 𝓝 (P.base (u.y (ρ j)))) :
    ∃ (D₀ r ε : ℝ) (U : J → Set T), 0 ≤ D₀ ∧ 0 < r ∧ 0 < ε ∧
      (∀ j, U j ∈ 𝓝 (P.base (u.y (ρ j)))) ∧
      u.InRegions ρ V₁ D₀ r ε U := by
  classical
  let : TopologicalSpace J := ⊥
  let : DiscreteTopology J := ⟨rfl⟩
  let y : J → T := fun j => P.base (u.y (ρ j))
  let X := J × (J → T)
  let start : J → X := fun j => (j, y)
  have cover : (Prod.snd : X → J → T) ⁻¹' {y} ⊆ Set.range start := by
    rintro ⟨j, z⟩ (h : z = y)
    exact ⟨j, by rw [h]⟩
  have near (j : J) : ∀ᶠ q : X × ℂ in 𝓝 (start j, 0), q.1.1 = j :=
    (continuous_fst.fst.tendsto (start j, (0 : ℂ))).eventually
      (show ∀ᶠ i in 𝓝 j, i = j by simp [nhds_discrete])
  obtain ⟨D₀, r, ε, U, hD, hr, hε, hU, visit⟩ :=
    u.uniform_feet ρ V₁ Prod.snd y start (fun j q => q.1.2 j) (fun j => {q | q.1.1 = j})
      (fun q => (π (q.1.2 q.1.1)).toRingHom) mem isProperMap_snd_of_compactSpace
      (fun _ => rfl) cover near
      (fun j => ((continuous_apply j).comp continuous_fst.snd).tendsto _)
      (fun j => (near j).mono fun q h => by rw [h])
  refine ⟨D₀, r, ε, fun j => (Function.update y j) ⁻¹' U, hD, hr, hε, ?_, ?_⟩
  · intro j
    have h : Continuous (Function.update y j) := continuous_const.update j continuous_id
    apply (h.tendsto (y j))
    rw [Function.update_eq_self]
    exact hU
  rintro ⟨⟨j, x⟩, z⟩ hx hz
  obtain ⟨i, a, f₀, o, hi, ha, rest⟩ := visit ((j, Function.update y j x), z) hx hz
  change j = i at hi
  subst i
  refine ⟨j, a, f₀, o, rfl, ?_, ?_⟩
  · simpa only [Function.update_self] using ha
  · simpa only [Function.update_self] using rest

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
