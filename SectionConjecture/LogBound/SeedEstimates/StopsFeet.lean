import SectionConjecture.LogBound.SeedEstimates.StopsTable
import SectionConjecture.LogBound.SeedEstimates.PlacedFeet

/-!
# All reference feet for the table at its issued level

Trmark 163–220. The positions and names refer to one route on
the original centre. A covering may list each reference point
several times. The neighbourhood and determinant bound then work
for the whole covering at once.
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

local instance stopsFeetDigit : Digit := ⟨2, Nat.prime_two⟩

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
    {n₀ : ℕ} {level : ℕ} {β : D.R →+* qbar}


variable {aux : C.aux = 1}
    (u : TowerStops σ r₀ z₀ D F n₀ aux) (a : StopsTable D F level β n₀)
    {J : Type} [Finite J] (ρ : J → H.Fibre) (V₁ : J → Set T)
    {X Y₁ : Type} [TopologicalSpace X] [TopologicalSpace Y₁]
    (p₁ : X → Y₁) (y₀ : Y₁) (x : J → X) (t : J → X × ℂ → T)
    (N₁ : J → Set (X × ℂ)) (read : X × ℂ → D.R →+* ℂ)

set_option maxHeartbeats 400000 in
/-- Choose the neighbourhood and both radii before the visible level,
the table and the point on its base. -/
theorem TowerStops.uniform_feet
    (mem : ∀ j, V₁ j ∈ 𝓝 (P.base (u.y (ρ j))))
    (hp : IsProperMap p₁) (hov : ∀ j, p₁ (x j) = y₀) (cover : p₁ ⁻¹' {y₀} ⊆ Set.range x)
    (near : ∀ j, N₁ j ∈ 𝓝 (x j, 0))
    (ht : ∀ j, Tendsto (t j) (𝓝 (x j, 0)) (𝓝 (P.base (u.y (ρ j)))))
    (hread : ∀ j, ∀ᶠ q in 𝓝 (x j, 0), (π (t j q)).toRingHom = read q) :
    ∃ (D₀ r ε : ℝ) (U₁ : Set Y₁), 0 ≤ D₀ ∧ 0 < r ∧ 0 < ε ∧ U₁ ∈ 𝓝 y₀ ∧
      ∀ q : X × ℂ, p₁ q.1 ∈ U₁ → ‖q.2‖ < ε →
        AtFoot (S := D.bottom C 0 (F.levels n₀)) (B := fun _ : J => F.block)
          (Z := fun _ => Places I u.tour.m)
          (fun j => routes (u.design (ρ j)) u.tour.m) (fun _ => u.tour.order)
          (fun _ w => (π w).toRingHom)
          V₁ t N₁ (u.X.centre ∘ word u.tour.order) u.tour.order.pos
          (fun _ => u.X.centre ∘ Sum.inr) bound D₀ r q (read q) := by
  rw [show u.X.centre = fun i => D.ψ (Polynomial.C (u.lift i)) from
    funext fun i => (u.sections i).2]
  exact (u.tour.placed_feet ρ D (RingHom.id _) u.lift (fun j => σ.comp (ρ j).toRingHom)
    (l := π) place (F.levels n₀) V₁ p₁ y₀ x t N₁ read u.size (fun i => (u.sections i).1)
    rfl rfl rfl (fun _ => rfl) F.cusp aux
    (place.block (chosen F.full) F.block F.cusp F.large).punctured
    (fun j => u.read (ρ j)) mem hp hov cover near ht hread).2.2.2

set_option maxHeartbeats 400000 in
/-- The comparison uses the base equivalence of the very table
inserted into the wire. -/
theorem TowerStops.feet
    (mem : ∀ j, V₁ j ∈ 𝓝 (P.base (u.y (ρ j))))
    (hp : IsProperMap p₁) (hov : ∀ j, p₁ (x j) = y₀) (cover : p₁ ⁻¹' {y₀} ⊆ Set.range x)
    (near : ∀ j, N₁ j ∈ 𝓝 (x j, 0))
    (ht : ∀ j, Tendsto (t j) (𝓝 (x j, 0)) (𝓝 (P.base (u.y (ρ j)))))
    (hread : ∀ j, ∀ᶠ q in 𝓝 (x j, 0), (π (t j q)).toRingHom = read q) :
    ∃ (D₀ r ε : ℝ) (U₁ : Set Y₁), 0 ≤ D₀ ∧ 0 < r ∧ 0 < ε ∧ U₁ ∈ 𝓝 y₀ ∧
      ∀ q : X × ℂ, p₁ q.1 ∈ U₁ → ‖q.2‖ < ε →
        AtFoot (S := D.bottom C 0 (F.levels n₀)) (B := fun _ : J => F.block)
          (Z := fun _ => Places I u.tour.m)
          (fun j => routes (u.design (ρ j)) u.tour.m) (fun _ => u.tour.order)
          (fun _ w => (π w).toRingHom.comp a.table.base.toRingHom)
          V₁ t N₁ (u.X.centre ∘ word u.tour.order) u.tour.order.pos
          (fun _ => u.X.centre ∘ Sum.inr) bound D₀ r q (read q) := by
  have eq (w : T) : (π w).toRingHom.comp a.table.base.toRingHom = (π w).toRingHom := by
    ext r
    exact congrArg (π w).toRingHom (a.fixed r)
  simp_rw [eq]
  exact u.uniform_feet ρ V₁ p₁ y₀ x t N₁ read mem hp hov cover near ht hread

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
