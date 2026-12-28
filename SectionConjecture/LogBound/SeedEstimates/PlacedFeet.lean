import SectionConjecture.LogBound.SeedEstimates.OrderedFeet
import SectionConjecture.LogBound.SeedEstimates.OrderedMarks

/-!
# Read the traversal on the actual bottom of the ordered model

Trmark 163–220. The functions on the word are independent of the level
and the chosen mark. The chart, its punctures, the location and the
determinant bound are those used for the full frame.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open SAV OAI.NumberTheory.Transcendence
open Vertical AV TorusCharts PeriodBounds HodgeBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Transport MarkedCharts HallFrames Filter Topology
open scoped Polynomial

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g N : ℕ} {U₀ : Universal G g} {U : ScalarOpen U₀.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} {I Q : Type} [Fintype I] [DecidableEq I]
    {b : Option Bool → H.ring} {hole : Q → H.ring} {q₀ : Q}
    {sep : ∀ x : H.Fibre, ∀ e q, e ≠ none ∨ q ≠ q₀ → x (b e) ≠ x (hole q)}
    {σ : k →+* ℂ} {O : OriginChart G} {r₀ : U₀.family.Normalized O}
    {ι : Type} {z₀ : ι → O.R} {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {B : MarkedBlock P I} {y : H.Fibre → P.Y} {a : ∀ j, PathDesign B.gen (y j)}
    (u : SelectedTour b hole q₀ sep σ r₀ z₀ (B := fun _ => B) (y := y) a)
    {J : Type} [Finite J] (ρ : J → H.Fibre)
    {E R : Type} [CommRing E] [CommRing R] [IsDomain R] {d : ℕ}
    {f : MvPolynomial (Fin d) k →+* E} {A : RationalChart f}
    {p : E[X] →+* R} {q : R →+* E} (D : MovingChart A p q) (base : H.ring →+* E)
    (lift : Vertex I u.m → A.R) (z : J → E →+* ℂ)
    {e : E →+* ℂ} {he : ∀ x : k, e (f (MvPolynomial.C x)) = σ x}
    {C : Cage (D.orderedHall σ e he)} {l : T → (D.orderedHall σ e he).Pt}
    (c : Placement C P (fun w => (l w).toRingHom))
    {G₀ : Type} [Group G₀] [Finite G₀] (F₀ : Torsor C.B G₀)
    (V : J → Set T) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (π : X → Y) (y₀ : Y) (x : J → X) (t : J → X × ℂ → T)
    (N₀ : J → Set (X × ℂ)) (read : X × ℂ → D.R →+* ℂ)

local notation "vert" => fun i => D.ψ (Polynomial.C (lift i))
local notation "route" => (vert) ∘ word u.order

include c in
set_option maxHeartbeats 400000 in
/-- Supply the actual order, ordinary columns, and reference feet to
the comparison with the wire. Only the local readings and the covering
neighbourhoods remain to be specified on the motion. -/
theorem SelectedTour.placed_feet {bound : ℕ}
    (cap : ∀ i, (routes (a i) u.m).mat.det.natAbs ≤ bound)
    (hl : ∀ i, A.incl (lift i) = base (u.R.w i))
    (hc : b none = 0) (ho : b (some false) = 1) (htip : b (some true) = 1)
    (hz : ∀ j, (z j).comp base = σ.comp (ρ j).toRingHom)
    (cusp : C.cusp) (aux : C.aux = 1) (hp : P.Punctured)
    (central : ∀ j, (l (P.base (y (ρ j)))).toRingHom = (z j).comp D.toSpread)
    (mem : ∀ j, V j ∈ 𝓝 (P.base (y (ρ j))))
    (hπ : IsProperMap π) (hov : ∀ j, π (x j) = y₀) (cover : π ⁻¹' {y₀} ⊆ Set.range x)
    (near : ∀ j, N₀ j ∈ 𝓝 (x j, 0))
    (ht : ∀ j, Tendsto (t j) (𝓝 (x j, 0)) (𝓝 (P.base (y (ρ j)))))
    (hread : ∀ j, ∀ᶠ q in 𝓝 (x j, 0), (l (t j q)).toRingHom = read q) :
    (route) 0 = 0 ∧ (route) (Fin.last u.n) = 0 ∧
    (∀ i, (route) (u.order.pos i).succ = C.aux) ∧
    ∃ (D₀ r ε : ℝ) (U₁ : Set Y), 0 ≤ D₀ ∧ 0 < r ∧ 0 < ε ∧ U₁ ∈ 𝓝 y₀ ∧
      ∀ q : X × ℂ, π q.1 ∈ U₁ → ‖q.2‖ < ε →
        AtFoot (S := D.bottom C 0 F₀) (B := fun _ : J => B) (Z := fun _ => Places I u.m)
          (fun j => routes (a (ρ j)) u.m) (fun _ => u.order)
          (fun _ : J => fun w => (l w).toRingHom) V t N₀ (route) u.order.pos
          (fun _ => (vert) ∘ Sum.inr)
          bound D₀ r q (read q) := by
  obtain ⟨zero, start, tip, values⟩ := u.chart_stops ρ D base lift z hl hc ho htip hz
  obtain ⟨cont, line⟩ := chart_lines D σ e he c
  refine ⟨by rw [Function.comp_apply, word_start]; exact zero,
    by rw [Function.comp_apply, word_end]; exact zero,
    fun i => by rw [Function.comp_apply, word_tip, aux]; exact tip, ?_⟩
  refine u.at_lifts (S := D.bottom C 0 F₀) ρ (vert)
    (fun _ : J => fun w => (l w).toRingHom) V π y₀ x t N₀ read cap
    (start.trans (zero_add _).symm) (tip.trans aux.symm) cusp (fun _ => hp) ?_
    (fun _ => cont) mem (fun _ => Eventually.of_forall line) hπ hov cover near ht hread
  intro j i
  dsimp only
  rw [central]
  exact values j i

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
