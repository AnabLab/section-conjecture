import SectionConjecture.LogBound.SeedEstimates.NamedTour

/-!
# Read interpolated stops after an étale change of base

Trmark 163–186. Use the same regular functions on the original spread at
each point of the lifted reference fibre. Several such points may read
one original path. The set of constants works on a tube containing all
of them, with the determinant bound fixed before the paths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open SAV OAI.NumberTheory.Transcendence
open Vertical AV TorusCharts PeriodBounds HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Transport MarkedCharts Filter Topology SurfaceMetric
open scoped UpperHalfPlane Polynomial

variable {k : Type} [Field k] {G : AbVar k} {g N : ℕ} {U₀ : Universal G g}
    {U : ScalarOpen U₀.family} {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} {I Q : Type} [Fintype I] [DecidableEq I]
    {b : Option Bool → H.ring} {hole : Q → H.ring} {q₀ : Q}
    {sep : ∀ x : H.Fibre, ∀ e q, e ≠ none ∨ q ≠ q₀ → x (b e) ≠ x (hole q)}
    {σ : k →+* ℂ} {O : OriginChart G} {r₀ : U₀.family.Normalized O}
    {ι : Type} {z₀ : ι → O.R}
    {T : H.Fibre → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {B : ∀ j, MarkedBlock (P j) I}
    {y : ∀ j, (P j).Y} {a : ∀ j, PathDesign (B j).gen (y j)}
    (u : SelectedTour b hole q₀ sep σ r₀ z₀ (B := B) a)
    {J : Type} (ρ : J → H.Fibre)

section

variable [CharZero k]
    {E R : Type} [CommRing E] [CommRing R] {d : ℕ}
    {f : MvPolynomial (Fin d) k →+* E} {A : RationalChart f}
    {p : E[X] →+* R} {q : R →+* E} (D : MovingChart A p q) (base : H.ring →+* E)
    (lift : Vertex I u.m → A.R) (z : J → E →+* ℂ)

local notation "vert" => fun e => D.ψ (Polynomial.C (lift e))

/-- The endpoints are identities of functions. The other readings only
use the forward map to the étale base. -/
theorem SelectedTour.chart_stops
    (hl : ∀ e, A.incl (lift e) = base (u.R.w e))
    (hc : b none = 0) (ho : b (some false) = 1) (ht : b (some true) = 1)
    (hz : ∀ j, (z j).comp base = σ.comp (ρ j).toRingHom) :
    (vert) cusp = 0 ∧ (vert) origin = 1 ∧ (vert) tip = 1 ∧
    ∀ j e, ((z j).comp D.toSpread) ((vert) e) = σ (ρ j (u.R.w e)) := by
  have h₀ : lift cusp = 0 := A.inj (by rw [hl, cusp, u.fixed, hc, map_zero, map_zero])
  have h₁ : lift origin = 1 := A.inj (by rw [hl, origin, u.fixed, ho, map_one, map_one])
  have h₂ : lift tip = 1 := A.inj (by rw [hl, tip, u.fixed, ht, map_one, map_one])
  refine ⟨by simp only [h₀, map_zero],
    by simp only [h₁, map_one],
    by simp only [h₂, map_one], ?_⟩
  intro j e
  rw [RingHom.comp_apply, D.toSpread_ψ, Polynomial.eval_C, hl]
  exact RingHom.congr_fun (hz j) _

end

variable [Finite J] {S : Bottom} (centre : Vertex I u.m → S.A)
    (loc : ∀ j, T (ρ j) → S.A →+* ℂ) (V : ∀ j, Set (T (ρ j)))
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (π : X → Y) (y₀ : Y) (p : J → X) (t : ∀ j, X × ℂ → T (ρ j))
    (N₀ : J → Set (X × ℂ)) (read : X × ℂ → S.A →+* ℂ)

local notation "base₀" => (fun j => MarkedLines.base (P (ρ j)) (y (ρ j)))

/-- Restrict the path table along the projection of reference points.
The positions and symbols still come from the original table. -/
theorem SelectedTour.at_lifts {bound : ℕ}
    (cap : ∀ i, (routes (a i) u.m).mat.det.natAbs ≤ bound)
    (horigin : centre origin = S.c + 1) (haux : centre tip = S.C.aux)
    (hcusp : S.c ∈ S.C.holes)
    (punctured : ∀ j, (P (ρ j)).Punctured)
    (central : ∀ j e, loc j (base₀ j) (centre e) = σ (ρ j (u.R.w e)))
    (cont : ∀ j h, Continuous (fun w => loc j w h))
    (mem : ∀ j, V j ∈ 𝓝 (base₀ j))
    (line : ∀ j, ∀ᶠ w in 𝓝 (base₀ j),
      (P (ρ j)).aux w = loc j w S.C.aux ∧
      (∀ z : ℂ, z ∈ (P (ρ j)).U w ↔ ∀ h ∈ S.C.holes, z ≠ loc j w h))
    (hπ : IsProperMap π) (hov : ∀ j, π (p j) = y₀) (cover : π ⁻¹' {y₀} ⊆ Set.range p)
    (near : ∀ j, N₀ j ∈ 𝓝 (p j, 0))
    (ht : ∀ j, Tendsto (t j) (𝓝 (p j, 0)) (𝓝 (base₀ j)))
    (hread : ∀ j, ∀ᶠ q in 𝓝 (p j, 0), loc j (t j q) = read q) :
    ∃ (D₀ r ε : ℝ) (U₁ : Set Y), 0 ≤ D₀ ∧ 0 < r ∧ 0 < ε ∧ U₁ ∈ 𝓝 y₀ ∧
      ∀ (q : X × ℂ), π q.1 ∈ U₁ → ‖q.2‖ < ε →
        AtFoot (B := fun j => B (ρ j)) (Z := fun _ => Places I u.m)
          (fun j => routes (a (ρ j)) u.m) (fun _ => u.order)
          loc V t N₀ (centre ∘ word u.order) u.order.pos
          (fun _ => centre ∘ Sum.inr) bound D₀ r q (read q) := by
  let := Plank.holds
  choose s _ using fun j => (punctured j).stands _ (y (ρ j)) rfl
  have start (j) : (P (ρ j)).z (y (ρ j)) = loc j (base₀ j) S.c + 1 := by
    rw [← map_one (loc j (base₀ j)), ← map_add, ← horigin, central, origin, u.fixed]
    exact u.start (ρ j)
  have sung (j) : (routes (a (ρ j)) u.m).Sings
      (fun v => loc j (base₀ j) (centre (.inr v))) (y (ρ j)) := by
    simp_rw [central]
    exact u.sings (ρ j)
  obtain ⟨_, D₀, r, ε, U₁, hD, hr, he, hU, all⟩ :=
    reserve_centres (B := fun j => B (ρ j)) (Z := fun _ => Places I u.m)
      (fun j => routes (a (ρ j)) u.m) (fun _ => Sum.inr) (fun j => y (ρ j))
      (fun _ => u.order) loc V π y₀ p t N₀ read centre (word u.order) u.order.pos
      origin tip sung (fun _ => rfl) horigin haux
      (fun j => word_middle u.order (B := B) a (ρ j)) hcusp s start
      cont mem line hπ hov cover near ht hread
  exact ⟨D₀, r, ε, U₁, hD, hr, he, hU,
    fun q hq hε => (all q hq hε).det_le (fun j => cap (ρ j))⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
