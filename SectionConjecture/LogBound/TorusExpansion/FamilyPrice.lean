import SectionConjecture.LogBound.TorusExpansion.PairPrice

/-!
# A single receiver depth for the issued blocks

Proof-InternalSpecialization §1 and trchoice 34–60. The same depth and
time threshold must work before the marking levels are chosen, even
when the blocks have distinct bottom torsors.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV AV Vertical Division OAI.NumberTheory.Transcendence Arith
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open MovingGates MarkedCharts TraceCharts LocalSplitting Receiver
open Real (exp log)
open scoped Classical

attribute [local instance] PairPatch.ring PairPatch.alg

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)] [Algebra.IsAlgebraic ℚ k]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {c : x.Coordinates}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {σ : Type} [Finite σ] {u : σ → l.T.R} {ν : Parameters l.T.origin u}

variable {n N : ℕ} {V : Universal (target f.π.toProjector) n} {Uᵣ : ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) Uᵣ.C.R) K] [Algebra K L]
  {Bᵣ : TorusCharts.Centre Uᵣ N K L} {J I H : Type} {D : Bᵣ.Paths J I H}
  {σᵣ : k →+* ℂ} {s : V.family.Normalized l.T} {ι : Type} {z : ι → l.T.R}
  {C : D.OnCover s z σᵣ}
  (B : PairPatch l.T C.P.d (u ∘ ν.index) ν.coord)

local notation "cover" => C.P.Cover Bᵣ.ring
local notation "p₀" => Fractions.lift C.P.d l.T.origin (isUnit_iff_ne_zero.mpr C.P.regular)
local notation "hp₀" => OverSpread.pair_zero (C := C) B
local notation "ringC" => Pullback.Cover B.plus.toRingHom cover

variable (right : ν.J → B.A)

local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) right
local notation "vars" => ν.J ⊕ ν.J

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- `Locates` is monotone in the depth: the same radius and control work at a larger depth. -/
private theorem locates_mono {R Z L : Type} [CommRing R] [Algebra (MvPolynomial Z k) R]
    [Fintype Z] {qa : R →+* qbar} {f₀ : Lift k qa (some : Z → Option Z)} {a : L → R}
    {ε R₀ R₁ : ℝ} (h : Locates f₀ a ε R₀) (hR : R₀ ≤ R₁) : Locates f₀ a ε R₁ :=
  h.elim fun r h => h.elim fun D h => ⟨r, D, h.1, h.2.1, fun o => (h.2.2 o).trans hR⟩

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [Finite σ] in
/-- `PairPriced` is monotone in the depth, with the same radius, controls and ink. -/
private theorem pairPriced_mono {den : l.T.R} {P : PairPatch l.T den (u ∘ ν.index) ν.coord}
    {E' : Type} [CommRing E'] [Algebra (Localization.Away den) E']
    [Module.Finite (Localization.Away den) E'] {q₀ : Localization.Away den →ₐ[k] k}
    {hq₀ : P.atOrigin.toRingHom.comp P.plus.toRingHom = q₀.toRingHom} {r₀ : ν.J → P.A}
    {χ : k →+* qbar} {ξ : qbar →+* PadicAlgCl p} {R₀ R₁ η : ℝ} {S : Bottom} {Wc : Coords S}
    {π₀ : S.A →+* E'} {w : Sol q₀.toRingHom E' → Ink Wc.Var}
    (h : PairPriced P E' q₀ hq₀ r₀ χ ξ R₀ η Wc π₀ w) (hR : R₀ ≤ R₁) :
    PairPriced P E' q₀ hq₀ r₀ χ ξ R₁ η Wc π₀ w := by
  let := coverAlgebra P E' r₀
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun a => ⟨(h a).1, fun f₀ => ?_⟩⟩
  obtain ⟨h₁, h₂, h₃⟩ := (h a).2 f₀
  exact ⟨locates_mono h₁ hR, locates_mono h₂ hR,
    h₃.imp fun _ => Exists.imp fun _ h => ⟨h.1, h.2.trans hR⟩⟩

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [Finite σ] in
/-- `PairPrices` is monotone in the depth, with the same ink at each point. -/
private theorem pairPrices_mono {S : Bottom} {Wc : Coords S} {X : OverSpread S Wc C}
    {het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale} {d : ℕ} {j : Fin (d + 1) → J}
    {hc : S.c ∈ S.C.holes} {η K₀ : ℝ} {F : Finset S.A} {D₀ R R₀ R₁ : ℝ} {t : ℕ}
    (h : PairPrices X B right het j hc η K₀ F D₀ R R₀ t) (hR : R₀ ≤ R₁) :
    PairPrices X B right het j hc η K₀ F D₀ R R₁ t := by
  intro χ G₀ _ _ T hT
  obtain ⟨w, hw, hw'⟩ := h χ T hT
  exact ⟨w, fun ξ => pairPriced_mono (hw ξ) hR, hw'⟩

/-- The separation radius, receiver depth and threshold for the time
scale are shared across the finite family. Each block can retain its
own finite set of functions and diagram constants. -/
theorem family_price {Λ : Type} [Finite Λ] {S : Λ → Bottom}
    {Wc : ∀ i, Coords (S i)} (X : ∀ i, OverSpread (S i) (Wc i) C)
    (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale)
    {d : ℕ} (j : Fin (d + 1) → J) (hj : Function.Surjective j)
    (hc : ∀ i, (S i).c ∈ (S i).C.holes) (hp : p ≠ 2) {ρ : ℝ} (hρ : ρ < 1)
    (hgen : Algebra.adjoin k (Set.range u) = ⊤) {δ : ℝ} (hδ : 0 < δ) :
    let ε := (ν.uniform_eq hgen ℂ_[p]).choose
    let η := min δ ε
    0 < η ∧ η ≤ ε ∧
    ∃ (R₀ : ℝ) (t₀ : ℕ), 0 ≤ R₀ ∧
      (∀ t : ℕ, t₀ ≤ t → exp (-(t * log p)) * (1 - ρ)⁻¹ ≤ exp (-R₀) / 2) ∧
      ∀ i : Λ, ∃ (K₀ : ℝ) (F : Finset (S i).A) (D₀ R : ℝ),
        1 ≤ K₀ ∧ 0 ≤ D₀ ∧ 0 ≤ R ∧
        ∀ t : ℕ, t₀ ≤ t → PairPrices (X i) B right het j (hc i) η K₀ F D₀ R R₀ t := by
  intro ε η
  have hη : 0 < η := lt_min hδ (ν.uniform_eq hgen ℂ_[p]).choose_spec.1
  refine ⟨hη, min_le_right _ _, ?_⟩
  choose K₀ F D₀ R R₀ t₀ hK hD hR _ ht using fun i =>
    (pair_priced_at (X i) B right het j hj (hc i) hp hρ hgen hδ).2.2
  obtain ⟨c₁, hc₁⟩ := exists_time_scale ⟨p, Fact.out⟩ hρ (max 0 (⨆ i, R₀ i))
  refine ⟨max 0 (⨆ i, R₀ i), max c₁ (⨆ i, t₀ i), le_max_left _ _,
    fun t ht' => hc₁ t (max_le_iff.mp ht').1, fun i => ⟨K₀ i, F i, D₀ i, R i, hK i, hD i, hR i,
      fun t ht' => pairPrices_mono B right ((ht i t ?_).2) ?_⟩⟩
  · exact (le_ciSup (Set.finite_range t₀).bddAbove i).trans (max_le_iff.mp ht').2
  · exact (le_ciSup (Set.finite_range R₀).bddAbove i).trans (le_max_right _ _)

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
