import SectionConjecture.LogBound.TorusExpansion.PairedLevels
import SectionConjecture.LogBound.TraceCharts.DivisionScale
import SectionConjecture.LogBound.TraceCharts.PairScale

/-!
# The receiver price on the translated pair chart

Doubt 4b of #3672, for #2130 and #2098. Trmark 119–151, trperiod 982–1013
and Proof-MarkedFibres, “Equality of germs and weights”.

Use the smaller of the proposed price radius and the uniform separation
radius of the inverse chart. The full list of generators and the indicators
of **all** origin lifts are priced together by `ArcScale.separate`. The
depth and the time threshold come before the level, the event and the
embeddings. At a fixed level, one ink per point works for all receiver places
and all the markings. This supplies `hη` of `actual_pairing` and `price` of
`Pairs.levels` with the same radius.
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

section Price

variable {den : l.T.R} (B : PairPatch l.T den (u ∘ ν.index) ν.coord)
  (E : Type) [CommRing E] [Algebra (Localization.Away den) E]
  [Module.Finite (Localization.Away den) E] (p₀ : Localization.Away den →ₐ[k] k)
  (hp₀ : B.atOrigin.toRingHom.comp B.plus.toRingHom = p₀.toRingHom)

local notation "ringC" => Pullback.Cover B.plus.toRingHom E
local notation "vars" => ν.J ⊕ ν.J

/-- The receiver price with independent right coordinates. Taking
`right := H.r ∘ H.coord` gives the very same polynomial algebra as
`compare_divisions_at` and `Perturbation.ReadsBoth`. -/
def PairPricedAt (right : ν.J → B.A) (χ : k →+* qbar) (ξ : qbar →+* PadicAlgCl p)
    (R₀ η : ℝ) {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E)
    (w : Sol p₀.toRingHom E → Ink Wc.Var) : Prop :=
  let := Pullback.coordinates (k := k) B.plus.toRingHom E (Sum.elim (B.left ∘ u ∘ ν.index) right)
  let π := bottomMap B E π₀
  let qa := arcCentre B E p₀ hp₀ χ
  ∃ r : ℝ, 0 ≤ r ∧ ∀ x : Sol p₀.toRingHom E, (w x).s (localPlace ξ) < r ∧
  ∀ f₀ : Lift k (qa x) (some : vars → Option vars),
    Locates f₀ (fun i => algebraMap B.A ringC (B.left (u i))) η R₀ ∧
    Locates f₀ (Pullback.fromCover B.plus.toRingHom E ∘ Receiver.indicator p₀) (1 / 3) R₀ ∧
    ∃ (C : Control f₀.map (π ∘ Wc.u)) (C' : Control (marked Wc ((qa x).comp π)) Wc.u),
      chartDepth Wc.Var (C'.slope (localPlace ξ)) 0 ≤ r ∧
      chartDepth vars (C.slope (localPlace ξ)) r ≤ R₀

omit [Finite σ] [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- On the original right chart this is the price hypothesis of `Pairs.levels`. -/
theorem pairPricedAt_standard (χ : k →+* qbar) (ξ : qbar →+* PadicAlgCl p)
    (R₀ η : ℝ) {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E)
    (w : Sol p₀.toRingHom E → Ink Wc.Var) :
    PairPricedAt B E p₀ hp₀ (B.right ∘ ν.coord) χ ξ R₀ η Wc π₀ w ↔
      PairPriced B E p₀ hp₀ χ ξ R₀ η Wc π₀ w := Iff.rfl

end Price

variable {n N : ℕ} {V : Universal (target f.π.toProjector) n} {Uᵣ : ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) Uᵣ.C.R) K] [Algebra K L]
  {Bᵣ : TorusCharts.Centre Uᵣ N K L} {J I H : Type} {D : Bᵣ.Paths J I H}
  {σᵣ : k →+* ℂ} {s : V.family.Normalized l.T} {ι : Type} {z : ι → l.T.R}
  {C : D.OnCover s z σᵣ} {S : Bottom} {Wc : Coords S} (X : OverSpread S Wc C)
  (B : PairPatch l.T C.P.d (u ∘ ν.index) ν.coord)

local notation "cover" => C.P.Cover Bᵣ.ring
local notation "p₀" => Fractions.lift C.P.d l.T.origin (isUnit_iff_ne_zero.mpr C.P.regular)
local notation "hp₀" => OverSpread.pair_zero (C := C) B
local notation "ringC" => Pullback.Cover B.plus.toRingHom cover

variable (right : ν.J → B.A)

local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) right
local notation "vars" => ν.J ⊕ ν.J

/-- The simultaneous route and receiver prices for every level torsor. The
ink is selected before the receiver place and the lift. -/
def PairPrices (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale)
    {d : ℕ} (j : Fin (d + 1) → J) (hc : S.c ∈ S.C.holes)
    (η : ℝ) (K₀ : ℝ) (F : Finset S.A) (D₀ R R₀ : ℝ) (t : ℕ) : Prop :=
  let := Pullback.coordinates (k := k) B.plus.toRingHom cover args
  have := C.P.etale Bᵣ.ring
  have := Pullback.cover_etale B.plus.toRingHom cover args het
  have := C.P.finite Bᵣ.ring
  let π := bottomMap B cover X.base
  ∀ (χ : k →+* qbar) {G₀ : Type} [Group G₀] [Fintype G₀]
    (T : Torsor S.C.B G₀) (hT : Reduces 2 T S.F₀),
  ∃ w : Sol C.P.zeroPoint cover → Ink Wc.Var,
    (∀ ξ : qbar →+* PadicAlgCl p, PairPricedAt B cover p₀ hp₀ right χ ξ R₀ η Wc X.base w) ∧
    ∀ a : Sol C.P.zeroPoint cover,
      let M := X.levelAt χ a hc T hT
      Emb.Budget (w a).s.val (K₀ * routeCost (X.route j (fun _ => Equiv.refl Unit)) F M) ∧
      (∀ {e : ℕ} {Y : Type} (i : Fin (e + 1) → J) (shear : Fin (e + 1) → Equiv.Perm Y)
        (γ : (X.route i shear).Markings M Wc), Lit (w a) (X.route i shear) γ) ∧
      (∀ τ : qbar →+* ℂ, (w a).s (Emb.ofCompleted none τ) ≤ D₀) ∧
      ∀ (f₀ : Lift k (arcCentre B cover p₀ hp₀ χ a) (some : vars → Option vars)) (o : Emb qbar),
        (f₀.feasible Wc π).lowest o ≤ R ∧
          (o.base = some ⟨p, Fact.out⟩ →
            (f₀.feasible Wc π).lowest o + (w a).s o ≤ t * log p)

set_option maxHeartbeats 600000 in
/-- Fix the price at the separation radius or closer, and the simultaneous
depth and time scale, before choosing an event or a marking level. -/
theorem pair_priced_at (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale)
    {d : ℕ} (j : Fin (d + 1) → J) (hj : Function.Surjective j)
    (hc : S.c ∈ S.C.holes) (hp : p ≠ 2) {ρ : ℝ} (hρ : ρ < 1)
    (hgen : Algebra.adjoin k (Set.range u) = ⊤) {δ : ℝ} (hδ : 0 < δ) :
    let ε := (ν.uniform_eq hgen ℂ_[p]).choose
    let η := min δ ε
    0 < η ∧ η ≤ ε ∧
    ∃ (K₀ : ℝ) (F : Finset S.A) (D₀ R R₀ : ℝ) (t₀ : ℕ),
      1 ≤ K₀ ∧ 0 ≤ D₀ ∧ 0 ≤ R ∧ 0 ≤ R₀ ∧
      ∀ t ≥ t₀, exp (-(t * log p)) * (1 - ρ)⁻¹ ≤ exp (-R₀) / 2 ∧
        PairPrices X B right het j hc η K₀ F D₀ R R₀ t := by
  intro ε η
  have hη : 0 < η := lt_min hδ (ν.uniform_eq hgen ℂ_[p]).choose_spec.1
  refine ⟨hη, min_le_right _ _, ?_⟩
  let := Pullback.coordinates (k := k) B.plus.toRingHom cover args
  have := C.P.etale Bᵣ.ring
  have := C.P.finite Bᵣ.ring
  have := Pullback.cover_etale B.plus.toRingHom cover args het
  have : Module.Free (Localization.Away Bᵣ.chart.h) Bᵣ.ring := Bᵣ.M.free
  have := Sol.finite (A := Bᵣ.ring) Bᵣ.chart.centre.toRingHom
  have : Finite (Sol (p₀).toRingHom cover) := Finite.of_equiv _ (C.P.fibreEquiv Bᵣ.ring).symm
  obtain ⟨-, -, ha⟩ := X.arc_scale j hj hc B.plus.toRingHom args het B.atOrigin hp₀
    (p := ⟨p, Fact.out⟩) hp hρ
  obtain ⟨K₀, F, D₀, R, r, R₀, t₀, hK, hD, hR, hr, hR₀, ht⟩ := ha.separate hρ
    (fun i => algebraMap B.A ringC (B.left (u i)))
    (Pullback.fromCover B.plus.toRingHom cover ∘ Receiver.indicator p₀) hη
  refine ⟨K₀, F, D₀, R, R₀, t₀, hK, hD, hR, hR₀, fun t ht₀ => ⟨(ht t ht₀).1, ?_⟩⟩
  intro χ G₀ _ _ T hT
  choose w hw using fun a => (ht t ht₀).2 χ a T hT
  refine ⟨w, fun ξ => ⟨r, hr, fun a => ?_⟩, fun a => ?_⟩
  · have h := (hw a).2.2.2
    refine ⟨?_, fun l => ?_⟩
    · let q := χ.comp
        ((Pullback.fibre B.plus.toRingHom (E := cover) B.atOrigin hp₀).symm a).toRingHom
      let l₀ := Classical.choice (Receiver.exists_lift (k := k) q (some : vars → Option vars))
      exact (h l₀).2.2.elim fun _ h₀ => h₀.elim fun _ h₁ => ((h₁ (localPlace ξ)).2.2.2 rfl).1
    · exact ⟨(h l).1, (h l).2.1, (h l).2.2.elim fun U₀ h₀ => h₀.elim fun V₀ h₁ =>
        ⟨U₀, V₀, (h₁ (localPlace ξ)).2.1, (h₁ (localPlace ξ)).2.2.1⟩⟩
  · refine ⟨(hw a).1, (hw a).2.1, (hw a).2.2.1, fun l o => ?_⟩
    exact ((hw a).2.2.2 l).2.2.elim fun _ h₀ => h₀.elim fun _ h₁ =>
      ⟨(h₁ o).1, fun ho => ((h₁ o).2.2.2 ho).2⟩

/-- On the original right chart the very same inks give `PairPriced` at all
places above the receiver prime, with the price radius of `actual_pairing`. -/
theorem pair_priced {d : ℕ} (j : Fin (d + 1) → J) (hj : Function.Surjective j)
    (hc : S.c ∈ S.C.holes) (hp : p ≠ 2) {ρ : ℝ} (hρ : ρ < 1)
    (hgen : Algebra.adjoin k (Set.range u) = ⊤) {δ : ℝ} (hδ : 0 < δ) :
    let ε := (ν.uniform_eq hgen ℂ_[p]).choose
    let η := min δ ε
    0 < η ∧ η ≤ ε ∧
    ∃ (K₀ : ℝ) (F : Finset S.A) (D₀ R R₀ : ℝ) (t₀ : ℕ),
      1 ≤ K₀ ∧ 0 ≤ D₀ ∧ 0 ≤ R ∧ 0 ≤ R₀ ∧
      ∀ t ≥ t₀, exp (-(t * log p)) * (1 - ρ)⁻¹ ≤ exp (-R₀) / 2 ∧
        PairPrices X B (B.right ∘ ν.coord) B.etale j hc η K₀ F D₀ R R₀ t :=
  pair_priced_at X B (B.right ∘ ν.coord) B.etale j hj hc hp hρ hgen hδ

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
