import SectionConjecture.LogBound.TorusExpansion.ArcCutoff

/-!
# Arc convergence at the common seed order

Use the ink belonging to the chosen multiple of the seed group order.
The estimate holds at every extension of the observed place, so the
same ink controls the specified Taylor lift and the issued markings.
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
  {C : D.OnCover s z σᵣ} {S : Bottom} {Wc : Coords S} (X : OverSpread S Wc C)
  (B : PairPatch l.T C.P.d (u ∘ ν.index) ν.coord)

local notation "cover" => C.P.Cover Bᵣ.ring
local notation "p₀" => Fractions.lift C.P.d l.T.origin (isUnit_iff_ne_zero.mpr C.P.regular)
local notation "hp₀" => OverSpread.pair_zero (C := C) B
local notation "ringC" => Pullback.Cover B.plus.toRingHom cover

variable (right : ν.J → B.A)

local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) right
local notation "vars" => ν.J ⊕ ν.J

open VolumeComparison Puiseux

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [Finite σ] in
set_option maxHeartbeats 400000 in
/-- Use the uniform pair estimate at the embedding of the actual packet
and at the common order of the issued seed covers. -/
theorem OrderedPairPrices.arc_marks
    {het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale}
    {d : ℕ} {j : Fin (d + 1) → J} {hc : S.c ∈ S.C.holes}
    {η K₀ D₀ R R₀ : ℝ} {F : Finset S.A} {t C₀ : ℕ}
    (h : OrderedPairPrices X B right het j hc η K₀ F D₀ R R₀ t C₀)
    (χ : k →+* qbar) (ξ₀ : qbar →+* PadicAlgCl p)
    {G₀ : Type} [Group G₀] [Fintype G₀] (T : Torsor S.C.B G₀) (hT : Reduces 2 T S.F₀)
    (ord : ℕ+) (he : Nat.card G₀ ∣ ord.val) (hd : ∃ a : ℕ, ord.val ∣ C₀ * 2 ^ a)
    (a : Sol C.P.zeroPoint cover)
    (l₀ : letI := coverAlgebra B cover right;
          Lift k (arcCentre B cover p₀ hp₀ χ a) (some : vars → Option vars))
    {A Z : Type} [Fintype A] [Fintype Z] {E : IntermediateField ℚ qbar}
    {d₁ : Axes Z} {input : Axes.Inputs (d₁.right A) E vars}
    {ω : qbar →+* ℂ_[p]} {z₁ : Z → ℂ_[p]} {a₀ : A → ℂ_[p]} {e : Z → ℕ+} {r : Z → ℝ}
    (hσ : e d₁.sigma = 1) (hκ : e d₁.cusp = ord)
    (hz : ∀ j, ‖z₁ j‖ = rad e r j)
    (hs : R₀ ≤ r d₁.sigma) (ht : R₀ ≤ r d₁.cusp)
    (hw : Within (Emb.ofCompleted (some ⟨p, Fact.out⟩) ω) (Sum.elim a₀ z₁) input R₀) :
    letI := coverAlgebra B cover right
    let π := bottomMap B cover X.base
    ∀ {q : ℕ} {Y : Type} (i : Fin (q + 1) → J) (sh : Fin (q + 1) → Equiv.Perm Y)
      (γ : (X.route i sh).Markings ((X.levelAt χ a hc T hT).withOrder ord he) Wc),
      ∀ s y, RunConv (input.plug (l₀.increments Wc π)) ω (Sum.elim a₀ z₁) ((γ s).1 y) := by
  let := coverAlgebra B cover right
  have := C.P.etale Bᵣ.ring
  have := Pullback.cover_etale B.plus.toRingHom cover args het
  have := C.P.finite Bᵣ.ring
  let π := bottomMap B cover X.base
  obtain ⟨ξ, hξ⟩ := lift_reading ξ₀ ω
  have hplace : Emb.ofCompleted (some ⟨p, Fact.out⟩) ω = localPlace ξ := by
    rw [← hξ]
    exact Emb.ofCompleted_cHom (localPlace ξ)
  obtain ⟨w, hw₀, hw₁⟩ := h χ T hT ord he hd
  obtain ⟨D, _, hD⟩ := hw₀ ξ
  obtain ⟨hc', h₀⟩ := hD a
  obtain ⟨_, _, B₀, _, _, hchart⟩ := h₀ l₀
  have hf : B₀.slope (localPlace ξ) ∈ (l₀.increments Wc π).costs
      (Emb.ofCompleted (some ⟨p, Fact.out⟩) ω) := by
    rw [hplace]
    exact ⟨B₀.slope.nonneg _, B₀.increments_bound Wc l₀ π _⟩
  have hD' : (w a).s (Emb.ofCompleted (some ⟨p, Fact.out⟩) ω) < D := by
    rw [hplace]
    exact hc'
  refine fun {q Y} i sh γ => ?_
  exact arc_on_receiver (M := (X.levelAt χ a hc T hT).withOrder ord he)
    (p := ⟨p, Fact.out⟩) (ω := ω) (z := z₁) (a₀ := a₀)
    hσ hκ hz hs ht hw hchart hD' (l₀.increments Wc π) hf
    ((hw₁ a).2.1 i sh γ)

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
