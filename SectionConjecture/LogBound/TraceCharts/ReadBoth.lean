import SectionConjecture.LogBound.TraceCharts.ReadOrigins
import SectionConjecture.LogBound.TraceCharts.ReadInRegion
import SectionConjecture.LogBound.MovingGates.LocalRate

/-!
# The two Taylor comparisons in one continuation region

Trperiod 982–1013 and trmean 190–268, 316–323. Choose one cut before
the region, then one lower height before the marked lists, labels,
and embeddings. At the recovered observation use the same restriction
to the ground field for the arc and common paths. Both readings include
the full displacement at the issued roots.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.Perturbation

open SAV AV Filter Topology Metric Vertical Trace TraceRows InverseChart
open Counterexample.Coordinates Projection.Geometry
open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open MovingGates Radial Ground LocalSplitting Specialize
open scoped Classical

variable {k : Type} [Field k] {p₀ : ℕ} [Fact p₀.Prime] [Algebra k (PadicAlgCl p₀)]
  {G : AbVar k} {P₀ : Projector G p₀} [Algebra P₀.F ℂ] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  (D₀ : Perturbation P₀) (T : OriginChart (target P₀)) {σ : Type} [Finite σ] {u : σ → T.R}
  (ν : Parameters T.origin u)

open LocalSplitting.Receiver Pullback Vertical.Family
attribute [local instance] PairPatch.ring PairPatch.alg

variable (hu : Algebra.adjoin k (Set.range u) = ⊤) {den : T.R}
  (B : PairPatch T den (u ∘ ν.index) ν.coord)
  (v₀ : D₀.W.R →ₐ[k] B.A)
  (hpoint : (target P₀).map v₀ (chartPoint D₀.W) = (target P₀).map B.right (chartPoint T))
  (H₀ : B.RightData) (e₀ : ν.J ≃ Fin P₀.a)
  (he : ∀ i, H₀.args (.inr i) = v₀ (D₀.params (e₀ i)))
  (E₀ : Type) [CommRing E₀] [Algebra (Localization.Away den) E₀]
  [Algebra.Etale (Localization.Away den) E₀]

local notation "ringC" => Cover B.plus.toRingHom E₀
local notation "baseR" => Localization.Away den

open OAI.Analysis.Harmonic PriceRows RowLaws SignedSamples InternalSheets PeriodBoxes
open scoped OAI.Analysis.Harmonic

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {ι : Type} [Fintype ι] (V₀ : ι → Cut P₀.A) (hg : 0 < P₀.a)
  (c₀ : Coordinates P₀.A (2 * P₀.a))

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors D₀.q V₀ hg) c₀)
local notation "π" => fromCover B.plus.toRingHom E₀
local notation "inc" => algebraMap B.A ringC

/-- The lead comparison is simultaneous for all origin lifts. The internal
one applies to every lift of every point over the chosen working region,
on the actual ray used by the negative calculation. -/
def ReadsBoth (p : Nat.Primes) (c N : ℕ) (P₁ b₀ t₀ κ : ℝ) : Prop :=
  let := Pullback.coordinates (k := k) B.plus.toRingHom E₀ H₀.args
  ∀ {J F V D A : Type} [Fintype J] [Field F] [Fintype D] [Fintype A]
    {φ : F →+* qbar} {v : Emb qbar} {b : ℕ} (U : Rule φ v p b)
    {a : ℕ} {H L : ℝ} (w : V → ℕ) (P : Ground.Chart φ V D a H L)
    (y : D → Small φ v U.t b) {d : Axes J} (E : IntermediateField ℚ qbar)
    (hE : ∀ x, φ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+) (t : A) (r : ν.J → A)
    (n : ℕ) (slot : ν.J → V) (δ : ν.J → J) (hd : ∀ i, δ i ∈ d.free),
    0 ≤ L → Fintype.card D ≤ N → L + U.D ≤ P₁ →
  ∀ (S : A ⊕ J → ℝ), (∀ j, b₀ * κ ^ t₀ ≤ S j) →
    let args := Axes.arc U w c P y E eA e t r n slot δ hE hd
    ∃ ρ > 1, ∀ [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp P₀.incl = algebraMap P₀.F ℂ)
      {hk : 2 ≤ κ} {b₁ j h : ℕ} {q₁ : ℝ} {params : RowLaws.Parameters} {I : Type}
      {m : I → MarkedRows hk b₁ j h q₁ (params.ordinary + params.privateDim)}
      {K L₀ : ℝ}, (zone).ContainsBoth K L₀ →
    ∀ (axes : CommonAxes m P₀.a K) (o : axes.slots.Outer b₁)
      (z : UnitAddTorus (Fin P₀.a)) (i : I)
      (ψ : J ↪ (m i).L), (m i).e ∘ ψ = e →
      (∀ j, ψ (δ (e₀.symm j)) = axes.axis i j) →
    ∀ (χ : k →+* qbar), algebraMap k ℂ = o.1.1.comp χ →
    ∀ (g : qbar ≃ₐ[ℚ] qbar) (θ : A ⊕ J → Circle) (E' : IntermediateField ℚ qbar),
      let x := tint (Sum.elim eA e) S θ
      let f := args.transport g.toRingEquiv.toRingHom
      let f' := Axes.common E' e δ hd
      let ob := palette (m i) (axes.slots.recover b₁ (o, i, z))
      let x' := fun j => tint (m i).e (m i).S ob.2 (ψ j)
      (∀ j, (f.val j).support.Finite) ∧ (∀ j, (f'.val j).support.Finite) ∧
      (∃ path : ℂ → Space P₀.a, path 0 = 0 ∧ DifferentiableOn ℂ path (ball 0 ρ) ∧
        Set.MapsTo path (ball 0 ρ) ((zone).domain L₀) ∧ path 1 ∈ (zone).C ∧
        ∀ a : Sol B.atOrigin.toRingHom ringC,
          let q := origin B.plus.toRingHom B.atOrigin χ a
          ∀ l : Receiver.Lift k q (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J)), ∀ᶠ s : ℂ in 𝓝 0,
            (((readPoint l f o.1.1 (s • x)).comp π).comp (algebraMap baseR E₀)).comp
              (algebraMap T.R baseR) =
              chartValue T (pointAt hincl (targetCart P₀) D₀.q.lie (path s))) ∧
      ∀ (q : ringC →+* qbar) (v' : B.A →ₐ[k] ℂ),
        (o.1.1.comp q).comp inc = v'.toRingHom → v'.comp B.right = T.atZero ℂ →
      ∀ (a : Space P₀.a), T.point (v'.comp B.left) = pointAt hincl (targetCart P₀) D₀.q.lie a →
        let path := fun l => a + D₀.q.κ (axes.ray o z i l)
        ∀ ρ' > 1, Set.MapsTo path (ball 0 ρ') ((zone).domain L₀) →
        ∀ l : Receiver.Lift k q (freeze (X := ν.J)), ∀ᶠ s : ℂ in 𝓝 0,
          (((readPoint l f' o.1.1 (s • x')).comp π).comp (algebraMap baseR E₀)).comp
            (algebraMap T.R baseR) =
            chartValue T (pointAt hincl (targetCart P₀) D₀.q.lie (path s))

include he hpoint hu in
set_option maxHeartbeats 400000 in
/-- The lower height may depend on the fixed region, digit bounds and
exponent, and is independent of all the observations of the packet. -/
theorem reads_both :
    ∃ U₀ : Cut P₀.A, ∀ {ι : Type} [Fintype ι] (V₀ : ι → Cut P₀.A) (i₀ : ι),
      (V₀ i₀).locus ≤ U₀.locus →
    ∀ (hg : 0 < P₀.a) (c₀ : Coordinates P₀.A (2 * P₀.a))
      (p : Nat.Primes) (c N : ℕ) (P₁ b₀ t₀ : ℝ), 0 < b₀ → 0 < t₀ →
    ∀ᶠ κ : ℝ in atTop, D₀.ReadsBoth T ν B H₀ e₀ E₀ V₀ hg c₀ p c N P₁ b₀ t₀ κ := by
  obtain ⟨U₀, hu₀⟩ := D₀.read_in_region ν B v₀ hpoint H₀ e₀ he E₀
  refine ⟨U₀, ?_⟩
  intro ι _ V₀ i₀ hi hg c₀ p c N P₁ b₀ t₀ hb ht
  obtain ⟨R, hR⟩ := D₀.read_origins T ν hu B v₀ hpoint H₀ e₀ he E₀
    (((Cut.divisors D₀.q V₀ hg).sections c₀).arc)
  let bound := arcDepth (archRate p c (N + 2 + P₁)) R
  filter_upwards [LocalPrice.below_power 0 (le_max_left 0 bound) hb ht] with κ hκ
  rw [pow_zero, mul_one] at hκ
  intro J F V D A _ _ _ _ φ v b U a H L w P y d E hE eA e t r n slot δ hd hL hN hP S hS args
  have hlog : Real.log (Fintype.card D) ≤ (N : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hN)
  have hh (j) : arcDepth (archRate p c (U.rate D L)) R < S j := by
    refine lt_of_le_of_lt ?_ ((le_max_right 0 bound).trans_lt (hκ.trans_le (hS j)))
    unfold bound arcDepth archRate Rule.rate
    linarith only [hlog, hP]
  obtain ⟨ρ, hρ, h⟩ := hR U w c P y E hE eA e t r n slot δ hd hL S (hh _) (fun _ => hh _)
    (fun _ => hh _)
  refine ⟨ρ, hρ, ?_⟩
  intro _ hincl hk b₁ j h₁ q₁ params I m K L₀ both axes o z i ψ hψ hδ χ hχ g θ E' x f f' ob x'
  obtain ⟨path, hp, hdif, hmap, hend, hf, hread⟩ := h hincl o.1.1 χ hχ g θ
  refine ⟨hf, fun j => finite_power e (δ j),
    ⟨path, hp, hdif, fun _ h' => both.arc (hmap h'), hend, hread⟩, ?_⟩
  intro q v' hv hv' a ha path' ρ' hρ' hpath l
  exact hu₀ hincl V₀ i₀ hi hg c₀ L₀ (F := E') axes o z i ψ hψ δ hd hδ x'
    (fun _ _ => rfl) q v' hv hv' a ha ρ' hρ' hpath l

end SectionConjecture.LogBound.TraceCharts.Perturbation
