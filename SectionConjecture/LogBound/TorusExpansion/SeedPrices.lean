import SectionConjecture.LogBound.TorusExpansion.SeedPairs
import SectionConjecture.LogBound.TorusExpansion.PairPrice

/-!
# The priced and lit ink of every seed at the common root order

Doubt 4b (#3672), trmark 119–151, trperiod 982–1013 and Proof-MarkedFibres, “Equality of germs
and weights”, for seed systems of any rank. `seed_inks` reads the ink of each seed from
`OrderedPairPrices` (#4410) for the spread of that seed at its bottom level, at the level torsor
of the seed and the common root order `e`: one ink per arc lift, priced at the receiver place and
lit on every route of the seed in the route chart `withOrder e`. The seeds may have their own
price radii; all of them hold at a common radius `R₀` above them (`pairPriced_mono`). This is the
hypothesis `hink` of `seed_levels`. By `seed_prices`, one radius `R₁` chosen before any level,
event or embedding bounds the radii of all seeds. So `seed_levels … (seed_inks …)` gives `hL`,
`haux` and `hlit` of `seedSuccessAt` for all seeds with one outer pairing. For the common order
`e := (lines.family F).orderUpTo top`, the divisibility `e ∣ C₀ * 2 ^ a` with
`C₀ := SeedFrames.bottomProduct F 1` is `SeedFamily.orderUpTo_dvd_two_pow`; `vertex_enum`
enumerates the vertices of a seed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux
open MovingGates MarkedCharts Specialize LocalSplitting
open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback
open Real (exp log)
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ ρ τ : Type} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R : ℕ}

variable {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed}
variable {l : o.Charts f.π.toProjector}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}
  {s : l.Multiple} {d : LocalData A₀ z I s} {c₀ : ℕ}

attribute [local instance] PairPatch.ring PairPatch.alg

open TraceCharts LevelTorsors

variable [IsAlgClosed k]
  {nᵣ N : ℕ} {Vᵣ : Universal (target f.π.toProjector) nᵣ} {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ Lᵣ}
  {Sd : Type} {Jᵣ Iᵣ Hᵣ : Sd → Type} {D : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ι : Type} {zᵣ : ι → l.T.R}
  {C : (Centre.Paths.jointPaths D).OnCover sᵣ zᵣ σᵣ}
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  (lines : SeedLines C) [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]

variable {B : PairPatch l.T C.P.d (u ∘ ν.index) ν.coord} {right : ν.J → B.A}
  {Y : Interpolation A c₀ d} {n : ℕ} {v : l.T.R →ₐ[k] k} {χ : k →+* qbar}
  {ξ : qbar →+* PadicAlgCl p} {h : ℝ}
  {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
  {hE : ∀ x, Q.ground.φ x ∈ E₀} {eJ : J → ℕ+} {eL : L → ℕ+} {t : J} {err : ν.J ↪ J}
  {Δ : ν.J → L} {hd : ∀ i, Δ i ∈ b'.free} {E₁ : IntermediateField ℚ qbar}
  {z' : J → ℂ_[p]} {hdv : IsUnit (v C.P.d)}

local notation "cover" => C.P.Cover Bᵣ.ring
local notation "p₀" => Fractions.lift C.P.d l.T.origin (isUnit_iff_ne_zero.mpr C.P.regular)
local notation "hp₀" => OverSpread.pair_zero (C := C) B
local notation "arcSol" => Sol C.P.zeroPoint cover
local notation "commonSol" => Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) cover

local notation "ringC" => Pullback.Cover B.plus.toRingHom cover
local notation "inc" => algebraMap B.A ringC
local notation "vars" => ν.J ⊕ ν.J
local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) right


section Prices

variable (F : ∀ t, SeedFrames (lines.line t).cage.W) (levels : Sd → ℕ) (e : ℕ+)
  (he : ∀ t, Nat.card (GL (F t).I (ZMod (2 ^ levels t))) ∣ e.val)
  (b₀ : Sd → ℕ) (h₀ : ∀ t, 1 ≤ b₀ t) (hb : ∀ t, b₀ t ≤ levels t)

local notation "Useed" t' => SeedLine.seedCoords (lines.line t') (F t') (b₀ t')
local notation "Xseed" t' => SeedLine.spread (lines.line t') (SeedFrames.level (F t') (b₀ t'))

omit [Finite σ] [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)] in
/-- **The ink of every seed.** Suppose that for each seed `t'` the spread of the seed at its
bottom level `b₀ t'` has the ordered prices of #4410 at the radii `R t' ≤ R₀` and `η`, for the
odd bound `C₀`. Let the common root order `e` divide `C₀ * 2 ^ a` for some `a`. Then at every
receiver place each seed has an ink priced at `R₀`, `η` on its chart and lit on every route of the
seed in the route chart with the order `e`, at its level torsor `(F t').level (levels t')`. -/
theorem seed_inks (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale) {R₀ η : ℝ}
    {C₀ : ℕ}
    (hO : ∀ t', ∃ (d : ℕ) (js : Fin (d + 1) → Jᵣ t') (K₀ : ℝ)
      (Fs : Finset ((lines.line t').M.D.bottom (lines.line t').M.line (lines.line t').M.cusp
        ((F t').level (b₀ t'))).A) (D₀ R R' : ℝ)
      (tt : ℕ), R' ≤ R₀ ∧
      OrderedPairPrices (Xseed t') B right het js (lines.line t').cusp_mem η K₀ Fs D₀ R R' tt
        C₀)
    (hd : ∃ a : ℕ, e.val ∣ C₀ * 2 ^ a) (t' : Sd) :
    ∃ ink : arcSol → Ink (Useed t').Var,
      PairPriced B cover p₀ hp₀ right χ ξ R₀ η (Useed t') (lines.coverBase t') ink ∧
      ∀ (a : arcSol) {r : ℕ} {Z : Type} (js : Fin (r + 1) → Jᵣ t')
        (sh : Fin (r + 1) → Equiv.Perm Z)
        (γ : ((Xseed t').route js sh).Markings
          ((((Xseed t').levelAt χ a (lines.line t').cusp_mem ((F t').level (levels t'))
            ((F t').reduces (h₀ t') (hb t'))).withOrder e (he t'))) (Useed t')),
        Lit (ink a) ((Xseed t').route js sh) γ := by
  obtain ⟨d, js, K₀, Fs, D₀, R, R', tt, hR, hP⟩ := hO t'
  obtain ⟨w, hw, ha⟩ := hP χ ((F t').level (levels t')) ((F t').reduces (h₀ t') (hb t')) e
    (he t') hd
  exact ⟨w, pairPriced_mono hR (hw ξ), fun a => (ha a).2.1⟩

omit [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)] [∀ t, Fintype (Jᵣ t)]
  [∀ t, DecidableEq (Jᵣ t)] in
/-- **One price radius for all seeds, before the event.** For each seed, `pair_priced_at_of_dvd`
(#4410) prices the spread of the seed at its bottom level at the radius `η = min δ ε` and a radius
of its own. There are finitely many seeds, so one radius `R₁` bounds them all, before any level,
event or embedding: at every `R₀ ≥ R₁` the hypothesis of `seed_inks` holds. -/
theorem seed_prices [Finite Sd] [Algebra.IsAlgebraic ℚ k]
    (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale) (hp : p ≠ 2) {ρ : ℝ}
    (hρ : ρ < 1) (hgen : Algebra.adjoin k (Set.range u) = ⊤) {δ : ℝ} (hδ : 0 < δ) (C₀ : ℕ)
    (hC : 0 < C₀) {d : Sd → ℕ} (js : ∀ t', Fin (d t' + 1) → Jᵣ t')
    (hjs : ∀ t', Function.Surjective (js t')) :
    ∃ R₁ : ℝ, ∀ R₀ ≥ R₁, ∀ t', ∃ (d : ℕ) (js : Fin (d + 1) → Jᵣ t') (K₀ : ℝ)
      (Fs : Finset ((lines.line t').M.D.bottom (lines.line t').M.line (lines.line t').M.cusp
        ((F t').level (b₀ t'))).A) (D₀ R R' : ℝ) (tt : ℕ), R' ≤ R₀ ∧
      OrderedPairPrices (Xseed t') B right het js (lines.line t').cusp_mem
        (min δ (ν.uniform_eq hgen ℂ_[p]).choose) K₀ Fs D₀ R R' tt C₀ := by
  have h (t' : Sd) := pair_priced_at_of_dvd (Xseed t') B right het (js t') (hjs t')
    (lines.line t').cusp_mem hp hρ hgen hδ C₀ hC
  choose _ _ K₀ Fs D₀ R R' t₀ _ _ _ _ hO using h
  obtain ⟨R₁, hR₁⟩ := Finite.exists_le R'
  exact ⟨R₁, fun R₀ hR₀ t' => ⟨d t', js t', K₀ t', Fs t', D₀ t', R t', R' t', t₀ t',
    (hR₁ t').trans hR₀, (hO t' (t₀ t') le_rfl).2⟩⟩

omit [CharZero k] [Finite σ] [IsAlgClosed k]
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)] in
/-- The vertices of a seed with at least one vertex have a surjective enumeration, as
`pair_priced_at_of_dvd` (and hence `seed_prices`) uses it. -/
theorem vertex_enum (J' : Type) [Fintype J'] [Nonempty J'] :
    ∃ (d : ℕ) (js : Fin (d + 1) → J'), Function.Surjective js :=
  ⟨Fintype.card J' - 1, (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans
    (Fintype.equivFin J').symm, Equiv.surjective _⟩

end Prices

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
