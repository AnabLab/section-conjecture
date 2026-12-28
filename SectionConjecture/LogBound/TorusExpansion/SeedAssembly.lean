import SectionConjecture.LogBound.TorusExpansion.SeedPrices
import SectionConjecture.LogBound.TorusExpansion.ReferencePairs

/-!
# The inputs of the per-seed success witness at every receiver event

Doubt 4b (#3672), P3, the assembly. Proof-InternalSpecialization §1, trperiod 982–1013.

`seed_inputs` applies `actual_pairing` and `joint_pairs` at the radii `R₀` and `η ≤ ε` (`ε` the
uniform separation radius of `Parameters.uniform_eq`), given the ordered prices of every seed at a
radius at most `R₀` (as `SeedSite.prices` supplies them). At every receiver event of every packet,
eventually in the stage `i`, the theorem gives the inputs of `seedSuccessAt`/`issuedSuccessAt`
that come from the actual pairing:

* `CommonPointsAt`: the common point `pt` with `hl`, `hr`, `hi`, from the reference of the label
  (`pt o := qb (ref.symm o)`); `ref` is not identified with the event pairing;
* the corrected tuple `z'` with `pow_time` and `pow_error` (time `none`, `θ` the receiver time);
* for each event and fixed axis data, one unit `hdv` and one outer pairing `pair` across all
  seeds and all allowed levels and orders;
* `SeedInputsAt`: for all levels and common root orders given after the pairing, the inks `w`,
  the auxiliary tuples `aux` with `haux`, `hL` and `hlit`, at that order.

The steps are `seed_ref_price` (the price hypothesis of `JointPairs` on one seed chart, at its
bottom level) and `seed_inputs_of_pairs` (the seed inputs from the pairing clause of one event).

The remaining arguments of `seedSuccessAt` are given by definitions: `ℓ₀ := arcLift het φ`,
`ℓ₁ := commonLift het`, `hφ := event_conj`, and `het := H₀.etale` for `right := H₀.r ∘ H₀.coord`.
`B`, `hopen` and `H₀` are those of `Perturbation.exists_data` at `d := C.P.d` (`C.P.regular`).
The theorem holds for every `B` and `H₀`.

**Embedding.** At the event, `ω := w` is the observed embedding, `g` the conjugation of the
packet, and `hω : place ξ = ω.comp g` is the clause `(localPlace ξ).cHom = w.comp g` below.
The raw witness of `ActualPairs` has `ω = w ∘ g` and `χ = g⁻¹ ∘ ext`. `seedSuccessAt` reads
`(rootData …).atPlace ω` at `ω := w`, so its receiver has `σ = w`, as
`FiveData.receiver_at_witness` and the pin of `EventTest.Supplied` need.

**Order of the constants.** The frames `F`, the bottom levels `b₀`, the bound `C₀`, the radius
`R₀` and the prices come first, then the interpolation `Y` with its tail at `R₀`. The event is
eventual in the stage `i`, before the packet `P` and its centres, so its threshold can be put in
the threshold of the plan. The axes are chosen after the event, and the levels and the common root
order after the pairing.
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

variable {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ}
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

variable (B : PairPatch l.T C.P.d (u ∘ ν.index) ν.coord)

local notation "cover" => C.P.Cover Bᵣ.ring
local notation "p₀" => Fractions.lift C.P.d l.T.origin (isUnit_iff_ne_zero.mpr C.P.regular)
local notation "hp₀" => OverSpread.pair_zero (C := C) B
local notation "arcSol" => Sol C.P.zeroPoint cover
local notation "ringC" => Pullback.Cover B.plus.toRingHom cover
local notation "inc" => algebraMap B.A ringC

section Inputs

omit [CharZero k] [Finite σ] [IsAlgClosed k] [Module.Finite (Localization.Away C.P.d) cover] in
/-- **The common point of a label.** A point `pt o` of the pair cover for every common lift `o`
at the centre `v`, read through `χ`: its left restriction is `χ ∘ v`, its right restriction is
`χ ∘ origin`, and on the cover it is `χ ∘ o`. These are `pt`, `hl`, `hr`, `hi` of
`seedSuccessAt`. From the reference of `JointPairs` take `pt o := qb (ref.symm o)`. -/
def CommonPointsAt (v : l.T.R →ₐ[k] k) (χ : k →+* qbar) (hdv : IsUnit (v C.P.d)) : Prop :=
  ∃ pt : Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) cover → ringC →+* qbar,
    (∀ o, (pt o).comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom) ∧
    (∀ o, (pt o).comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom) ∧
    ∀ o, (pt o).comp (fromCover B.plus.toRingHom cover) = χ.comp o.toRingHom

omit [Finite σ] [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)] in
/-- **The reference price.** For one seed `t'` of a request, the ordered prices of the seed at a
radius at most `R₀` give, at every `χ`, one ink priced at `R₀`, `η` at every place `ξ`. This is
the price hypothesis of `JointPairs` on the chart of the seed. -/
theorem seed_ref_price {right : ν.J → B.A}
    (het : (MvPolynomial.aeval (R := k) (Sum.elim (B.left ∘ u ∘ ν.index) right)).toRingHom.Etale)
    {R₀ η : ℝ} {C₀ : ℕ} (F : ∀ t, SeedFrames (lines.line t).cage.W) (levels : Sd → ℕ) (e : ℕ+)
    (he : ∀ t, Nat.card (GL (F t).I (ZMod (2 ^ levels t))) ∣ e.val)
    (b₀ : Sd → ℕ) (h₀ : ∀ t, 1 ≤ b₀ t) (hb : ∀ t, b₀ t ≤ levels t)
    (hO : ∀ t', ∃ (d : ℕ) (js : Fin (d + 1) → Jᵣ t') (K₀ : ℝ)
      (Fs : Finset ((lines.line t').M.D.bottom (lines.line t').M.line (lines.line t').M.cusp
        ((F t').level (b₀ t'))).A) (D₀ R R' : ℝ) (tt : ℕ), R' ≤ R₀ ∧
      OrderedPairPrices (SeedLine.spread (lines.line t') (SeedFrames.level (F t') (b₀ t'))) B
        right het js (lines.line t').cusp_mem η K₀ Fs D₀ R R' tt C₀)
    (hd : ∃ a : ℕ, e.val ∣ C₀ * 2 ^ a) (t' : Sd) (χ : k →+* qbar) :
    ∃ w : arcSol → Ink (SeedLine.seedCoords (lines.line t') (F t') (b₀ t')).Var,
      ∀ ξ, PairPriced B cover p₀ hp₀ right χ ξ R₀ η
        (SeedLine.seedCoords (lines.line t') (F t') (b₀ t')) (lines.coverBase t') w := by
  obtain ⟨d, js, K₀, Fs, D₀, R, R', tt, hR, hP⟩ := hO t'
  obtain ⟨w, hw, -⟩ := hP χ ((F t').level (levels t')) ((F t').reduces (h₀ t') (hb t')) e
    (he t') hd
  exact ⟨w, fun ξ => pairPriced_mono hR (hw ξ)⟩

variable (F : ∀ t, SeedFrames (lines.line t).cage.W) (levels : Sd → ℕ) (e : ℕ+)
  (he : ∀ t, Nat.card (GL (F t).I (ZMod (2 ^ levels t))) ∣ e.val)
  (b₀ : Sd → ℕ) (h₀ : ∀ t, 1 ≤ b₀ t) (hb : ∀ t, b₀ t ≤ levels t)

local notation "Useed" t' => SeedLine.seedCoords (lines.line t') (F t') (b₀ t')
local notation "Xseed" t' => SeedLine.spread (lines.line t') (SeedFrames.level (F t') (b₀ t'))

omit [Module.Finite (Localization.Away C.P.d) cover] in
/-- **The seed inputs of one request at one event.** For the frames `F`, levels `levels`, bottom
levels `b₀` and common root order `e` of one request, and one outer pairing `pair`: an ink
`w t' a` and a nonzero auxiliary tuple `aux t'` for every seed, with the base inputs `LevelsAt`
at every arc lift (`hL`), lit on every route of the seed in the route chart with the order `e`
(`hlit`). These are `w`, `aux`, `haux`, `hL`, `hlit` of `seedSuccessAt`. -/
def SeedInputsAt (right : ν.J → B.A) (Y : Interpolation A c₀ d) (n : ℕ)
    (v : l.T.R →ₐ[k] k) (χ : k →+* qbar) (ξ : qbar →+* PadicAlgCl p) (h : ℝ)
    {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
    (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+) (eL : L → ℕ+) (t : J) (err : ν.J ↪ J)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar) (z' : J → ℂ_[p])
    (hdv : IsUnit (v C.P.d))
    (pair : arcSol ≃ Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) cover) : Prop :=
  ∃ (w : ∀ t', arcSol → Ink (Useed t').Var) (aux : Sd → L → ℂ_[p]),
    (∀ t' y, aux t' y ≠ 0) ∧
    (∀ t' a, LevelsAt B cover p₀ hp₀ right Y n v χ ξ h (Useed t') (lines.coverBase t') hE
      eJ eL t err Δ hd E₁ z' (w t' a) (aux t') hdv pair a) ∧
    ∀ (t' : Sd) (a : arcSol) {r : ℕ} {Z : Type} (js : Fin (r + 1) → Jᵣ t')
      (sh : Fin (r + 1) → Equiv.Perm Z)
      (γ : ((Xseed t').route js sh).Markings
        ((((Xseed t').levelAt χ a (lines.line t').cusp_mem ((F t').level (levels t'))
          ((F t').reduces (h₀ t') (hb t'))).withOrder e (he t'))) (Useed t')),
      Lit (w t' a) ((Xseed t').route js sh) γ

omit [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)] in
set_option maxHeartbeats 400000 in
/-- **The seed inputs from the pairing clause of an event.** The clause of `JointPairs` at one
event (one `hdv`, one `pair`, and the base inputs for every chart vanishing at the cusp and every
priced ink), with the ordered prices of every seed at radii at most `R₀`, gives the seed inputs
of the request (`seed_inks`, then the clause at each seed chart). -/
theorem seed_inputs_of_pairs {right : ν.J → B.A}
    (het : (MvPolynomial.aeval (R := k) (Sum.elim (B.left ∘ u ∘ ν.index) right)).toRingHom.Etale)
    {R₀ η : ℝ} {C₀ : ℕ}
    (hO : ∀ t', ∃ (d : ℕ) (js : Fin (d + 1) → Jᵣ t') (K₀ : ℝ)
      (Fs : Finset ((lines.line t').M.D.bottom (lines.line t').M.line (lines.line t').M.cusp
        ((F t').level (b₀ t'))).A) (D₀ R R' : ℝ) (tt : ℕ), R' ≤ R₀ ∧
      OrderedPairPrices (Xseed t') B right het js (lines.line t').cusp_mem η K₀ Fs D₀ R R' tt C₀)
    (hdvd : ∃ a : ℕ, e.val ∣ C₀ * 2 ^ a) {Y : Interpolation A c₀ d} {n : ℕ}
    {v : l.T.R →ₐ[k] k} {χ : k →+* qbar} {ξ : qbar →+* PadicAlgCl p} {h : ℝ}
    {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
    {hE : ∀ x, Q.ground.φ x ∈ E₀} {eJ : J → ℕ+} {eL : L → ℕ+} {t : J} {err : ν.J ↪ J}
    {Δ : ν.J → L} {hd : ∀ i, Δ i ∈ b'.free} {E₁ : IntermediateField ℚ qbar} {z' : J → ℂ_[p]}
    {hdv : IsUnit (v C.P.d)}
    {pair : arcSol ≃ Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) cover}
    (hP : ∀ {S' : Bottom} (U : Coords S') (ι : S'.A →+* cover), ι (U.u 0) = 0 →
      ∀ ink : arcSol → Ink U.Var, PairPriced B cover p₀ hp₀ right χ ξ R₀ η U ι ink →
      ∃ b : L → ℂ_[p], (∀ y, b y ≠ 0) ∧
      ∀ x, LevelsAt B cover p₀ hp₀ right Y n v χ ξ h U ι hE eJ eL t err Δ hd E₁ z'
        (ink x) b hdv pair x) :
    SeedInputsAt lines B F levels e he b₀ h₀ hb right Y n v χ ξ h hE eJ eL t err Δ hd E₁ z' hdv
      pair := by
  choose w hw using seed_inks (χ := χ) (ξ := ξ) lines F levels e he b₀ h₀ hb het hO hdvd
  choose aux haux hL using fun t' => hP (SeedLine.seedCoords (lines.line t') (F t') (b₀ t'))
    (lines.coverBase t') (seed_base_sigma lines F t' (b₀ t')) (w t') (hw t').1
  exact ⟨w, aux, haux, hL, fun t' => (hw t').2⟩

end Inputs

open PeriodBounds.ExactCosts MarkedDraws MarkedCentres MarkedTransfer MarkedAgreement
open Marking AffinePackets Fibres AffinePackets.Graph.Extensions
attribute [local instance] Packet.ground Packet.tower

variable {E : IntermediateField f.π.F ℂ_[p]} {Dg : s.Ring c}
  {W : Set (Dg.S → ℂ_[p])}
  {Zp : MarkedJets.Preparation T z} {H : Dg.ListOnOpen z Zp.rate Zp.field Zp.exponent}

omit [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)] in
set_option maxHeartbeats 400000 in
/-- **Doubt 4b, P3: the per-seed inputs at every receiver event.** Take the hypotheses of
`actual_pairing` at the radii `R₀` and `η ≤ ε` (`ε` the uniform separation radius), with the
interpolation `Y` and its tail at `R₀`. Fix the seed frames `F`, the bottom levels `b₀` and the odd
bound `C₀`, divisible by the order of every bottom group, and let every seed have its ordered
prices at a radius at most `R₀` (`SeedSite.prices` gives them at `R₀` itself, with `b₀ = 1`,
`η = min z.δ ε` and `C₀ = bottomProduct F 1`).

Then, eventually in the stage `i`, for every packet and every choice of centres, there is one
conjugation `g`. At every label there is a common point (`CommonPointsAt`, from the reference). At
every receiver event `(a, μ, w)` there are a place `ξ` with `(localPlace ξ).cHom = w.comp g` (this
is `hω` of `seedSuccessAt` at `ω := w`) and a representative `j` with the clauses of
`ActualPairs`. For any axes chosen afterwards there are one corrected tuple `z'` (time root and
error roots: `pow_time`, `pow_error`), one unit `hdv` and one outer pairing `pair`. With this same
pairing, every choice of levels `levels ≥ b₀` and common root order `e` (a multiple of the orders
at `levels`, dividing `C₀ * 2 ^ a`) has its seed inputs (`SeedInputsAt`). The levels and the
order come after the pairing, so the issued values of the event, which may depend on the stage,
the packet and the request, can be used.

`B`, `hopen` and `H₀` come from `Perturbation.exists_data` at `d := C.P.d`. -/
theorem seed_inputs [Fintype σ] [Fintype ρ] [Nonempty Sd]
    [Module.Free (Localization.Away C.P.d) cover] [Nontrivial cover] [Algebra.IsAlgebraic ℚ k]
    (Y : Interpolation A c₀ d) (st : Stages f C₁) {R₀ ε δ η : ℝ} (hε : ε < 1)
    (hγ : ε < st.window.γ / 8) (hR : 0 < R) (hu : ∀ a, u a ∈ B₀.s) {κ : ℝ} (hκ : 0 < κ)
    (hden : ∀ y : B₀.Point, κ ≤ ‖MvPolynomial.aeval (y.val ∘ u) T.law.den‖)
    (htail : ∀ᶠ h : ℝ in atTop, ∀ n, Y.CorrectsAt n R₀ h ε δ)
    (X : Plan s c Zp) (hi : X.Included E) (hg : W ⊆ X.guard Dg)
    (hF : TorusCharts.Contains E Q.ground.F) (H₀ : B.RightData) (hc : A.Centered)
    (hgen : Algebra.adjoin k (Set.range u) = ⊤) (hr : B₀.r ≤ (ν.uniform_eq hgen ℂ_[p]).choose)
    (hη : η ≤ (ν.uniform_eq hgen ℂ_[p]).choose)
    (F : ∀ t, SeedFrames (lines.line t).cage.W) (b₀ : Sd → ℕ) (h₀ : ∀ t, 1 ≤ b₀ t) {C₀ : ℕ}
    (hC : 0 < C₀) (hC₀ : ∀ t, Nat.card (GL (F t).I (ZMod (2 ^ b₀ t))) ∣ C₀)
    (hO : ∀ t', ∃ (d : ℕ) (js : Fin (d + 1) → Jᵣ t') (K₀ : ℝ)
      (Fs : Finset ((lines.line t').M.D.bottom (lines.line t').M.line (lines.line t').M.cusp
        ((F t').level (b₀ t'))).A) (D₀ R R' : ℝ) (tt : ℕ), R' ≤ R₀ ∧
      OrderedPairPrices (SeedLine.spread (lines.line t') (SeedFrames.level (F t') (b₀ t'))) B
        (H₀.r ∘ H₀.coord) H₀.etale js (lines.line t').cusp_mem η K₀ Fs D₀ R R' tt C₀) :
    ∀ᶠ i in atTop, ∀ {t q : ℕ} (P : Packet st E Dg B₀ W t i q)
      (Ce : ∀ a : P.Label, Centre P a H),
    ∃ g : qbar ≃ₐ[ℚ] qbar, (∀ a x, g (Q.ground.φ x) = (Ce a).ext.toQ x.val) ∧
    (∀ a, ∃ hdv : IsUnit ((Ce a).g.q (st.level i) C.P.d),
      CommonPointsAt B ((Ce a).g.q (st.level i))
        (g.symm.toRingEquiv.toRingHom.comp (Ce a).ext.toQ) hdv) ∧
    ∀ a (μ : Fin (2 * f.π.a) → ℤ) (w : qbar →+* ℂ_[p]),
      w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a μ →
      ∃ (ξ : qbar →+* PadicAlgCl p) (j : P.point.C.sample.R.reps),
        (localPlace ξ).cHom = w.comp g.toRingEquiv.toRingHom ∧ Actual P a μ w j ∧
        (w.comp (Ce a).ext.toQ) ∘ MarkedJets.entries (Ce a).g (st.level i) =
          localEntries P u z j ∧
        (∀ e' : Slots σ ρ f.π.a,
          ‖localEntries P u z j e' - Y.truncAt (st.level i) (st.round.k i) (.inl e')‖ ≤
            exp (-((st.round.k i : ℝ) ^ (1 + ε)))) ∧
        let χ := g.symm.toRingEquiv.toRingHom.comp (Ce a).ext.toQ
        let v := (Ce a).g.q (st.level i)
        let ω := (localPlace ξ).cHom
        (∀ e' : σ, ω (χ (v (u e'))) = (P.point.middle j).val (u e')) ∧
        ∀ {L : Type} [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
          (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : Option (Slots σ ρ f.π.a) → ℕ+) (eL : L → ℕ+)
          (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar),
          ∃ z' : Option (Slots σ ρ f.π.a) → ℂ_[p],
            z' none ^ (eJ none : ℕ) = algebraMap k ℂ_[p] Q.rule.t.val ∧
            (∀ e', z' (some e') ^ (eJ (some e') : ℕ) =
              localEntries P u z j e' - Y.truncAt (st.level i) (st.round.k i) (.inl e')) ∧
            Corrected ⟨p, Fact.out⟩ c₀ ⌊(st.round.k i : ℝ) ^ 2⌋₊ R₀ (st.round.k i) δ
              (ω.comp Q.ground.φ) (Y.arc (st.level i) ∘ fun j => .inl (.inl (ν.index j)))
              none (designated ν) eJ (algebraMap k ℂ_[p] Q.rule.t.val)
              (fun i => ω (χ (v (u (ν.index i))))) z' ∧
            ∃ (hdv : IsUnit (v C.P.d))
              (pair : arcSol ≃ Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) cover),
              ∀ (levels : Sd → ℕ) (e : ℕ+)
                (he : ∀ t, Nat.card (GL (F t).I (ZMod (2 ^ levels t))) ∣ e.val)
                (hb : ∀ t, b₀ t ≤ levels t), (∃ a : ℕ, e.val ∣ C₀ * 2 ^ a) →
                SeedInputsAt lines B F levels e he b₀ h₀ hb (H₀.r ∘ H₀.coord) Y (st.level i) v χ
                  ξ (st.round.k i) hE eJ eL none (designated ν) Δ hd E₁ z' hdv pair := by
  have hAP := actual_pairing (E := E) (D := Dg) (W := W) (H := H) B cover p₀ hp₀ Y st
    (R₀ := R₀) (η := η) hε hγ hR hu hκ hden htail X hi hg hF H₀ hc hgen hr hη
  have hJ := joint_pairs (E := E) (D := Dg) (W := W) (H := H) B cover p₀ hp₀ Y st H₀ R₀ ε δ η
    hAP (SeedLine.seedCoords (lines.line (Classical.arbitrary Sd)) (F (Classical.arbitrary Sd))
      (b₀ (Classical.arbitrary Sd)))
    (lines.coverBase (Classical.arbitrary Sd)) (seed_base_sigma lines F _ _)
    (seed_ref_price lines B H₀.etale F b₀ ⟨C₀, hC⟩ hC₀ b₀ h₀ (fun _ => le_rfl) hO
      ⟨0, dvd_mul_right _ _⟩ (Classical.arbitrary Sd))
  filter_upwards [hJ] with i hi
  intro t q P Ce
  refine (hi P Ce).elim fun g hg => ⟨g, hg.1, fun a => ?_, fun a μ w hw => ?_⟩
  · refine (hg.2.1 a).elim fun hdv h => h.elim fun ref h => h.elim fun qb hq => ?_
    exact ⟨hdv, fun o => qb (ref.symm o), fun o => hq.1 _, fun o => hq.2.1 _,
      ref_point ref qb hq.2.2⟩
  · refine (hg.2.2 a μ w hw).elim fun ξ h => h.elim fun j hj => ?_
    refine ⟨ξ, j, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1,
      fun {L} _ {b'} {E₀} hE eJ eL Δ hd E₁ => ?_⟩
    refine (hj.2.2.2.2.2 hE eJ eL Δ hd E₁).elim fun z' hz => ?_
    refine hz.2.2.2.elim fun hdv h => h.elim fun pair hP =>
      ⟨z', hz.1, hz.2.1, hz.2.2.1, hdv, pair, fun levels e he hb hdvd => ?_⟩
    exact seed_inputs_of_pairs lines B F levels e he b₀ h₀ hb H₀.etale hO hdvd hP

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
