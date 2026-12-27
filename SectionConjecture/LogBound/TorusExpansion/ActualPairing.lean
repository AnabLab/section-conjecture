import SectionConjecture.LogBound.TorusExpansion.ActualCorrections
import SectionConjecture.LogBound.TorusExpansion.OrdinaryRecord

/-!
# Doubt 4b: one assignment of roots for the whole receiver row

Register #3672, doubt 4b. Proof-MarkedFibres, "Equality of germs and weights",
Proof-InternalSpecialization §1, trperiod 935–943 and 982–1013.

Fix a receiver event of the packet. Take one representative `j` of the record, and the
conjugation `g` and place `ξ` of `actual_base`. At `j` every ordinary slot has its actual
correction (`actual_corrections`). Give the time and **every** ordinary slot an axis of its own:
`J = Option (Slots σ ρ a)`, with the time at `none`. The designated slots of the inverse chart are
the restriction `designated ν` of these axes. Prefill each axis of a non-designated slot with a
root of its actual correction, and run `compare_divisions_at`. Its returned tuple `z'`
is the one assignment of the receiver (`actual_pairing`):

* the time root is a root of the receiver time;
* on every ordinary slot, the root is a root of the actual correction at `j`, and the actual
  correction is at most `exp (-k ^ (1 + ε))`;
* on the designated slots, `z'` is the corrected tuple of the inverse chart, and under the price
  conditions it pairs the full fibres, with equal arc and common readings (`Pairs`).

The price conditions stay hypotheses, read at the centre of the event. The separation of the
designated coordinates near the origin is `ordinary_eq`, once the disk and the price radius are
inside the uniform radius of `Parameters.uniform_eq`. `Axes.arc` is unchanged: its error axes are the
designated restriction of the axes of all slots.

The right coordinates of the mixed chart are `H₀.r ∘ H₀.coord` for `H₀ : B.RightData`.
For H, `Perturbation.exists_data` chooses these coordinates over the ground field,
the same ones as in the two complex readings. The original right coordinates are
recovered with `B.standardRight ν.coord_zero hB`.

`Pairs` is the pairing part of `compare_divisions_at`, as a proposition, and `compare_pairs` is
`compare_divisions_at` stated with it. It is stated apart from the packet instances
(`Packet.ground`, `Packet.tower`) that `actual_pairing` needs: with them in scope, the same
expression elaborates with other instance terms, and Lean then times out comparing the two.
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

/-- The axes of the designated slots of the inverse chart, among the axes of the time (`none`)
and of all ordinary slots. -/
def designated (ν : Parameters l.T.origin u) : ν.J ↪ Option (Slots σ ρ f.π.a) :=
  ⟨fun i => some (.inl (ν.index i)), fun _ _ h => ν.injective (Sum.inl_injective
    (Option.some_injective _ h))⟩

omit [CharZero k] [Finite σ] [Finite ρ] in
theorem none_not_designated : none ∉ Set.range (designated (ρ := ρ) (f := f) ν) := by
  rintro ⟨i, hi⟩
  exact Option.some_ne_none _ hi

/- `Pairs` and `compare_pairs` are stated here, without the local instances `Packet.ground` and
`Packet.tower` of the section `Receiver` below. With those instances in scope, the pairing part
of `compare_divisions_at` elaborates to a different term (the binder `qb : ringC →+* qbar` and the
terms under it differ), although it prints the same. Lean then times out (`isDefEq`) comparing
it with the conclusion of `compare_divisions_at`. For the same reason, `rw` with an equation from
one section in a hypothesis from the other can time out; use `congrArg` instead. -/
section Pairing

attribute [local instance] PairPatch.ring PairPatch.alg

variable {den : l.T.R} (B : PairPatch l.T den (u ∘ ν.index) ν.coord)
    (E' : Type) [CommRing E'] [Algebra (Localization.Away den) E']
    [Algebra.Etale (Localization.Away den) E']

local notation "ringC" => Cover B.plus.toRingHom E'
local notation "inc" => algebraMap B.A ringC
local notation "vars" => ν.J ⊕ ν.J

variable [IsAlgClosed k] [Module.Free (Localization.Away den) E']
    [Module.Finite (Localization.Away den) E'] [Nontrivial E']
    (p₀ : Localization.Away den →ₐ[k] k)
    (hp₀ : B.atOrigin.toRingHom.comp B.plus.toRingHom = p₀.toRingHom)

local notation "incl" => fromCover B.plus.toRingHom E'

/-- The pairing of `compare_divisions_at` for one tuple `z'` of roots on the axes `J` (the time axis
`t` and the error axes `err` of the designated coordinates). Read the centre `v` through
`χ : k →+* qbar` and the place `ω = (localPlace ξ).cHom`. Suppose every arc lift of every point
`x` of the full fibre of the target satisfies the price conditions at depth `R₀`. Then `v` is a
unit at `den`, and there is a bijection `pair` of the full fibres of the target and of the right
chart. For every point `x` there is a point `qb` of the cover over `χ ∘ v`, with Taylor lifts
`f₀` (arc chart) and `f₁` (common chart), such that the arc reading under `spec ω z'` equals
the common reading under `up ω`, on the cover and on the bottom `S`. -/
def Pairs (right : ν.J → B.A)
    (Y : Interpolation A c₀ d) (n : ℕ) (v : l.T.R →ₐ[k] k) (χ : k →+* qbar)
    (ξ : qbar →+* PadicAlgCl p) (R₀ h η : ℝ) {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E')
    {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
    (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+) (eL : L → ℕ+) (t : J) (err : ν.J ↪ J)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar)
    (z' : J → ℂ_[p]) : Prop :=
  let ω := (localPlace ξ).cHom
  letI := coordinates (k := k) B.plus.toRingHom E' (Sum.elim (B.left ∘ u ∘ ν.index) right)
  let slot : ν.J → Slots σ ρ f.π.a ⊕ τ := fun j => .inl (.inl (ν.index j))
  let F := Axes.arc Q.rule (RationalRows.weight Complexity.lie) c₀ A.expansion.chart
    (Y.targets n) E₀ eJ eL t err ⌊h ^ 2⌋₊ slot Δ hE hd
  let b₁ := Axes.common E₁ eL Δ hd
  let π := (incl).comp π₀
  let qa (x : Sol p₀.toRingHom E') :=
    origin B.plus.toRingHom B.atOrigin χ ((fibre B.plus.toRingHom B.atOrigin hp₀).symm x)
  (∀ (x : Sol p₀.toRingHom E') (f₀ : Lift k (qa x) (some : vars → Option vars)),
    Locates f₀ (fun i => inc (B.left (u i))) η R₀ ∧
    Locates f₀ (incl ∘ Receiver.indicator p₀) (1 / 3) R₀ ∧
    ∃ (C : Control f₀.map (π ∘ Wc.u)) (C' : Control (marked Wc ((qa x).comp π)) Wc.u)
      (r : ℝ), 0 ≤ r ∧ chartDepth Wc.Var (C'.slope (localPlace ξ)) 0 ≤ r ∧
      chartDepth vars (C.slope (localPlace ξ)) r ≤ R₀) →
  ∃ hdv : IsUnit (v den),
  ∃ pair : Sol p₀.toRingHom E' ≃ Sol (Fractions.lift den v hdv).toRingHom E',
  ∀ x, ∃ (qb : ringC →+* qbar) (f₀ : Lift k (qa x) (some : vars → Option vars))
      (f₁ : Lift k qb (freeze : vars → Option ν.J)),
    qb.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom ∧
    qb.comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom ∧
    qb.comp incl = χ.comp (pair x).toRingHom ∧
    (qa x).comp π = (χ.comp x.toRingHom).comp π₀ ∧
    qb.comp π = (χ.comp (pair x).toRingHom).comp π₀ ∧
    (∀ y, spec ω z' (f₀.read F y) = up ω (f₁.read b₁ y)) ∧
    (∀ y, spec ω z' ((F.plug (f₀.increments Wc π)).run (Wc.baseSeries ((qa x).comp π) y)) =
      up ω ((b₁.plug (f₁.increments Wc π)).run (Wc.baseSeries (qb.comp π) y)))

/-- `compare_divisions_at`, with its pairing written as `Pairs`. -/
theorem compare_pairs (Y : Interpolation A c₀ d)
    (H₀ : B.RightData)
    (hc : A.Centered) (n : ℕ) (v : l.T.R →ₐ[k] k)
    (g : qbar ≃ₐ[ℚ] qbar) (φ : k →+* qbar) (hg : ∀ x : Q.ground.F, g (Q.ground.φ x) = φ x.val)
    (ξ : qbar →+* PadicAlgCl p) {R₀ h ε η : ℝ}
    {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E') (hπ : π₀ (Wc.u 0) = 0)
    {J L : Type} [Fintype J] [Fintype L] {b' : Axes L}
    {E₀ : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E₀)
    (eJ : J → ℕ+) (eL : L → ℕ+) (t : J) (err : ν.J ↪ J) (ht : t ∉ Set.range err)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar)
    (z₀ : J → ℂ_[p]) :
    let χ := g.symm.toRingEquiv.toRingHom.comp φ
    let ω := (localPlace ξ).cHom
    Y.Corrects n R₀ h ε ω (fun i => χ (v (u (ν.index i)))) →
    (∀ x : l.T.R →+* qbar, x.comp (algebraMap k l.T.R) = χ →
      (∀ i, ‖ω (x (u i)) - ω (χ (l.T.origin (u i)))‖ ≤ η) →
      (∀ i, x (u (ν.index i)) = χ (v (u (ν.index i)))) → x = χ.comp v.toRingHom) →
    ∃ z' : J → ℂ_[p], (∀ j, j ≠ t → j ∉ Set.range err → z' j = z₀ j) ∧
      Corrected ⟨p, Fact.out⟩ c₀ ⌊h ^ 2⌋₊ R₀ h ε (ω.comp Q.ground.φ)
        (Y.arc n ∘ fun j => .inl (.inl (ν.index j))) t err eJ (algebraMap k ℂ_[p] Q.rule.t.val)
        (fun i => ω (χ (v (u (ν.index i))))) z' ∧
      Pairs B E' p₀ hp₀ (H₀.r ∘ H₀.coord) Y n v χ ξ R₀ h η Wc π₀ hE eJ eL t err Δ hd E₁ z' :=
  Y.compare_divisions_at B E' p₀ hp₀ H₀ hc n v g φ hg ξ Wc π₀ hπ hE eJ eL t err ht Δ hd E₁ z₀

end Pairing

section Receiver

open PeriodBounds.ExactCosts MarkedDraws MarkedCentres MarkedTransfer MarkedAgreement
open Marking AffinePackets Fibres AffinePackets.Graph.Extensions
-- Needed for the packet data below; keep the pairing out of this section (see `Pairs`).
attribute [local instance] Packet.ground Packet.tower
attribute [local instance] PairPatch.ring PairPatch.alg

variable {r : Stages f C₁} {E : IntermediateField f.π.F ℂ_[p]} {D : s.Ring c}
  {W : Set (D.S → ℂ_[p])}
  {Z : MarkedJets.Preparation T z} {H : D.ListOnOpen z Z.rate Z.field Z.exponent}

/-- **The designated coordinates separate the points near the centre of an event**
(`ordinary_eq`), read at the place `ξ` of the event. The disk and the radius `η` are inside the
uniform separation radius of the inverse chart. -/
theorem actual_separates [Algebra.IsAlgebraic ℚ k]
    (hgen : Algebra.adjoin k (Set.range u) = ⊤) (hu : ∀ a, u a ∈ B₀.s)
    (hr : B₀.r ≤ (ν.uniform_eq hgen ℂ_[p]).choose) {η : ℝ}
    (hη : η ≤ (ν.uniform_eq hgen ℂ_[p]).choose) (hF : TorusCharts.Contains E Q.ground.F)
    (hc : A.Centered) {t i q : ℕ} {P : Packet r E D B₀ W t i q} {a : P.Label} (C : Centre P a H)
    (g : qbar ≃ₐ[ℚ] qbar) {μ : Fin (2 * f.π.a) → ℤ} (w : qbar →+* ℂ_[p])
    (he : w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a μ)
    (j : P.point.C.sample.R.reps)
    (hj : (w.comp C.ext.toQ) ∘ MarkedJets.entries C.g (r.level i) = localEntries P u z j)
    (ξ : qbar →+* PadicAlgCl p) (hξ : (localPlace ξ).cHom = w.comp g.toRingEquiv.toRingHom) :
    let χ := g.symm.toRingEquiv.toRingHom.comp C.ext.toQ
    let v := C.g.q (r.level i)
    let ω := (localPlace ξ).cHom
    ∀ x : l.T.R →+* qbar, x.comp (algebraMap k l.T.R) = χ →
      (∀ d, ‖ω (x (u d)) - ω (χ (l.T.origin (u d)))‖ ≤ η) →
      (∀ d, x (u (ν.index d)) = χ (v (u (ν.index d)))) → x = χ.comp v.toRingHom := by
  intro χ v ω x hx hnear hdes
  refine ordinary_eq ν hgen hu hr (origin_included hc hF) C g w he j hj x hx (fun d => ?_) hdes
  have h := (hnear d).trans hη
  rwa [show ω = w.comp g.toRingEquiv.toRingHom from hξ] at h

variable {den : l.T.R} (B : PairPatch l.T den (u ∘ ν.index) ν.coord)
    (E' : Type) [CommRing E'] [Algebra (Localization.Away den) E']
    [Algebra.Etale (Localization.Away den) E']
    [IsAlgClosed k] [Module.Free (Localization.Away den) E']
    [Module.Finite (Localization.Away den) E'] [Nontrivial E']
    (p₀ : Localization.Away den →ₐ[k] k)
    (hp₀ : B.atOrigin.toRingHom.comp B.plus.toRingHom = p₀.toRingHom)

/-- One representative of each receiver event carries an assignment of all
roots which pairs the full fibres once the price conditions hold. -/
def ActualPairs [Fintype σ] [Fintype ρ] (Y : Interpolation A c₀ d) (r : Stages f C₁)
    (H₀ : B.RightData) (R₀ ε δ η : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ {t q : ℕ} (P : Packet r E D B₀ W t i q)
    (C : ∀ a : P.Label, Centre P a H),
    ∃ g : qbar ≃ₐ[ℚ] qbar, (∀ a x, g (Q.ground.φ x) = (C a).ext.toQ x.val) ∧
    ∀ a (μ : Fin (2 * f.π.a) → ℤ) (w : qbar →+* ℂ_[p]),
      w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a μ →
      ∃ (ξ : qbar →+* PadicAlgCl p) (j : P.point.C.sample.R.reps),
        (localPlace ξ).cHom = w.comp g.toRingEquiv.toRingHom ∧ Actual P a μ w j ∧
        (w.comp (C a).ext.toQ) ∘ MarkedJets.entries (C a).g (r.level i) =
          localEntries P u z j ∧
        (∀ e : Slots σ ρ f.π.a,
          ‖localEntries P u z j e - Y.truncAt (r.level i) (r.round.k i) (.inl e)‖ ≤
            exp (-((r.round.k i : ℝ) ^ (1 + ε)))) ∧
        let χ := g.symm.toRingEquiv.toRingHom.comp (C a).ext.toQ
        let v := (C a).g.q (r.level i)
        let ω := (localPlace ξ).cHom
        (∀ e : σ, ω (χ (v (u e))) = (P.point.middle j).val (u e)) ∧
        ∀ {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E') (_ : π₀ (Wc.u 0) = 0)
          {L : Type} [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
          (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : Option (Slots σ ρ f.π.a) → ℕ+) (eL : L → ℕ+)
          (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar),
          ∃ z' : Option (Slots σ ρ f.π.a) → ℂ_[p],
            z' none ^ (eJ none : ℕ) = algebraMap k ℂ_[p] Q.rule.t.val ∧
            (∀ e, z' (some e) ^ (eJ (some e) : ℕ) =
              localEntries P u z j e - Y.truncAt (r.level i) (r.round.k i) (.inl e)) ∧
            Corrected ⟨p, Fact.out⟩ c₀ ⌊(r.round.k i : ℝ) ^ 2⌋₊ R₀ (r.round.k i) δ
              (ω.comp Q.ground.φ) (Y.arc (r.level i) ∘ fun j => .inl (.inl (ν.index j)))
              none (designated ν) eJ (algebraMap k ℂ_[p] Q.rule.t.val)
              (fun i => ω (χ (v (u (ν.index i))))) z' ∧
            Pairs B E' p₀ hp₀ (H₀.r ∘ H₀.coord) Y (r.level i) v χ ξ R₀ (r.round.k i) η
              Wc π₀ hE eJ eL none (designated ν) Δ hd E₁ z'

/-- **Doubt 4b, one assignment for the receiver row.** At a receiver event take one
representative `j` of the record, with the conjugation `g` and the place `ξ` of `actual_base`.
Read the centre `v` of the label through `χ = g⁻¹ ∘ ext`. Then:

* every ordinary slot of the actual tuple at `j` is within `exp (-k ^ (1 + ε))` of the truncated
  arc (`actual_corrections`), and the group coordinates of the centre are those of `Q_ϖ` at `j`;
* there is one tuple `z'` on the time and all ordinary slot axes, given before any order or strike. Its time
  root is a root of the receiver time. On every ordinary slot its root is a root of the actual
  correction at `j`. On the designated slots it is the corrected tuple of `compare_divisions_at`.
  Under the price conditions, it pairs the full fibres with equal arc and common readings.

The fixed spread enters through `B`, `H₀`, `hc` and the price conditions. The disk radius and the
price radius `η` are at most the uniform separation radius of the inverse chart (`hr`, `hη`), so
the designated coordinates separate the points near the centre (`ordinary_eq`). The bottom coordinates
`Wc`, the axes, their exponents `eJ`, `eL` and the fields `E₀`, `E₁` are chosen after the packet,
at the representative `j`: the eventual range of `i` does not depend on them, so they may vary
with the packet. -/
theorem actual_pairing [Fintype σ] [Fintype ρ] (Y : Interpolation A c₀ d) (r : Stages f C₁)
    {R₀ ε δ η : ℝ} (hε : ε < 1) (hγ : ε < r.window.γ / 8) (hR : 0 < R)
    (hu : ∀ a, u a ∈ B₀.s) {κ : ℝ} (hκ : 0 < κ)
    (hden : ∀ y : B₀.Point, κ ≤ ‖MvPolynomial.aeval (y.val ∘ u) T.law.den‖)
    (htail : ∀ᶠ h : ℝ in atTop, ∀ n, Y.CorrectsAt n R₀ h ε δ)
    (X : Plan s c Z) (hi : X.Included E) (hg : W ⊆ X.guard D)
    (hF : TorusCharts.Contains E Q.ground.F)
    (H₀ : B.RightData)
    (hc : A.Centered) [Algebra.IsAlgebraic ℚ k] (hgen : Algebra.adjoin k (Set.range u) = ⊤)
    (hr : B₀.r ≤ (ν.uniform_eq hgen ℂ_[p]).choose) (hη : η ≤ (ν.uniform_eq hgen ℂ_[p]).choose) :
    ActualPairs (E := E) (D := D) (W := W) (H := H) B E' p₀ hp₀ Y r H₀ R₀ ε δ η := by
  -- Use the coefficient instances here so the section-variable linter finds them
  -- before traversing the expanded packet and receiver expressions.
  have compare := compare_pairs B E' p₀ hp₀ Y H₀ hc
  unfold ActualPairs
  filter_upwards [Y.actual_base (H := H) r hγ (fun a => hu (ν.index a)) htail X hi hg hF,
    Y.actual_corrections (H := H) r hε hγ hR hu hκ hden X hi hg] with i hb ha
  intro t q P C
  refine (hb P C).elim fun g hg' => ⟨g, hg'.1, fun a μ w he => ?_⟩
  refine (hg'.2 a μ w he).elim fun ξ h1 => h1.elim fun j h1 => ?_
  refine (ha P C a μ w he).elim fun j' h2 => ?_
  have hjj : localEntries P u z j' = localEntries P u z j := h2.2.1.symm.trans h1.2.2.1
  have hest (e : Slots σ ρ f.π.a) :
      ‖localEntries P u z j e - Y.truncAt (r.level i) (r.round.k i) (.inl e)‖ ≤
        exp (-((r.round.k i : ℝ) ^ (1 + ε))) := hjj ▸ h2.2.2 e
  refine ⟨ξ, j, h1.1, h1.2.1, h1.2.2.1, hest, h1.2.2.2.1,
    fun {S} Wc π₀ hπ {L} _ {b'} {E₀} hE eJ eL Δ hd E₁ => ?_⟩
  have hsep := actual_separates hgen hu hr hη hF hc (C a) g w he j h1.2.2.1 ξ h1.1
  have hfix : (localPlace ξ).cHom.comp Q.ground.φ =
      (algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom := by
    refine RingHom.ext fun x => (RingHom.congr_fun h1.1 _).trans ?_
    exact (congrArg w (hg'.1 a x)).trans ((C a).on_ground (P := P) (a := a) (ν := μ) w he x.val
      ((show E ≤ Stages.fixedField f E from le_sup_left) (hF _ x.property)))
  choose root hroot using fun e : Slots σ ρ f.π.a => IsAlgClosed.exists_pow_nat_eq
    (localEntries P u z j e - Y.truncAt (r.level i) (r.round.k i) (.inl e)) (eJ (some e)).pos
  let z₀ : Option (Slots σ ρ f.π.a) → ℂ_[p] := fun e => e.elim 0 root
  refine (compare (r.level i) ((C a).g.q (r.level i)) g
    (C a).ext.toQ (hg'.1 a) ξ (R₀ := R₀) (h := r.round.k i) (ε := δ) (η := η) Wc π₀ hπ hE eJ eL
    none (designated ν) none_not_designated Δ hd E₁ z₀ h1.2.2.2.2 hsep).elim
    fun z' hz' => ⟨z', hz'.2.1.time, fun e => ?_, hz'.2.1, hz'.2.2⟩
  by_cases hdes : ∃ b, e = .inl (ν.index b)
  · obtain ⟨b, rfl⟩ := hdes
    refine (hz'.2.1.error b).trans (congrArg₂ (· - ·) (h1.2.2.2.1 (ν.index b)) ?_)
    exact congrArg (fun φ' => (PowerSeries.trunc (⌊(r.round.k i : ℝ) ^ 2⌋₊ + 1)
      (Y.arc (r.level i) (.inl (.inl (ν.index b))))).eval₂ φ' (algebraMap k ℂ_[p] Q.rule.t.val))
      hfix
  · have hz : z' (some e) = z₀ (some e) := by
      refine hz'.1 (some e) (Option.some_ne_none _) ?_
      rintro ⟨b, hb⟩
      exact hdes ⟨b, (Option.some_injective _ hb).symm⟩
    rw [hz]
    exact hroot e

end Receiver

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
