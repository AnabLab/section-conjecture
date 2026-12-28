import SectionConjecture.LogBound.LocalSplitting.ReceiverMarks
import SectionConjecture.LogBound.TorusExpansion.ActualPairing

/-!
# Doubt 4b: the base inputs of the receiver matching at each paired lift

Register #3672, doubt 4b. Proof-MarkedFibres, "Equality of germs and weights";
Proof-InternalSpecialization §1; trperiod 982–1013.

`Pairs` (the pairing of `compare_divisions_at`) gives, for each point `x` of the full fibre, an arc
lift `f₀` at the centre `qa x` and a common lift `f₁` at the paired centre `qb` with equal reads
after specialization at the roots `z'`. Together with the corrected tuple `z'` and the price
conditions, this gives the inputs of `spec_base_eq` and the convergence of the lit sheets, in the
form of the fields `hU`, `hkept`, `hlift`, `hb₀`, `hconv₀` of the level witnesses of the receiver
matching (`LocalSplitting.LevelWitness`, #3736), for the substitutions
`s = F.plug (f₀.increments W π)` and `s' = b₁.plug (f₁.increments W π)` (`Pairs.levels`). The
auxiliary common tuple `b₀` is one for all points and lifts: `Corrected.common_marks` chooses it
from one radius `r`, before the lifts, their controls and the inks. The ink may depend on the
point. The roots `z'` are those of `actual_pairing`, fixed before the order and the strike.

The polynomial algebra is the same for the price and for both Taylor lifts.
Use `right := H.r ∘ H.coord` for the mixed chart of `H : B.RightData`, or
`right := B.right ∘ ν.coord` for the original chart.

* `PairPriced`: the price conditions of `compare_divisions_at`, as a proposition, with one radius
  for all points and an ink at each point.
* `PairsAt`: the pairing of `Pairs` at one point of the full fibre; `Pairs.toAt`.
* `LevelsAt`: the base inputs at one paired lift, for a given ink and auxiliary tuple.
* `MarksAt`, `PairPriced.marks`: the facts of `Corrected.common_marks` at one point, and one
  auxiliary tuple with these facts at every point.
* `PairsAt.levels`, `Pairs.levels`: the base inputs at each paired lift for one level.
* `Pairs.all_seeds`: keep the same pairing across different seed coordinate rings.
* `Pairs.all_levels`: fix the outer pairing before choosing the ink at each level.

The statements at one point are definitions of their own: taking the whole statement of `Pairs`
apart inside a proof makes the kernel time out, since each elimination carries all of it.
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
    (right : ν.J → B.A)

local notation "incl" => fromCover B.plus.toRingHom E'

/-- The algebra structure of the cover over the polynomial ring of the designated chart, by the
arguments `args` (as in `compare_divisions_at`). -/
abbrev coverAlgebra : Algebra (MvPolynomial vars k) ringC :=
  coordinates (k := k) B.plus.toRingHom E' (Sum.elim (B.left ∘ u ∘ ν.index) right)

/-- The arc centre at a point `x` of the full fibre of the target, read through `χ`. -/
def arcCentre (χ : k →+* qbar) (x : Sol p₀.toRingHom E') : ringC →+* qbar :=
  origin B.plus.toRingHom B.atOrigin χ ((fibre B.plus.toRingHom B.atOrigin hp₀).symm x)

/-- The bottom `S` mapped into the cover. -/
def bottomMap {S : Bottom} (π₀ : S.A →+* E') : S.A →+* ringC :=
  (incl).comp π₀

omit [CharZero k] [Finite σ] [Finite ρ] in
/-- The arc inputs of `compare_divisions_at`: the corrected designated slots and the powered common
increments, at level `n` and depth `⌊h ^ 2⌋₊`. -/
def arcInputs (Y : Interpolation A c₀ d) (n : ℕ) (h : ℝ) {J L : Type} [Fintype J] [Fintype L]
    {b' : Axes L} {E₀ : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+)
    (eL : L → ℕ+) (t : J) (err : ν.J ↪ J) (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) :=
  Axes.arc Q.rule (RationalRows.weight Complexity.lie) c₀ A.expansion.chart
    (Y.targets n) E₀ eJ eL t err ⌊h ^ 2⌋₊ (fun j => (.inl (.inl (ν.index j)) : Slots σ ρ f.π.a ⊕ τ))
    Δ hE hd

/-- The place `ξ`, with values in `ℂ_p`. -/
def place (ξ : qbar →+* PadicAlgCl p) : qbar →+* ℂ_[p] := (localPlace ξ).cHom

/-- The price conditions of `compare_divisions_at` at depth `R₀`, with one radius `r` for all points
and lifts: at every point `x` of the full fibre of the target the ink `w x` of the marked sheets
has slope below `r`, and every Taylor lift `f₀` of the arc chart at `x` locates the generators
within `η` and the indicator within `1 / 3`, and has controls `C`, `C'` whose chart depths fit
below `r` and `R₀`. The radius comes before the points, as `Corrected.common_marks` needs it to
choose one auxiliary tuple for all of them; the ink may depend on the point. This is the order of
the producer `TraceCharts.OverSpread.ArcScale.separate`, which fixes `r` and `R₀` together and
then an ink at each point. -/
def PairPriced (χ : k →+* qbar) (ξ : qbar →+* PadicAlgCl p) (R₀ η : ℝ) {S : Bottom} (Wc : Coords S)
    (π₀ : S.A →+* E') (w : Sol p₀.toRingHom E' → Ink Wc.Var) : Prop :=
  letI := coverAlgebra B E' right
  let π := bottomMap B E' π₀
  let qa := arcCentre B E' p₀ hp₀ χ
  ∃ r : ℝ, 0 ≤ r ∧ ∀ x : Sol p₀.toRingHom E', (w x).s (localPlace ξ) < r ∧
  ∀ f₀ : Lift k (qa x) (some : vars → Option vars),
    Locates f₀ (fun i => inc (B.left (u i))) η R₀ ∧
    Locates f₀ (incl ∘ Receiver.indicator p₀) (1 / 3) R₀ ∧
    ∃ (C : Control f₀.map (π ∘ Wc.u)) (C' : Control (marked Wc ((qa x).comp π)) Wc.u),
      chartDepth Wc.Var (C'.slope (localPlace ξ)) 0 ≤ r ∧
      chartDepth vars (C.slope (localPlace ξ)) r ≤ R₀

/-- The pairing of `Pairs` at one point `x` of the full fibre of the target, for the unit `hdv`
and the bijection `pair` of the full fibres: a point `qb` of the cover over `χ ∘ v`, with Taylor
lifts `f₀` (arc chart, at the centre `qa x`) and `f₁` (common chart, at `qb`), such that the arc
reading under `spec ω z'` equals the common reading under `up ω`, on the cover and on the
bottom `S`. -/
def PairsAt (Y : Interpolation A c₀ d) (n : ℕ) (v : l.T.R →ₐ[k] k) (χ : k →+* qbar)
    (ξ : qbar →+* PadicAlgCl p) (h : ℝ) {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E')
    {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
    (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+) (eL : L → ℕ+) (t : J) (err : ν.J ↪ J)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar)
    (z' : J → ℂ_[p]) (hdv : IsUnit (v den))
    (pair : Sol p₀.toRingHom E' ≃ Sol (Fractions.lift den v hdv).toRingHom E')
    (x : Sol p₀.toRingHom E') : Prop :=
  let ω := place ξ
  letI := coverAlgebra B E' right
  let F := arcInputs Y n h hE eJ eL t err Δ hd
  let b₁ := Axes.common E₁ eL Δ hd
  let π := bottomMap B E' π₀
  let qa := arcCentre B E' p₀ hp₀ χ
  ∃ (qb : ringC →+* qbar) (f₀ : Lift k (qa x) (some : vars → Option vars))
      (f₁ : Lift k qb (freeze : vars → Option ν.J)),
    qb.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom ∧
    qb.comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom ∧
    qb.comp incl = χ.comp (pair x).toRingHom ∧
    (qa x).comp π = (χ.comp x.toRingHom).comp π₀ ∧
    qb.comp π = (χ.comp (pair x).toRingHom).comp π₀ ∧
    (∀ y, spec ω z' (f₀.read F y) = up ω (f₁.read b₁ y)) ∧
    (∀ y, spec ω z' ((F.plug (f₀.increments Wc π)).run (Wc.baseSeries ((qa x).comp π) y)) =
      up ω ((b₁.plug (f₁.increments Wc π)).run (Wc.baseSeries (qb.comp π) y)))

omit [Algebra.Etale (Localization.Away den) E'] [IsAlgClosed k]
  [Module.Free (Localization.Away den) E'] [Nontrivial E'] in
/-- `Pairs`, with the pairing at each point written as `PairsAt` and the price conditions as
`PairPriced`. -/
theorem Pairs.toAt (Y : Interpolation A c₀ d) (n : ℕ) (v : l.T.R →ₐ[k] k) (χ : k →+* qbar)
    (ξ : qbar →+* PadicAlgCl p) {R₀ h η : ℝ} {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E')
    {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
    (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+) (eL : L → ℕ+) (t : J) (err : ν.J ↪ J)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar) (z' : J → ℂ_[p])
    (hP : Pairs B E' p₀ hp₀ right Y n v χ ξ R₀ h η Wc π₀ hE eJ eL t err Δ hd E₁ z')
    (w : Sol p₀.toRingHom E' → Ink Wc.Var)
    (price : PairPriced B E' p₀ hp₀ right χ ξ R₀ η Wc π₀ w) :
    ∃ hdv : IsUnit (v den),
    ∃ pair : Sol p₀.toRingHom E' ≃ Sol (Fractions.lift den v hdv).toRingHom E',
    ∀ x, PairsAt B E' p₀ hp₀ right Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z' hdv pair x :=
  hP fun x f₀ => price.elim fun r hr =>
    ⟨((hr.2 x).2 f₀).1, ((hr.2 x).2 f₀).2.1, ((hr.2 x).2 f₀).2.2.elim fun C hC =>
      hC.elim fun C' hC' => ⟨C, C', r, hr.1, hC'.1, hC'.2⟩⟩

/-- **The base inputs at one paired lift.** With the paired centre `qb`, the arc lift `f₀`, the
common lift `f₁`, for the auxiliary common tuple `b₀` (one for all points, chosen before them),
and with `s = F.plug (f₀.increments W π)` and `s' = b₁.plug (f₁.increments W π)`:
* the centre identities of `PairsAt` hold;
* `s` and `s'` move the same coordinates, agree on the kept ones, and keep `none`;
* (`hU`) specializing the arc increment of each moved coordinate gives the difference of the two
  centre values plus the common increment;
* (`hkept`) the two centres agree on the kept coordinates;
* (`hlift`) the constant terms of the specialized arc expansion are the values at `qb`;
* (`hconv₀`) every marked sheet lit by the ink `w` converges under `s` at the arc roots `z'` and
  the auxiliary tuple `b₀`.

These are the inputs of `spec_base_eq`, and the fields `hU`, `hkept`, `hlift`, `hconv₀` of
`LocalSplitting.LevelWitness` (#3736). -/
def LevelsAt (Y : Interpolation A c₀ d) (n : ℕ) (v : l.T.R →ₐ[k] k) (χ : k →+* qbar)
    (ξ : qbar →+* PadicAlgCl p) (h : ℝ) {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E')
    {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
    (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+) (eL : L → ℕ+) (t : J) (err : ν.J ↪ J)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar)
    (z' : J → ℂ_[p]) (w : Ink Wc.Var) (b₀ : L → ℂ_[p]) (hdv : IsUnit (v den))
    (pair : Sol p₀.toRingHom E' ≃ Sol (Fractions.lift den v hdv).toRingHom E')
    (x : Sol p₀.toRingHom E') : Prop :=
  let ω := place ξ
  letI := coverAlgebra B E' right
  let F := arcInputs Y n h hE eJ eL t err Δ hd
  let b₁ := Axes.common E₁ eL Δ hd
  let π := bottomMap B E' π₀
  let qa := arcCentre B E' p₀ hp₀ χ
  ∃ (qb : ringC →+* qbar) (f₀ : Lift k (qa x) (some : vars → Option vars))
      (f₁ : Lift k qb (freeze : vars → Option ν.J)),
    let s := F.plug (f₀.increments Wc π)
    let s' := b₁.plug (f₁.increments Wc π)
    qb.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom ∧
    qb.comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom ∧
    qb.comp incl = χ.comp (pair x).toRingHom ∧
    (qa x).comp π = (χ.comp x.toRingHom).comp π₀ ∧
    qb.comp π = (χ.comp (pair x).toRingHom).comp π₀ ∧
    s.moved = s'.moved ∧ (∀ j, j ∉ s.moved → s.ι j = .inr (s'.ι j)) ∧ none ∉ s.moved ∧
    (∀ j, some j ∈ s.moved → spec ω z' (s.U (some j)) =
      HahnSeries.C (ω ((qb.comp π) (Wc.u j)) - ω (((qa x).comp π) (Wc.u j))) +
        up ω (s'.U (some j))) ∧
    (∀ j, some j ∉ s.moved → ((qa x).comp π) (Wc.u j) = (qb.comp π) (Wc.u j)) ∧
    (∀ y, (spec ω z' (s.run (Wc.baseSeries ((qa x).comp π) y))).coeff 0 = ω ((qb.comp π) y)) ∧
    ∀ {Y' : Type} {M : MarkedChart S} {R : Route S Y'} {γ : R.Markings M Wc}, Lit w R γ →
      ∀ i y, RunConv s ω (Sum.elim z' b₀) ((γ i).1 y)

/-- The facts of `Corrected.common_marks` for every Taylor lift `f₀` of the arc chart at the
point `x`, at the arc roots `z'` and the auxiliary tuple `b₀`: the arc readings converge
absolutely, and every marked sheet lit by the ink `w` converges under
`s = F.plug (f₀.increments W π)`. -/
def MarksAt (Y : Interpolation A c₀ d) (n : ℕ) (χ : k →+* qbar) (ξ : qbar →+* PadicAlgCl p)
    (h : ℝ) {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E') {J L : Type} [Fintype J] [Fintype L]
    {b' : Axes L} {E₀ : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+)
    (eL : L → ℕ+) (t : J) (err : ν.J ↪ J) (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free)
    (z' : J → ℂ_[p]) (w : Ink Wc.Var) (b₀ : L → ℂ_[p]) (x : Sol p₀.toRingHom E') : Prop :=
  letI := coverAlgebra B E' right
  let F := arcInputs Y n h hE eJ eL t err Δ hd
  let π := bottomMap B E' π₀
  let qa := arcCentre B E' p₀ hp₀ χ
  ∀ f₀ : Lift k (qa x) (some : vars → Option vars),
    (∀ y, Absolute (localPlace ξ).cHom (Sum.elim z' b₀) (f₀.read F y)) ∧
    ∀ {Y' : Type} {M : MarkedChart S} {R : Route S Y'} {γ : R.Markings M Wc}, Lit w R γ →
      ∀ i y, RunConv (F.plug (f₀.increments Wc π)) (place ξ) (Sum.elim z' b₀) ((γ i).1 y)

omit [Algebra.Etale (Localization.Away den) E'] [IsAlgClosed k]
  [Module.Free (Localization.Away den) E'] [Module.Finite (Localization.Away den) E']
  [Nontrivial E'] in
/-- Reuse the pairing on the cover for a different seed. Only the comparison of
the two readings on the cover is needed from the first seed. The new seed has
its own coordinate ring, bottom map and convergence estimates. -/
theorem PairsAt.levelsOn (Y : Interpolation A c₀ d) (n : ℕ) (v : l.T.R →ₐ[k] k) (χ : k →+* qbar)
    (ξ : qbar →+* PadicAlgCl p) {h : ℝ} {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E')
    (hπ : π₀ (Wc.u 0) = 0)
    {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
    (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+) (eL : L → ℕ+) (t : J) (err : ν.J ↪ J)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar)
    (z' : J → ℂ_[p]) (w : Ink Wc.Var) (b₀ : L → ℂ_[p]) (hb₀ : ∀ y, b₀ y ≠ 0)
    (hdv : IsUnit (v den))
    (pair : Sol p₀.toRingHom E' ≃ Sol (Fractions.lift den v hdv).toRingHom E')
    (x : Sol p₀.toRingHom E')
    (hm : MarksAt B E' p₀ hp₀ right Y n χ ξ h Wc π₀ hE eJ eL t err Δ hd z' w b₀ x)
    {S₀ : Bottom} {U : Coords S₀} {ι : S₀.A →+* E'}
    (hx : PairsAt B E' p₀ hp₀ right Y n v χ ξ h U ι hE eJ eL t err Δ hd E₁ z' hdv pair x) :
    LevelsAt B E' p₀ hp₀ right Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z' w b₀ hdv pair x := by
  let := coverAlgebra B E' right
  let π := bottomMap B E' π₀
  refine hx.elim fun qb hx => hx.elim fun f₀ hx => hx.elim fun f₁ hh => ?_
  have hπ' : π (Wc.u 0) = 0 := by
    change incl (π₀ (Wc.u 0)) = 0
    rw [hπ, map_zero]
  have he := hh.2.2.2.2.2.1
  have hqa := origin_comp B.plus.toRingHom B.atOrigin χ π₀ hp₀ x
  have hqb : qb.comp π = (χ.comp (pair x).toRingHom).comp π₀ :=
    congrArg (fun f : E' →+* qbar => f.comp π₀) hh.2.2.1
  refine ⟨qb, f₀, f₁, hh.1, hh.2.1, hh.2.2.1, hqa, hqb,
    Axes.same_moved _ _ _ _, Axes.same_kept _ _ _ _,
    fun hn => ((Axes.mem_moved Wc _).mp hn).1 rfl,
    fun j _ => increment_spec f₀ f₁ _ _ _ z' Wc π hb₀ (hm f₀).1 he j, ?_,
    residue_base Wc f₀ _ π _ z' hπ' (fun y => by rw [he, coeff_up, f₁.read_constant]),
    fun hγ i y => (hm f₀).2 hγ i y⟩
  intro j hj
  obtain hj' | hj' := Axes.kept Wc hj
  · cases hj'
  · have hj'' := Option.some.inj hj'
    subst j
    rw [RingHom.comp_apply, RingHom.comp_apply, show bottomMap B E' π₀ (Wc.u 0) = 0 from hπ',
      map_zero, map_zero]

omit [Algebra.Etale (Localization.Away den) E'] [IsAlgClosed k]
  [Module.Free (Localization.Away den) E'] [Module.Finite (Localization.Away den) E']
  [Nontrivial E'] in
/-- At one point, the pairing gives the base inputs, for an auxiliary tuple `b₀` with the facts
of `MarksAt`: the increments from the equal readings (`increment_spec`), the constant terms from
`residue_base`, the convergence on the lit sheets from `MarksAt` at the lift `f₀` of
`PairsAt`. -/
theorem PairsAt.levels (Y : Interpolation A c₀ d) (n : ℕ) (v : l.T.R →ₐ[k] k) (χ : k →+* qbar)
    (ξ : qbar →+* PadicAlgCl p) {h : ℝ} {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E')
    (hπ : π₀ (Wc.u 0) = 0)
    {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
    (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+) (eL : L → ℕ+) (t : J) (err : ν.J ↪ J)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar)
    (z' : J → ℂ_[p]) (w : Ink Wc.Var) (b₀ : L → ℂ_[p]) (hb₀ : ∀ y, b₀ y ≠ 0)
    (hdv : IsUnit (v den))
    (pair : Sol p₀.toRingHom E' ≃ Sol (Fractions.lift den v hdv).toRingHom E')
    (x : Sol p₀.toRingHom E')
    (hm : MarksAt B E' p₀ hp₀ right Y n χ ξ h Wc π₀ hE eJ eL t err Δ hd z' w b₀ x)
    (hx : PairsAt B E' p₀ hp₀ right Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z' hdv pair x) :
    LevelsAt B E' p₀ hp₀ right Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z' w b₀ hdv pair x :=
  PairsAt.levelsOn B E' p₀ hp₀ right Y n v χ ξ Wc π₀ hπ hE eJ eL t err Δ hd E₁ z'
    w b₀ hb₀ hdv pair x hm hx

omit [Algebra.Etale (Localization.Away den) E'] [IsAlgClosed k]
  [Module.Free (Localization.Away den) E'] [Nontrivial E'] in
/-- **One auxiliary tuple for all points.** On the corrected tuple `z'`, under the price
conditions with one radius `r`, one nonzero auxiliary common tuple `b₀` has the facts of `MarksAt`
at every point `x`, for the ink `w x` of that point. This is `Corrected.common_marks`, which
chooses `b₀` before the lifts, their controls and the inks. -/
theorem PairPriced.marks (Y : Interpolation A c₀ d) (n : ℕ) (v : l.T.R →ₐ[k] k) (χ : k →+* qbar)
    (ξ : qbar →+* PadicAlgCl p) {R₀ h ε η : ℝ} {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E')
    {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
    (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+) (eL : L → ℕ+) (t : J) (err : ν.J ↪ J)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) {θ : ℂ_[p]} (z' : J → ℂ_[p])
    (hz : Corrected ⟨p, Fact.out⟩ c₀ ⌊h ^ 2⌋₊ R₀ h ε ((localPlace ξ).cHom.comp Q.ground.φ)
      (Y.arc n ∘ fun j => .inl (.inl (ν.index j))) t err eJ θ
      (fun i => (localPlace ξ).cHom (χ (v (u (ν.index i))))) z')
    (w : Sol p₀.toRingHom E' → Ink Wc.Var)
    (price : PairPriced B E' p₀ hp₀ right χ ξ R₀ η Wc π₀ w) :
    ∃ b₀ : L → ℂ_[p], (∀ y, b₀ y ≠ 0) ∧
      ∀ x, MarksAt B E' p₀ hp₀ right Y n χ ξ h Wc π₀ hE eJ eL t err Δ hd z' (w x) b₀ x := by
  let := coverAlgebra B E' right
  let π := bottomMap B E' π₀
  let slot : ν.J → Slots σ ρ f.π.a ⊕ τ := fun j => .inl (.inl (ν.index j))
  refine price.elim fun r hr => ?_
  have hm :=
    Corrected.common_marks (o := localPlace ξ) (W := Wc) (k := k) (r := r) π Q.rule
      (RationalRows.weight Complexity.lie) c₀ A.expansion.chart (Y.targets n) hE eJ eL t err
      ⌊h ^ 2⌋₊ slot Δ hd θ _ A.growth_nonneg rfl hz
  refine hm.elim fun b₀ hb => ⟨b₀, hb.1, fun x f₀ => ?_⟩
  refine ((hr.2 x).2 f₀).2.2.elim fun C hC => hC.elim fun C' hC' => ?_
  have hl := hb.2.2 f₀ C C' hC'.1 hC'.2 (hr.2 x).1
  exact ⟨hl.1, fun hγ i y => (hl.2.2 hγ i y).1⟩

omit [Algebra.Etale (Localization.Away den) E'] [IsAlgClosed k]
  [Module.Free (Localization.Away den) E'] [Nontrivial E'] in
/-- One price at a reference bottom suffices to choose the bijection on
the full fibres. For every other seed on this cover, use its own priced
ink for an auxiliary tuple simultaneous over the lifts. Both the bijection
and the corrected tuple stay fixed when changing seed or level. -/
theorem Pairs.all_seeds (Y : Interpolation A c₀ d) (n : ℕ) (v : l.T.R →ₐ[k] k) (χ : k →+* qbar)
    (ξ : qbar →+* PadicAlgCl p) {R₀ h ε η : ℝ} {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E')
    {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
    (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+) (eL : L → ℕ+) (t : J) (err : ν.J ↪ J)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar) {θ : ℂ_[p]}
    (z' : J → ℂ_[p])
    (hz : Corrected ⟨p, Fact.out⟩ c₀ ⌊h ^ 2⌋₊ R₀ h ε ((localPlace ξ).cHom.comp Q.ground.φ)
      (Y.arc n ∘ fun j => .inl (.inl (ν.index j))) t err eJ θ
      (fun i => (localPlace ξ).cHom (χ (v (u (ν.index i))))) z')
    (hP : Pairs B E' p₀ hp₀ right Y n v χ ξ R₀ h η Wc π₀ hE eJ eL t err Δ hd E₁ z')
    (w : Sol p₀.toRingHom E' → Ink Wc.Var)
    (price : PairPriced B E' p₀ hp₀ right χ ξ R₀ η Wc π₀ w) :
    ∃ hdv : IsUnit (v den),
    ∃ pair : Sol p₀.toRingHom E' ≃ Sol (Fractions.lift den v hdv).toRingHom E',
    ∀ {S' : Bottom} (U : Coords S') (ι : S'.A →+* E'), ι (U.u 0) = 0 →
    ∀ w' : Sol p₀.toRingHom E' → Ink U.Var,
      PairPriced B E' p₀ hp₀ right χ ξ R₀ η U ι w' →
    ∃ b₀ : L → ℂ_[p], (∀ y, b₀ y ≠ 0) ∧
    ∀ x, LevelsAt B E' p₀ hp₀ right Y n v χ ξ h U ι hE eJ eL t err Δ hd E₁ z'
      (w' x) b₀ hdv pair x :=
  (Pairs.toAt B E' p₀ hp₀ right Y n v χ ξ Wc π₀ hE eJ eL t err Δ hd E₁ z' hP w price).elim
    fun hdv hx => hx.elim fun pair hp => ⟨hdv, pair, by
      intro S' U ι hι w' price'
      exact (PairPriced.marks B E' p₀ hp₀ right Y n v χ ξ U ι hE eJ eL t err Δ hd z' hz w'
        price').elim fun b₀ hb => ⟨b₀, hb.1, fun x =>
          PairsAt.levelsOn B E' p₀ hp₀ right Y n v χ ξ U ι hι hE eJ eL t err Δ hd E₁ z'
            (w' x) b₀ hb.1 hdv pair x (hb.2 x) (hp x)⟩⟩

omit [Algebra.Etale (Localization.Away den) E'] [IsAlgClosed k]
  [Module.Free (Localization.Away den) E']
  [Nontrivial E'] in
/-- Choose a single pairing before the ink of the individual levels. This is
the order of choice for `SuccessWitness`. One initial price supplies a pairing.
At each subsequent level we can use any priced ink on this bottom, obtaining
a fresh auxiliary tuple for all the lifts at that level. -/
theorem Pairs.all_levels (Y : Interpolation A c₀ d) (n : ℕ) (v : l.T.R →ₐ[k] k) (χ : k →+* qbar)
    (ξ : qbar →+* PadicAlgCl p) {R₀ h ε η : ℝ} {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E')
    (hπ : π₀ (Wc.u 0) = 0)
    {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
    (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+) (eL : L → ℕ+) (t : J) (err : ν.J ↪ J)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar) {θ : ℂ_[p]}
    (z' : J → ℂ_[p])
    (hz : Corrected ⟨p, Fact.out⟩ c₀ ⌊h ^ 2⌋₊ R₀ h ε ((localPlace ξ).cHom.comp Q.ground.φ)
      (Y.arc n ∘ fun j => .inl (.inl (ν.index j))) t err eJ θ
      (fun i => (localPlace ξ).cHom (χ (v (u (ν.index i))))) z')
    (hP : Pairs B E' p₀ hp₀ right Y n v χ ξ R₀ h η Wc π₀ hE eJ eL t err Δ hd E₁ z')
    (w : Sol p₀.toRingHom E' → Ink Wc.Var)
    (price : PairPriced B E' p₀ hp₀ right χ ξ R₀ η Wc π₀ w) :
    ∃ hdv : IsUnit (v den),
    ∃ pair : Sol p₀.toRingHom E' ≃ Sol (Fractions.lift den v hdv).toRingHom E',
    ∀ w' : Sol p₀.toRingHom E' → Ink Wc.Var,
      PairPriced B E' p₀ hp₀ right χ ξ R₀ η Wc π₀ w' →
    ∃ b₀ : L → ℂ_[p], (∀ y, b₀ y ≠ 0) ∧
    ∀ x, LevelsAt B E' p₀ hp₀ right Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z'
      (w' x) b₀ hdv pair x :=
  (Pairs.all_seeds B E' p₀ hp₀ right Y n v χ ξ Wc π₀ hE eJ eL t err Δ hd E₁ z'
    hz hP w price).elim fun hdv hx => hx.elim fun pair hp =>
      ⟨hdv, pair, hp Wc π₀ hπ⟩

omit [Algebra.Etale (Localization.Away den) E'] [IsAlgClosed k]
  [Module.Free (Localization.Away den) E'] [Nontrivial E'] in
/-- **The base inputs at each paired lift.** Let `z'` be a corrected tuple on the axes `J` for
which `Pairs` holds, as given by `actual_pairing`, and let the price conditions hold with one
radius for all points and lifts and the ink `w x` at each point `x`. Then there is one nonzero
auxiliary common tuple `b₀` (`PairPriced.marks`, chosen before the points and the lifts), `v` is
a unit at `den`, and there is a bijection `pair` of the full fibres such that every point `x` has
the base inputs of `LevelsAt` at `b₀` and `w x`. This is for one level. When the ink varies by level,
use `Pairs.all_levels` once, to keep the same pairing throughout. -/
theorem Pairs.levels (Y : Interpolation A c₀ d) (n : ℕ) (v : l.T.R →ₐ[k] k) (χ : k →+* qbar)
    (ξ : qbar →+* PadicAlgCl p) {R₀ h ε η : ℝ} {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E')
    (hπ : π₀ (Wc.u 0) = 0)
    {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
    (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+) (eL : L → ℕ+) (t : J) (err : ν.J ↪ J)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar) {θ : ℂ_[p]}
    (z' : J → ℂ_[p])
    (hz : Corrected ⟨p, Fact.out⟩ c₀ ⌊h ^ 2⌋₊ R₀ h ε ((localPlace ξ).cHom.comp Q.ground.φ)
      (Y.arc n ∘ fun j => .inl (.inl (ν.index j))) t err eJ θ
      (fun i => (localPlace ξ).cHom (χ (v (u (ν.index i))))) z')
    (hP : Pairs B E' p₀ hp₀ right Y n v χ ξ R₀ h η Wc π₀ hE eJ eL t err Δ hd E₁ z')
    (w : Sol p₀.toRingHom E' → Ink Wc.Var)
    (price : PairPriced B E' p₀ hp₀ right χ ξ R₀ η Wc π₀ w) :
    ∃ b₀ : L → ℂ_[p], (∀ y, b₀ y ≠ 0) ∧
    ∃ hdv : IsUnit (v den),
    ∃ pair : Sol p₀.toRingHom E' ≃ Sol (Fractions.lift den v hdv).toRingHom E',
    ∀ x, LevelsAt B E' p₀ hp₀ right Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z'
      (w x) b₀ hdv pair x :=
  (Pairs.all_levels B E' p₀ hp₀ right Y n v χ ξ Wc π₀ hπ hE eJ eL t err Δ hd E₁ z' hz hP w
    price).elim fun hdv hx => hx.elim fun pair hp =>
      (hp w price).elim fun b₀ hb => ⟨b₀, hb.1, hdv, pair, hb.2⟩

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
