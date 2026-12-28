import SectionConjecture.LogBound.TorusExpansion.SeedSuccessAt

/-!
# The inputs of the per-seed success witness at an actual event

Doubt 4b (#3672), Proof-InternalSpecialization §1, trperiod 982–1013, for seed systems of any
rank. These are the hypotheses of `seedSuccessAt` that `JointPairs` (#4403) supplies at a receiver
event of a packet, together with one priced ink per seed.

* `seed_base_sigma`: every seed chart vanishes at the cusp coordinate on the translated cover. This
  is the condition `ι (U.u 0) = 0` under which `JointPairs` gives the base inputs of a seed.
* `seed_levels`: from the pairing clause of `JointPairs` at one event (one unit `hdv` and one outer
  pairing `pair` for all seed charts), and for each seed an ink priced at the radii `R₀`, `η`
  and lit on every route of the seed in the route chart with the common root order `e`: one
  pairing, the inks `w`, the auxiliary tuples `aux` (one per seed, nonzero), `hL` at every seed
  and lift, and `hlit` with the same inks. The priced and lit ink of one seed is the conclusion of
  `OrderedPairPrices` (#4410) for the spread of that seed, its level torsor and the order `e`.
* `pairPriced_mono`: a price at a radius holds at every larger radius, so the prices of the
  finitely many seeds hold together at the largest radius.
* `ref_point`: the common points `pt o := qb (ref.symm o)` from the reference clause of
  `JointPairs`, indexed by a bijection `ref` that need not be `pair`.
* `arcLift`, `commonLift`: Taylor lifts at any centre on the pair cover, from `het` (for the chart
  of `compare_divisions_at`, `het := H₀.etale` with `right := H₀.r ∘ H₀.coord`).
* `event_conj`: the conjugation of an event, `φ = g ∘ χ` for `χ = g⁻¹ ∘ φ`.

At the event, `ω` is the observed embedding `w` and `hω : place ξ = ω.comp g` is the equation
`(localPlace ξ).cHom = w.comp g` of `JointPairs`. The open immersion `hopen` comes with the patch
`B` from `Perturbation.exists_data`.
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


omit [CharZero k] [IsAlgClosed k] in
/-- A located Taylor lift stays located at every larger depth. -/
theorem locates_mono {R' Z' L' : Type} [CommRing R'] [Algebra (MvPolynomial Z' k) R']
    [Fintype Z'] {qa : R' →+* qbar} {l : Lift k qa (some : Z' → Option Z')} {a : L' → R'}
    {ε R₀ R₁ : ℝ} (hR : R₀ ≤ R₁) (h : Locates l a ε R₀) : Locates l a ε R₁ :=
  h.imp fun _ hr => hr.imp fun _ hD => ⟨hD.1, hD.2.1, fun o => (hD.2.2 o).trans hR⟩

omit [CharZero k] [Finite σ] [IsAlgClosed k] [∀ t, Fintype (Jᵣ t)]
  [∀ t, DecidableEq (Jᵣ t)] in
/-- **The price only weakens with the depth.** A price at the radius `R₀` holds at every larger
radius, with the same ink. So the prices of finitely many seeds, each at its own radius, hold
together at the largest one. -/
theorem pairPriced_mono {R₀ R₁ η : ℝ} (hR : R₀ ≤ R₁) {S' : Bottom} {U : Coords S'}
    {ι : S'.A →+* cover} {ink : arcSol → Ink U.Var}
    (hp : PairPriced B cover p₀ hp₀ right χ ξ R₀ η U ι ink) :
    PairPriced B cover p₀ hp₀ right χ ξ R₁ η U ι ink :=
  letI := coverAlgebra B cover right
  hp.imp fun _ hr => ⟨hr.1, fun x => ⟨(hr.2 x).1, fun f₀ =>
    ⟨locates_mono hR ((hr.2 x).2 f₀).1, locates_mono hR ((hr.2 x).2 f₀).2.1,
      ((hr.2 x).2 f₀).2.2.imp fun _ hC => hC.imp fun _ h => ⟨h.1, h.2.trans hR⟩⟩⟩⟩

section Levels

variable (F : ∀ t, SeedFrames (lines.line t).cage.W)

omit [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)] [∀ t, Fintype (Jᵣ t)]
  [∀ t, DecidableEq (Jᵣ t)] in
/-- Every seed chart vanishes at the cusp coordinate on the translated cover. -/
theorem seed_base_sigma (t' : Sd) (b : ℕ) :
    lines.coverBase t' ((SeedLine.seedCoords (lines.line t') (F t') b).u 0) = 0 :=
  ((lines.line t').spread ((F t').level b)).base_sigma

variable (levels : Sd → ℕ) (e : ℕ+)
  (he : ∀ t, Nat.card (GL (F t).I (ZMod (2 ^ levels t))) ∣ e.val)
  (b₀ : Sd → ℕ) (h₀ : ∀ t, 1 ≤ b₀ t) (hb : ∀ t, b₀ t ≤ levels t)

local notation "Useed" t' => SeedLine.seedCoords (lines.line t') (F t') (b₀ t')
local notation "Xseed" t' => SeedLine.spread (lines.line t') (SeedFrames.level (F t') (b₀ t'))

omit [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)] in
/-- **The base inputs and the lit inks of all seeds at one event.** The pairing clause of
`JointPairs` at the event gives one unit `hdv` and one outer pairing `pair` before any seed chart.
For each seed take an ink priced at the radii `R₀`, `η` on the seed chart and lit on every route
of the seed, in the route chart with the common root order `e` (as `OrderedPairPrices` supplies
it). Then, with this same pairing, each seed gets one nonzero auxiliary tuple and the base inputs
`LevelsAt` at every lift for its ink: these are `hL`, `haux` and `hlit` of `seedSuccessAt`. -/
theorem seed_levels {R₀ η : ℝ}
    (hP : ∃ hdv : IsUnit (v C.P.d),
      ∃ pair : arcSol ≃ Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) cover,
      ∀ {S' : Bottom} (U : Coords S') (ι : S'.A →+* cover), ι (U.u 0) = 0 →
      ∀ ink : arcSol → Ink U.Var, PairPriced B cover p₀ hp₀ right χ ξ R₀ η U ι ink →
      ∃ b : L → ℂ_[p], (∀ y, b y ≠ 0) ∧
      ∀ x, LevelsAt B cover p₀ hp₀ right Y n v χ ξ h U ι hE eJ eL t err Δ hd E₁ z'
        (ink x) b hdv pair x)
    (hink : ∀ t', ∃ ink : arcSol → Ink (Useed t').Var,
      PairPriced B cover p₀ hp₀ right χ ξ R₀ η (Useed t') (lines.coverBase t') ink ∧
      ∀ (a : arcSol) {r : ℕ} {Z : Type} (js : Fin (r + 1) → Jᵣ t')
        (sh : Fin (r + 1) → Equiv.Perm Z)
        (γ : ((Xseed t').route js sh).Markings
          ((((Xseed t').levelAt χ a (lines.line t').cusp_mem ((F t').level (levels t'))
            ((F t').reduces (h₀ t') (hb t'))).withOrder e (he t'))) (Useed t')),
        Lit (ink a) ((Xseed t').route js sh) γ) :
    ∃ (hdv : IsUnit (v C.P.d))
      (pair : arcSol ≃ Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) cover)
      (w : ∀ t', arcSol → Ink (Useed t').Var) (aux : Sd → L → ℂ_[p]),
      (∀ t' y, aux t' y ≠ 0) ∧
      (∀ t' a, LevelsAt B cover p₀ hp₀ right Y n v χ ξ h (Useed t') (lines.coverBase t') hE
        eJ eL t err Δ hd E₁ z' (w t' a) (aux t') hdv pair a) ∧
      ∀ (t' : Sd) (a : arcSol) {r : ℕ} {Z : Type} (js : Fin (r + 1) → Jᵣ t')
        (sh : Fin (r + 1) → Equiv.Perm Z)
        (γ : ((Xseed t').route js sh).Markings
          ((((Xseed t').levelAt χ a (lines.line t').cusp_mem ((F t').level (levels t'))
            ((F t').reduces (h₀ t') (hb t'))).withOrder e (he t'))) (Useed t')),
        Lit (w t' a) ((Xseed t').route js sh) γ := by
  obtain ⟨hdv, pair, hp⟩ := hP
  choose w hw using hink
  choose aux haux hL using fun t' =>
    hp (Useed t') (lines.coverBase t') (seed_base_sigma lines F t' (b₀ t')) (w t') (hw t').1
  exact ⟨hdv, pair, w, aux, haux, hL, fun t' => (hw t').2⟩

end Levels

omit [CharZero k] [Finite σ] [IsAlgClosed k]
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)] [∀ t, Fintype (Jᵣ t)]
  [∀ t, DecidableEq (Jᵣ t)] in
/-- **The common point at a common lift** from a point `qb` indexed by the arc lifts through a
reference bijection `ref`, such as the reference of `JointPairs` at offset zero. Take
`pt o := qb (ref.symm o)`; its left and right restrictions are those of `qb`. The bijection `ref`
is not identified with the outer pairing of the event. -/
theorem ref_point (ref : arcSol ≃ commonSol) (qb : arcSol → ringC →+* qbar)
    (hi : ∀ x, (qb x).comp (fromCover B.plus.toRingHom cover) = χ.comp (ref x).toRingHom)
    (o : commonSol) :
    (qb (ref.symm o)).comp (fromCover B.plus.toRingHom cover) = χ.comp o.toRingHom := by
  rw [hi, ref.apply_symm_apply]

omit [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)] in
/-- A Taylor lift at the arc centre of every arc lift, read through any `φ`. -/
def arcLift (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale) (φ : k →+* qbar)
    (a : arcSol) :
    letI := coverAlgebra B cover right
    Lift k (arcCentre B cover p₀ hp₀ φ a) (some : vars → Option vars) :=
  letI := coverAlgebra B cover right
  haveI := C.P.etale Bᵣ.ring
  haveI := Pullback.cover_etale B.plus.toRingHom cover args het
  Classical.choice (Receiver.exists_lift (k := k) _ _)

omit [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)] in
/-- A Taylor lift with the right axes frozen at any point of the pair cover, for instance at the
conjugated common point `g.comp (pt o)`. -/
def commonLift (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale)
    (q : ringC →+* qbar) :
    letI := coverAlgebra B cover right
    Lift k q (freeze : vars → Option ν.J) :=
  letI := coverAlgebra B cover right
  haveI := C.P.etale Bᵣ.ring
  haveI := Pullback.cover_etale B.plus.toRingHom cover args het
  Classical.choice (Receiver.exists_lift (k := k) _ _)

omit [CharZero k] [IsAlgClosed k] in
/-- The conjugation of an event: `φ = g ∘ χ` for `χ = g⁻¹ ∘ φ`. -/
theorem event_conj (g : qbar ≃ₐ[ℚ] qbar) (φ : k →+* qbar) :
    φ = g.toRingEquiv.toRingHom.comp (g.symm.toRingEquiv.toRingHom.comp φ) := by
  ext x
  simp

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
