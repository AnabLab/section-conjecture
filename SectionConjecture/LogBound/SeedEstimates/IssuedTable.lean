import SectionConjecture.LogBound.SeedEstimates.SpreadStops
import SectionConjecture.LogBound.SeedEstimates.IssuedWire
import SectionConjecture.LogBound.SeedEstimates.TablePoint

/-!
# The original issued wire at a level of the named frame

Trmark 187–220. The sheet assignment on the entire vertex set
determines the markings, including on repetitions and at the two
ends. Read the level with the positions of the original traversal.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open SAV AV Vertical TorusCharts TraceCharts
open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open HodgeBounds.FourierGates
open HodgeBounds.CompositeHeights (Airy)
open Transport VolumeComparison Puiseux MarkedCharts MovingGates
open RootedSweep HallFrames Groups

variable {k : Type} [Field k] {G : AbVar k} {g N : ℕ} {U₀ : Universal G g}
    {U : ScalarOpen U₀.family} {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} {S : Bottom} {W : Coords S}
    {I Q : Type} [Fintype I] [DecidableEq I] {b : Option Bool → H.ring}
    {hole : Q → H.ring} {q₀ : Q}
    {sep : ∀ x : H.Fibre, ∀ e q, e ≠ none ∨ q ≠ q₀ → x (b e) ≠ x (hole q)}
    {σ : k →+* ℂ} {O : OriginChart G} {r₀ : U₀.family.Normalized O}
    {ι : Type} {z₀ : ι → O.R}
    {J : Hall} {C : Cage J} {Y : VariationTuple}
    {A₀ : TensorPresentation Y I} {arm : ∀ j, Pass C.W (Y.U j)}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J.Pt}
    {p : Placement C P (fun x => (π x).toRingHom)}
    {m det bound : ℕ} {F : NamedFrame A₀ arm p m det bound}
    {y : H.Fibre → P.Y} {a : ∀ j, PathDesign F.block.gen (y j)}
    (u : SelectedTour b hole q₀ sep σ r₀ z₀ (B := fun _ => F.block) (y := y) a)
    (X : OverSpread S W u.R) {M : MarkedChart S}
    (hr : (X.route (word u.order) (fun _ => Equiv.refl Unit)).Fit M)
    (g₀ : Vertex I u.m → M.G) (w : MovingGates.Ink W.Var)
    (lit : ∀ γ : (X.route (word u.order) (fun _ => Equiv.refl Unit)).Markings M W,
      Lit w (X.route (word u.order) (fun _ => Equiv.refl Unit)) γ)
    {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] {d : Axes A}
    {K₀ : IntermediateField ℚ qbar} (v : Axes.Inputs d K₀ E) (f : Axes.Increments W E)
    (e : A → ℕ+) (c B : Airy qbar) (n : ℕ) (R : Option Nat.Primes → Finset A)
    (hf : (v.plug f).Fits (rootOrders M W) e none w ((v.plug f).after E w c B n R))
    {ℓ : PrescribedBranch ℂ} (τ : qbar →+* ℂ) (hd : M.e = ℓ.d)
    (depth : A → ℝ) (hs : depth d.sigma = ℓ.S true) (hc : depth d.cusp = ℓ.S false)
    (phase : A → Circle) (jets : ℕ) {K₁ : Region}

/-- The permutations are about to be written by `tupleTable`.
At this stage they have no effect on the position or marking data. -/
def SelectedTour.at_issue (present : Nonempty H.Fibre) (start : X.centre cusp = S.c)
    (zero : hole q₀ = b none) (endpt : X.centre tip = S.C.aux) (h₀ : S.c ∈ S.C.holes)
    {n₁ : ℕ} (level : TableLevel M C (F.levels n₁)) (size : K₁.len ≤ n₁)
    (β : J.A →+* qbar) (origin : β.comp level.base.toRingHom = M.q)
    (ordinary : level.base S.C.aux = C.aux) (at_cusp : level.base S.c = 0) :
    TablePoint F (issuedWire (L := ⟨FI.of I, K₁⟩) X (word u.order) hr g₀
      (issuedLaws M) w lit v f e c B n R hf τ hd depth hs hc phase jets
      (fun _ _ => 1) (fun _ _ _ => 1)) :=
  let tr := u.traversal X present start zero endpt h₀
  { β := β
    n := n₁
    table := level
    size := size
    pos := u.order.pos
    flat := tr.2.2.2.2.1
    origin := origin
    ordinary i := (congrArg level.base (tr.2.2.2.1 i)).trans ordinary
    centre := tr.1
    arc := tr.2.1
    middle := tr.2.2.1
    closed := tr.2.2.2.2.2 M g₀ hr
    hole := h₀
    at_cusp := at_cusp }

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
