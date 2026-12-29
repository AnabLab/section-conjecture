import SectionConjecture.LogBound.TraceCharts.SampledTable

/-!
# Fixing the algebraic prices one block at a time

Trchoice 34–60, 89–97. A price for a full diagram depends only on the
marked base, its block and its algebraic substitution. Take one such price
at those indices, preserving the bound above the reserved prime. Later
letters may have arbitrary walks, label types and degrees.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
variable {b₀ : ℕ}

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

open OperandSheets HSlots

variable [Finite J] [Finite Λ₀] {Ω : Type} [Finite Ω] (h₀ : 1 ≤ b₀)
  (mark : Ω → (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  {A₁ X₁ I₁ : Type} [CommRing A₁] [Algebra (MvPolynomial X₁ k) A₁]
  [Algebra.Etale (MvPolynomial X₁ k) A₁]
  [Fintype I₁] {p₁ : Ω → A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : ∀ a, Receiver.Lift k (p₁ a) η)
  (π : C.P.Cover B.ring →+* A₁)
  {Z : Type} [Fintype Z] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes Z}
  (u₁ : Axes.Inputs d₁ E₁ I₁) (e₁ : Z → ℕ+) (B₁ : CompositeHeights.Airy qbar) (n₁ : ℕ)
  (T₁ : Option Nat.Primes → Finset Z) (hT : ∀ p, T₁ p ⊆ d₁.free)
  (small : (Emb qbar → ℝ) → Prop)
  {ι' : Type} [Finite ι'] (seed : ι' → SeedBase)

local notation "U₀" j:max =>
  R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames j) b₀)
local notation "Card" j:max => Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels j)))
local notation "Admitted" => {j : Λ₀ // b₀ ≤ levels j}

/-- The three inputs of issued_menu on the moving side, plus the
distinguished bound on the sum of the lift and diagram slopes. -/
def ListedPrices (menu : FareMenu Z) : Prop :=
  Set.range seed ⊆ Set.range menu.seed ∧
  ∀ (o : Ω) {n d : ℕ} {X : Type} (x : R.SheetLeaf paths frames levels b₀ n d X),
    (e₁ d₁.cusp).val = Card (x.moving.i) →
    ∃ w : Ink (U₀ (x.moving.i)).Var, ∃ hl : x.LitAt (mark o) h₀ w,
    ∃ hf : x.Fitted (mark o) h₀ (L₁ o) π u₁ w e₁ B₁ n₁ T₁,
      small (fun v => ((L₁ o).feasible (U₀ (x.moving.i)) (π.comp R.coverBase)).lowest v + w.s v) ∧
      R.sampledTable paths frames levels (mark o) h₀ (L₁ o) π u₁ x.moving.i x.moving.hi
        (w := w) (e := e₁) (B₁ := B₁) (n₁ := n₁) (T₁ := T₁) hl hf hT ∈ Set.range menu.moving

set_option maxHeartbeats 400000 in
/-- The support only needs the mark and block. Take the subtype where
a suitable price exists. This avoids imposing the root-order equality
on unused blocks of the joint tensor. -/
theorem list_prices
    (price : ∀ (o : Ω) {n d : ℕ} {X : Type} (x : R.SheetLeaf paths frames levels b₀ n d X),
      (e₁ d₁.cusp).val = Card (x.moving.i) →
      ∃ w : Ink (U₀ (x.moving.i)).Var, x.LitAt (mark o) h₀ w ∧
        x.Fitted (mark o) h₀ (L₁ o) π u₁ w e₁ B₁ n₁ T₁ ∧
        small (fun v => ((L₁ o).feasible (U₀ (x.moving.i)) (π.comp R.coverBase)).lowest v + w.s v)) :
    ∃ menu, R.ListedPrices paths frames levels h₀ mark L₁ π u₁ e₁ B₁ n₁ T₁ hT small seed menu := by
  let W (a : Admitted) := U₀ (a.val)
  let M (o : Ω) (a : Admitted) :=
    R.marked (frames a.val) h₀ a.property ((xb (mark o)).comp R.coverBase)
  let L (o : Ω) (a : Admitted) := ((L₁ o).feasible (W a) (π.comp R.coverBase)).lowest
  let s (o : Ω) (a : Admitted) := u₁.plug ((L₁ o).increments (W a) (π.comp R.coverBase))
  let D (a : Admitted) := R.spread (BlockFrames.level (frames a.val) b₀)
  let Good (o : Ω) (a : Admitted) : Prop :=
    ∃ w : Ink (W a).Var,
      (∀ {l : ℕ} {Y₀ : Type} (j : Fin (l + 1) → J) (sh : Fin (l + 1) → Equiv.Perm Y₀)
        (γ : ((D a).route j sh).Markings (M o a) (W a)), Lit w ((D a).route j sh) γ) ∧
      (s o a).Fits (rootOrders (M o a) (W a)) e₁ none w ((s o a).after I₁ w (L o a) B₁ n₁ T₁) ∧
      small (fun v => L o a v + w.s v)
  let Key := {a : Ω × Admitted // Good a.1 a.2}
  let menu : FareMenu Z := {
    A := Key
    B := ι'
    moving := fun a => R.sampledTable paths frames levels (mark a.val.1) h₀ (L₁ a.val.1)
      π u₁ a.val.2.val a.val.2.property (w := a.property.choose)
      (e := e₁) (B₁ := B₁) (n₁ := n₁) (T₁ := T₁)
      a.property.choose_spec.1 a.property.choose_spec.2.1 hT
    seed := seed }
  refine ⟨menu, Set.Subset.rfl, ?_⟩
  intro o n d X x hc
  let a : Key := ⟨(o, ⟨x.moving.i, x.moving.hi⟩), price o x hc⟩
  exact ⟨a.property.choose, a.property.choose_spec.1, a.property.choose_spec.2.1,
    a.property.choose_spec.2.2, a, rfl⟩

variable {R paths frames levels h₀ mark L₁ π u₁ e₁ B₁ n₁ T₁ hT small seed}

omit [Finite Λ₀] [Finite Ω] [Finite ι'] in
/-- Reindex the same choices at the positions of an arbitrary later order.
Use the resulting ink and lit for issuedLetters, and fit and mem for
issued_menu. -/
theorem ListedPrices.at_order {menu : FareMenu Z}
    (h : R.ListedPrices paths frames levels h₀ mark L₁ π u₁ e₁ B₁ n₁ T₁ hT small seed menu)
    {A₂ I₂ X : Type} {n d : ℕ}
    (o : A₂ → Ω) (a : A₂ → I₂ → R.SheetLeaf paths frames levels b₀ n d X)
    (hc : ∀ i j, (e₁ d₁.cusp).val = Card ((a i j).moving.i)) :
    ∃ w : ∀ (i : A₂) (j : I₂), Ink (U₀ ((a i j).moving.i)).Var,
    ∃ hl : ∀ i j, (a i j).LitAt (mark (o i)) h₀ (w i j),
    ∃ hf : ∀ i j, (a i j).Fitted (mark (o i)) h₀ (L₁ (o i)) π u₁ (w i j) e₁ B₁ n₁ T₁,
      (∀ i j, small (fun v =>
        ((L₁ (o i)).feasible (U₀ ((a i j).moving.i)) (π.comp R.coverBase)).lowest v + (w i j).s v)) ∧
      ∀ z : A₂ × I₂, R.sampledTable paths frames levels (mark (o z.1)) h₀ (L₁ (o z.1)) π u₁
        (a z.1 z.2).moving.i (a z.1 z.2).moving.hi (w := w z.1 z.2)
        (e := e₁) (B₁ := B₁) (n₁ := n₁) (T₁ := T₁) (hl z.1 z.2) (hf z.1 z.2) hT ∈
          Set.range menu.moving := by
  choose ink lit fit keep mem using fun (i : A₂) (j : I₂) => h.2 (o i) (a i j) (hc i j)
  exact ⟨ink, lit, fit, keep, fun z => mem z.1 z.2⟩

end BlockModel
end SectionConjecture.LogBound.TraceCharts
end
