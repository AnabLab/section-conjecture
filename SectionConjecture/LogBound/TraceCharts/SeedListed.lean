import SectionConjecture.LogBound.TraceCharts.SeedTables
import SectionConjecture.LogBound.TraceCharts.ListedPrices

/-!
# The moving prices listed before the order, on the joint graph of the seeds

This is the per-seed form of `BlockModel.ListedPrices`, `list_prices` and
`ListedPrices.at_order`. A menu of moving tables is fixed for every mark
and every admitted seed (a seed whose level lies above the bottom). Only
the pairs of a mark and a seed at which a suitable price exists enter
the menu. All charts use the root order `e₀`, so the cusp test is the
single equation `(e₁ d₁.cusp).val = e₀.val` for every seed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver
open OperandSheets HSlots

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W) (levels : S → ℕ)
  [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
  {b₀ : ℕ} {Ω : Type} [Finite Ω] (h₀ : 1 ≤ b₀)
  (mark : Ω → AtOrder.joint a F levels e₀ he₀ →+* qbar)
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

local notation "Admitted" => {j : S // b₀ ≤ levels j}

/-- The three inputs of issued_menu on the moving side, plus the
distinguished bound on the sum of the lift and diagram slopes. -/
def ListedPrices (menu : FareMenu Z) : Prop :=
  Set.range seed ⊆ Set.range menu.seed ∧
  ∀ (o : Ω) {n d : ℕ} {X : Type} (x : a.SheetLeaf F levels b₀ n d X),
    (e₁ d₁.cusp).val = e₀.val →
    ∃ w : Ink ((a.line x.moving.i).seedCoords (F x.moving.i) b₀).Var,
    ∃ hl : x.LitAt e₀ he₀ (mark o) h₀ w,
    ∃ hf : x.Fitted e₀ he₀ (mark o) h₀ (L₁ o) π u₁ w e₁ B₁ n₁ T₁,
      small (fun v => ((L₁ o).feasible ((a.line x.moving.i).seedCoords (F x.moving.i) b₀)
        (π.comp (a.coverBase x.moving.i))).lowest v + w.s v) ∧
      a.sampledTable F levels e₀ he₀ (mark o) h₀ (L₁ o) π u₁ x.moving.i x.moving.hi
        (w := w) (e := e₁) (B₁ := B₁) (n₁ := n₁) (T₁ := T₁) hl hf hT ∈ Set.range menu.moving

set_option maxHeartbeats 400000 in
/-- The support only needs the mark and the seed. Take the subtype where
a suitable price exists, so that seeds which no leaf uses impose no
condition. -/
theorem list_prices
    (price : ∀ (o : Ω) {n d : ℕ} {X : Type} (x : a.SheetLeaf F levels b₀ n d X),
      (e₁ d₁.cusp).val = e₀.val →
      ∃ w : Ink ((a.line x.moving.i).seedCoords (F x.moving.i) b₀).Var,
        x.LitAt e₀ he₀ (mark o) h₀ w ∧
        x.Fitted e₀ he₀ (mark o) h₀ (L₁ o) π u₁ w e₁ B₁ n₁ T₁ ∧
        small (fun v => ((L₁ o).feasible ((a.line x.moving.i).seedCoords (F x.moving.i) b₀)
          (π.comp (a.coverBase x.moving.i))).lowest v + w.s v)) :
    ∃ menu, a.ListedPrices F levels e₀ he₀ h₀ mark L₁ π u₁ e₁ B₁ n₁ T₁ hT small seed menu := by
  let W (i : Admitted) := (a.line i.val).seedCoords (F i.val) b₀
  let M (o : Ω) (i : Admitted) := (a.line i.val).seedMarked (he₀ i.val) h₀ i.property
    ((AtOrder.base a F levels e₀ he₀ (mark o)).comp (a.coverBase i.val))
  let L (o : Ω) (i : Admitted) :=
    ((L₁ o).feasible (W i) (π.comp (a.coverBase i.val))).lowest
  let s (o : Ω) (i : Admitted) :=
    u₁.plug ((L₁ o).increments (W i) (π.comp (a.coverBase i.val)))
  let D (i : Admitted) := (a.line i.val).spread ((F i.val).level b₀)
  let Good (o : Ω) (i : Admitted) : Prop :=
    ∃ w : Ink (W i).Var,
      (∀ {l : ℕ} {Y₀ : Type} (j : Fin (l + 1) → J i.val) (sh : Fin (l + 1) → Equiv.Perm Y₀)
        (γ : ((D i).route j sh).Markings (M o i) (W i)), Lit w ((D i).route j sh) γ) ∧
      (s o i).Fits (rootOrders (M o i) (W i)) e₁ none w ((s o i).after I₁ w (L o i) B₁ n₁ T₁) ∧
      small (fun v => L o i v + w.s v)
  let Key := {a : Ω × Admitted // Good a.1 a.2}
  let menu : FareMenu Z := {
    A := Key
    B := ι'
    moving := fun y => a.sampledTable F levels e₀ he₀ (mark y.val.1) h₀ (L₁ y.val.1)
      π u₁ y.val.2.val y.val.2.property (w := y.property.choose)
      (e := e₁) (B₁ := B₁) (n₁ := n₁) (T₁ := T₁)
      y.property.choose_spec.1 y.property.choose_spec.2.1 hT
    seed := seed }
  refine ⟨menu, Set.Subset.rfl, ?_⟩
  intro o n d X x hc
  let y : Key := ⟨(o, ⟨x.moving.i, x.moving.hi⟩), price o x hc⟩
  exact ⟨y.property.choose, y.property.choose_spec.1, y.property.choose_spec.2.1,
    y.property.choose_spec.2.2, y, rfl⟩

variable {a F levels e₀ he₀ h₀ mark L₁ π u₁ e₁ B₁ n₁ T₁ hT small seed}

omit [Finite Ω] [Finite ι'] in
/-- Reindex the same choices at the positions of an arbitrary later order.
Use the resulting ink and lit for issuedLetters, and fit and mem for
issued_menu. -/
theorem ListedPrices.at_order {menu : FareMenu Z}
    (h : a.ListedPrices F levels e₀ he₀ h₀ mark L₁ π u₁ e₁ B₁ n₁ T₁ hT small seed menu)
    {A₂ I₂ X : Type} {n d : ℕ}
    (o : A₂ → Ω) (x : A₂ → I₂ → a.SheetLeaf F levels b₀ n d X)
    (hc : (e₁ d₁.cusp).val = e₀.val) :
    ∃ w : ∀ (i : A₂) (j : I₂),
      Ink ((a.line (x i j).moving.i).seedCoords (F (x i j).moving.i) b₀).Var,
    ∃ hl : ∀ i j, (x i j).LitAt e₀ he₀ (mark (o i)) h₀ (w i j),
    ∃ hf : ∀ i j, (x i j).Fitted e₀ he₀ (mark (o i)) h₀ (L₁ (o i)) π u₁ (w i j) e₁ B₁ n₁ T₁,
      (∀ i j, small (fun v =>
        ((L₁ (o i)).feasible ((a.line (x i j).moving.i).seedCoords (F (x i j).moving.i) b₀)
          (π.comp (a.coverBase (x i j).moving.i))).lowest v + (w i j).s v)) ∧
      ∀ z : A₂ × I₂, a.sampledTable F levels e₀ he₀ (mark (o z.1)) h₀ (L₁ (o z.1)) π u₁
        (x z.1 z.2).moving.i (x z.1 z.2).moving.hi (w := w z.1 z.2)
        (e := e₁) (B₁ := B₁) (n₁ := n₁) (T₁ := T₁) (hl z.1 z.2) (hf z.1 z.2) hT ∈
          Set.range menu.moving := by
  choose ink lit fit keep mem using fun (i : A₂) (j : I₂) => h.2 (o i) (x i j) hc
  exact ⟨ink, lit, fit, keep, fun z => mem z.1 z.2⟩

end SeedLines
end SectionConjecture.LogBound.TraceCharts
