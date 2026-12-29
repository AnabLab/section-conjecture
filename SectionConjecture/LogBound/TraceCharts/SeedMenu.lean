import SectionConjecture.LogBound.TraceCharts.SeedLetters
import SectionConjecture.LogBound.TraceCharts.SeedTables
import SectionConjecture.LogBound.TraceCharts.IssuedMenu

/-!
# A single menu of prices for every realization of the issued letters of the seeds

Trchoice 34–60 and trmean 190–222. This is the per-seed form of
`BlockModel.issued_menu`. A moving price is chosen for each position and
letter, and the reference seeds have one price per window and letter.
Both families are fixed before the thermal observation or any choice of
embedding. Every letter is read on the line of its own seed, and all
charts use the root order `e₀`. The cusp order test is therefore the
single equation `Hs.e Hs.jc = e₀`, the same for all seeds and levels.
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

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver
open OperandLetters OperandSheets PlacementMean CostedLists MarkedCatalogue

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W) (levels : S → ℕ)
  [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
  {w₀ b₀ N₀ d₀ : ℕ} (h₀ : 1 ≤ b₀) {X : Type} [Fintype X]
  {bank : Scored.Bank X} {D₁ : Design}
  (t : Fin w₀ → D₁.I → a.WindowLetter F levels e₀ he₀ h₀ N₀ d₀ bank.Leg)
  {k₁ A₁ X₁ I₂ : Type} [Field k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₂] {η : X₁ → Option I₂}
  (π : C.P.Cover B.ring →+* A₁)
  {Z : Type} [Fintype Z] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes Z}
  (u₁ : Axes.Inputs d₁ E₁ I₂)
  {c₁ : RowLaws.Parameters} {Row μ : Type} (order : Row ≃ μ × Fin w₀)
  (mark : μ → AtOrder.joint a F levels e₀ he₀ →+* qbar)
  (p₁ : μ → A₁ →+* qbar)
  (L₁ : ∀ t, Receiver.Lift k₁ (p₁ t) η)
  (Hs : HSlots (c₁.ordinary + c₁.privateDim) d₀)
  (ψ : Z ↪ Hs.L) (ψ' : Unit ↪ Hs.L)
  {ink : ∀ i : Row, ∀ c : D₁.I,
    Ink ((a.line (t (order i).2 c).atom.i).seedCoords (F (t (order i).2 c).atom.i) b₀).Var}
  (lit : ∀ i c, (t (order i).2 c).sheet.LitAt e₀ he₀ (mark (order i).1) h₀ (ink i c))

local notation "issue" => a.issuedLetters F levels e₀ he₀ h₀ (bank := bank) (D₁ := D₁)
  (c₁ := c₁) t π u₁ order mark p₁ L₁ Hs ψ ψ' lit

open HSlots
open CompositeHeights (Airy)

variable [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [NeZero N₀] [NeZero d₀]

local notation "Addr" => Row × D₁.I
local notation "atW" z => (Prod.snd (order (Prod.fst z)))
local notation "atL" z => (Prod.fst (order (Prod.fst z)))
local notation "atA" z => (t (atW z) (Prod.snd z))

open Scales PriceBounds

variable (rate : Airy qbar) (n₁ : ℕ) (T₁ : Option Nat.Primes → Finset Z)
  (hT : ∀ p, T₁ p ⊆ d₁.free)
  (fit : ∀ i c, (t (order i).2 c).sheet.Fitted e₀ he₀ (mark (order i).1) h₀
    (L₁ (order i).1) π u₁ (ink i c) (Hs.e ∘ ψ) rate n₁ T₁)
  (seedFit : ∀ w c, (t w c).seed.r.Fit
    ((a.line (t w c).atom.i).seedMarked (he₀ (t w c).atom.i) h₀ (t w c).atom.hi (t w c).atom.v))
  (r r' : Fin w₀ → D₁.I → ℕ)

set_option maxHeartbeats 400000 in
/-- Fix the menu and its cutoff first. The menu membership tests use only
the algebraic data, independently of all actions, shear permutations, port
sets and degrees. The same two fares give the entries, offsets and storage
of the actual order. -/
theorem issued_menu {c₀ l₀ κ b : ℕ} {F₁ C₀ : ℝ} {menu : FareMenu Z}
    (ready : menu.Ready c₀ l₀ F₁ κ b C₀) :
    let movingAt := (fun z : Addr => a.sampledTable F levels e₀ he₀ (mark (atL z)) h₀ (L₁ (atL z))
        π u₁ (atA z).atom.i (atA z).atom.hi (w := ink (Prod.fst z) (Prod.snd z))
        (e := Hs.e ∘ ψ) (B₁ := rate) (n₁ := n₁) (T₁ := T₁)
        (lit (Prod.fst z) (Prod.snd z)) (fit (Prod.fst z) (Prod.snd z)) hT)
    ∀ (_inM : ∀ z : Addr, (movingAt z) ∈ Set.range menu.moving)
    (_inS : ∀ w c, ((t w c).seed.table (seedFit w c)).toSeedBase ∈ Set.range menu.seed)
    (_hκ : ψ d₁.cusp = Hs.jc) (_hκ' : ψ' () = Hs.jc)
    (_root : (Hs.e Hs.jc).val = e₀.val)
    (_cover : ∀ i c, (t (order i).2 c).sheet.InField e₀ he₀ (mark (order i).1) h₀
      (L₁ (order i).1) π u₁ (Set.range Hs.ι))
    (_seedField : ∀ w c i y j, (((t w c).seed.γ i).1 y).coeff j ∈ Set.range Hs.ι)
    (_jets : ∀ w c, (t w c).atom.m = r w c * (t w c).atom.d)
    (_jets' : ∀ w c, (t w c).seed.m = r' w c * (t w c).seed.D)
    (_walks : ∀ w c, (t w c).atom.l ≤ l₀ ∧ r w c ≤ c₀)
    (_seeds : ∀ w c, (t w c).seed.r.n ≤ l₀ ∧ r' w c ≤ c₀)
    (_depth : Hs.S Hs.jc ≤ C₀ * κ)
    {v : RowLaws.Parameters} {band : Band} {m₁ : ℕ} (P₁ : ProgramModes v band m₁ κ)
    (x : band.ProgramMode m₁) (hb : P₁.orders.start ≤ b) (j : ℕ)
    (_degree : ∀ w c, (t w c).atom.d = 2 ^ (P₁.cutoffs x hb j).moving)
    (_degree' : ∀ w c, (t w c).seed.D = 2 ^ (P₁.cutoffs x hb j).moving),
    let m := fun z : Addr => (movingAt z).price (atA z).sheet.walk (r (atW z) z.2)
    let s := fun w c => ((t w c).seed.table (seedFit w c)).price (r' w c)
    let moving := fun z : Addr =>
      (m z).budget Hs.ι (Hs.e ∘ ψ) d₁.cusp (atA z).atom.l
        (r (atW z) z.2) (atA z).atom.d
    let stationary := fun w c =>
      (s w c).budget Hs.ι (Hs.e ∘ ψ') () (t w c).seed.r.n (r' w c) (t w c).seed.D
    let pm := fun z : Addr => (moving z).rename ψ Hs.e
    let ps := fun z : Addr => (stationary (atW z) z.2).rename ψ' Hs.e
    (∀ z, (m z).Capped F₁) ∧ (∀ w c, (s w c).Capped F₁) ∧
    (∀ z : Addr, (m z).zeros = T₁ ∧
      let W := (a.line (atA z).atom.i).seedCoords (F (atA z).atom.i) b₀
      let lift := L₁ (atL z)
      (m z).ink = (u₁.plug (lift.increments W (π.comp (a.coverBase (atA z).atom.i)))).after I₂
        (ink z.1 z.2) (lift.feasible W (π.comp (a.coverBase (atA z).atom.i))).lowest rate n₁ T₁) ∧
    (∀ z : Addr, Stored Hs.ι (moving z)
      ((atA z).sheet.formal e₀ he₀ (mark (atL z)) h₀ (L₁ (atL z)) π u₁ (lit z.1 z.2))) ∧
    (∀ w c, Stored Hs.ι (stationary w c) (t w c).seed.series) ∧
    (∀ i c, ((pm (i, c)).merge (ps (i, c))).Carries
      ((issue i c).leaf.point Hs.js Hs.jc N₀ d₀ Hs.ι Hs.hζ)) ∧
    EntryCosts pm Hs.S Hs.jc κ b j (5 * seedRate C₀ c₀ l₀) ∧
    EntryCosts ps Hs.S Hs.jc κ b j (5 * seedRate C₀ c₀ l₀) := by
  intro movingAt inM inS hκ hκ' root cover seedField jets jets' walks seeds depth v band m₁ P₁ x
    hb j degree degree' m s moving stationary pm ps
  have cm (z : Addr) : (m z).Capped F₁ :=
    ready.1.moving _ (inM z) (walks (atW z) z.2).1 (atA z).sheet.walk _
      (walks (atW z) z.2).2
  have cs (w c) : (s w c).Capped F₁ :=
    ready.1.seed ((t w c).seed.table (seedFit w c)) (inS w c) _ (seeds w c).2
  have hm (z : Addr) : Stored Hs.ι (moving z)
      ((atA z).sheet.formal e₀ he₀ (mark (atL z)) h₀ (L₁ (atL z)) π u₁ (lit z.1 z.2)) :=
    (atA z).sheet.table_stored (mark (atL z)) h₀ (L₁ (atL z)) π u₁
      (lit z.1 z.2) (fit z.1 z.2) hT _ (jets (atW z) z.2) Hs.ι (cover z.1 z.2)
  have hs (w c) : Stored Hs.ι (stationary w c) (t w c).seed.series :=
    (t w c).seed.table_stored (seedFit w c) _ (jets' w c) Hs.ι (Hs.e ∘ ψ')
      ((congrArg Hs.e hκ').trans ((t w c).cusp_order Hs root)) (seedField w c)
  have hC := ready.2.1
  have hp : 0 ≤ 5 * seedRate C₀ c₀ l₀ := by unfold seedRate; positivity
  refine ⟨cm, cs, fun z => ⟨(movingAt z).zeros _ _, (movingAt z).ink _ _⟩,
    hm, hs, ?_, ?_, ?_⟩
  · intro i c
    exact carries_renamed (e := Hs.e) (issue i c) Hs.js Hs.jc Hs.ι Hs.hζ
      (p := moving (i, c)) (s := stationary (order i).2 c) rfl rfl
      (hm (i, c)) (hs (order i).2 c)
  · refine CuspFare.entries Hs.ι d₁.cusp m ψ Hs.e Hs.S Hs.jc hκ
      (fun z => (atA z).atom.l) (fun z => r (atW z) z.2) (fun z => (atA z).atom.d) hp ?_
    intro z
    exact ready.2.2 P₁ x hb j (m z) _ _ _ _ (walks (atW z) z.2).2
      (walks (atW z) z.2).1 (cm z).pole depth (degree (atW z) z.2)
  · refine CuspFare.entries Hs.ι () (fun z : Addr => s (atW z) z.2) ψ' Hs.e Hs.S Hs.jc hκ'
      (fun z => (atA z).seed.r.n) (fun z => r' (atW z) z.2) (fun z => (atA z).seed.D) hp ?_
    intro z
    exact ready.2.2 P₁ x hb j (s (atW z) z.2) _ _ _ _ (seeds (atW z) z.2).2
      (seeds (atW z) z.2).1 (cs (atW z) z.2).pole depth (degree' (atW z) z.2)

end SeedLines
end SectionConjecture.LogBound.TraceCharts
