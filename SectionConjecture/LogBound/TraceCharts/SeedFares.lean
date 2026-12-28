import SectionConjecture.LogBound.TraceCharts.SeedLetters
import SectionConjecture.LogBound.TraceCharts.IssuedFares

/-!
# Storage of the actual series of the issued letters of the seeds

This is the per-seed form of `BlockModel.issued_fares`. Both actual series
are stored: the moving gate of every issued letter and the stationary Tate
seed of every window letter. The final two numerical tests use only the
charged pole counts and the physical cusp depth. Every letter is read on
the line of its own seed and all charts use the root order `e₀`, so the
cusp order test is the single equation `Hs.e Hs.jc = e₀`.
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

set_option maxHeartbeats 400000 in
/-- Store both actual series. The final two numerical tests use only the
charged pole counts and the physical cusp depth. Use the same theorem at
the full axes and again at the ordinary axes. -/
theorem issued_fares
    (hκ : ψ d₁.cusp = Hs.jc) (hκ' : ψ' () = Hs.jc)
    (root : (Hs.e Hs.jc).val = e₀.val)
    (rate : Airy qbar) (n₁ : ℕ) (T₁ : Option Nat.Primes → Finset Z)
    (hT : ∀ p, T₁ p ⊆ d₁.free)
    (fit : ∀ i c, (t (order i).2 c).sheet.Fitted e₀ he₀ (mark (order i).1) h₀
      (L₁ (order i).1) π u₁ (ink i c) (Hs.e ∘ ψ) rate n₁ T₁)
    (cover : ∀ i c, (t (order i).2 c).sheet.InField e₀ he₀ (mark (order i).1) h₀
      (L₁ (order i).1) π u₁ (Set.range Hs.ι))
    (seedFit : ∀ w c, (t w c).seed.r.Fit
      ((a.line (t w c).atom.i).seedMarked (he₀ (t w c).atom.i) h₀ (t w c).atom.hi
        (t w c).atom.v))
    (seedField : ∀ w c i y j, (((t w c).seed.γ i).1 y).coeff j ∈ Set.range Hs.ι)
    (r r' : Fin w₀ → D₁.I → ℕ)
    (jets : ∀ w c, (t w c).atom.m = r w c * (t w c).atom.d)
    (jets' : ∀ w c, (t w c).seed.m = r' w c * (t w c).seed.D) :
    ∃ (m : Addr → CuspFare Z) (s : Fin w₀ → D₁.I → CuspFare Unit),
    let moving := fun z : Addr =>
      (m z).budget Hs.ι (Hs.e ∘ ψ) d₁.cusp (atA z).atom.l
        (r (atW z) z.2) (atA z).atom.d
    let stationary := fun w c =>
      (s w c).budget Hs.ι (Hs.e ∘ ψ') () (t w c).seed.r.n (r' w c) (t w c).seed.D
    let pm := fun z : Addr => (moving z).rename ψ Hs.e
    let ps := fun z : Addr => (stationary (atW z) z.2).rename ψ' Hs.e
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
    ∀ {κ C₁ C₂ : ℝ} {b j : ℕ}, 0 ≤ C₁ → 0 ≤ C₂ →
      (∀ z : Addr, tick b * (5 * (Hs.S Hs.jc *
        ((m z).count (atA z).atom.l (r (atW z) z.2) (atA z).atom.d : ℝ))) ≤
          signal κ j * C₁) →
      (∀ w c, tick b * (5 * (Hs.S Hs.jc *
        ((s w c).count (t w c).seed.r.n (r' w c) (t w c).seed.D : ℝ))) ≤
          signal κ j * C₂) →
      EntryCosts pm Hs.S Hs.jc κ b j C₁ ∧ EntryCosts ps Hs.S Hs.jc κ b j C₂ := by
  choose m hz hi h₁ using fun z : Addr =>
    (atA z).sheet.moving_fare e₀ he₀ (mark (atL z)) h₀ (L₁ (atL z)) π u₁
      (lit z.1 z.2) (fit z.1 z.2) hT _ (jets _ _)
  choose s _ _ h₂ using fun w c => (t w c).seed.fare (seedFit w c) _ (jets' w c)
  refine ⟨m, s, ?_⟩
  intro moving stationary pm ps
  have hm (z : Addr) := h₁ z Hs.ι (cover z.1 z.2)
  have hs (w c) : Stored Hs.ι (stationary w c) (t w c).seed.series :=
    h₂ w c Hs.ι (Hs.e ∘ ψ')
      ((congrArg Hs.e hκ').trans ((t w c).cusp_order Hs root)) (seedField w c)
  refine ⟨fun z => ⟨hz z, hi z⟩, hm, hs, ?_, ?_⟩
  · intro i c
    exact carries_renamed (e := Hs.e) (issue i c) Hs.js Hs.jc Hs.ι Hs.hζ
      (p := moving (i, c)) (s := stationary (order i).2 c) rfl rfl
      (hm (i, c)) (hs (order i).2 c)
  · intro κ C₁ C₂ b j hc hd h₁' h₂'
    exact ⟨CuspFare.entries Hs.ι d₁.cusp m ψ Hs.e Hs.S Hs.jc hκ
        (fun z => (atA z).atom.l) (fun z => r (atW z) z.2) (fun z => (atA z).atom.d) hc h₁',
      CuspFare.entries Hs.ι () (fun z : Addr => s (atW z) z.2) ψ' Hs.e Hs.S Hs.jc hκ'
        (fun z => (atA z).seed.r.n) (fun z => r' (atW z) z.2) (fun z => (atA z).seed.D)
        hd (fun z => h₂' (atW z) z.2)⟩

end SeedLines
end SectionConjecture.LogBound.TraceCharts
