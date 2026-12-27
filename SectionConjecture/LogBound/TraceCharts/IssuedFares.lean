import SectionConjecture.LogBound.TraceCharts.WindowSeed
import SectionConjecture.LogBound.TraceCharts.LetterFares

/-!
# The two budget families of one issued order

Trchoice 34–60, trmean 190–222. Choose a moving price for each position and
letter. The reference seeds have one price per window and letter. Both
families are fixed before the thermal observation or any choice of embedding.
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

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

open OperandLetters OperandSheets PlacementMean CostedLists MarkedCatalogue
variable {w₀ b₀ N₀ d₀ : ℕ} (h₀ : 1 ≤ b₀) {X : Type} [Fintype X]
  {bank : Scored.Bank X} {D₁ : Design}
  (t : Fin w₀ → D₁.I → R.WindowLetter paths frames levels h₀ N₀ d₀ bank.Leg)
variable [Fintype Λ₀] [Fintype J]
variable {k₁ A₁ X₁ I₂ : Type} [Field k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₂] {η : X₁ → Option I₂}
  (π : C.P.Cover B.ring →+* A₁)
  {Z : Type} [Fintype Z] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes Z}
  (u₁ : Axes.Inputs d₁ E₁ I₂)

variable {c₁ : RowLaws.Parameters} {μ : Type} (order : Fin (R.sheetCount paths frames levels w₀) ≃ μ × Fin w₀)
  (mark : μ → (⨂[C.P.Cover B.ring] t : Λ₀ × J, R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (p₁ : μ → A₁ →+* qbar)
  (L₁ : ∀ t, Receiver.Lift k₁ (p₁ t) η)
  (Hs : HSlots (c₁.ordinary + c₁.privateDim) d₀)
  (ψ : Z ↪ Hs.L) (ψ' : Unit ↪ Hs.L)
  {ink : ∀ i : Fin (R.sheetCount paths frames levels w₀), ∀ c : D₁.I,
    Ink (R.M.D.coords R.M.line R.M.cusp
      ((frames (t (order i).2 c).atom.i).level b₀)).Var}
  (lit : ∀ i c, (t (order i).2 c).sheet.LitAt (mark (order i).1) h₀ (ink i c))
local notation "issue" => R.issuedLetters paths frames levels h₀ (bank := bank) (D₁ := D₁) (c₁ := c₁)
  t π u₁ order mark p₁ L₁ Hs ψ ψ' lit

open HSlots
open CompositeHeights (Airy)

variable [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [NeZero N₀] [NeZero d₀]

local notation "Addr" => Fin (R.sheetCount paths frames levels w₀) × D₁.I
local notation "atW" z => (Prod.snd (order (Prod.fst z)))
local notation "atL" z => (Prod.fst (order (Prod.fst z)))
local notation "atA" z => (t (atW z) (Prod.snd z))

set_option maxHeartbeats 400000 in
/-- Store both actual series. The final two numerical tests use only the
charged pole counts and the physical cusp depth. Use the same theorem at
the full axes and again at the ordinary axes. -/
theorem issued_fares
    (hκ : ψ d₁.cusp = Hs.jc) (hκ' : ψ' () = Hs.jc)
    (root : ∀ w c, (Hs.e Hs.jc).val =
      Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (t w c).atom.i))))
    (rate : Airy qbar) (n₁ : ℕ) (T₁ : Option Nat.Primes → Finset Z)
    (hT : ∀ p, T₁ p ⊆ d₁.free)
    (fit : ∀ i c, (t (order i).2 c).sheet.Fitted (mark (order i).1) h₀
      (L₁ (order i).1) π u₁ (ink i c) (Hs.e ∘ ψ) rate n₁ T₁)
    (cover : ∀ i c, (t (order i).2 c).sheet.InField (mark (order i).1) h₀
      (L₁ (order i).1) π u₁ (Set.range Hs.ι))
    (seedFit : ∀ w c, (t w c).seed.r.Fit
      (R.marked (frames (t w c).atom.i) h₀ (t w c).atom.hi (t w c).atom.v))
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
      let W := R.M.D.coords R.M.line R.M.cusp ((frames (atA z).atom.i).level b₀)
      let lift := L₁ (atL z)
      (m z).ink = (u₁.plug (lift.increments W (π.comp R.coverBase))).after I₂ (ink z.1 z.2)
        (lift.feasible W (π.comp R.coverBase)).lowest rate n₁ T₁) ∧
    (∀ z : Addr, Stored Hs.ι (moving z)
      ((atA z).sheet.formal (mark (atL z)) h₀ (L₁ (atL z)) π u₁ (lit z.1 z.2))) ∧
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
    (atA z).sheet.moving_fare (mark (atL z)) h₀ (L₁ (atL z)) π u₁
      (lit z.1 z.2) (fit z.1 z.2) hT _ (jets _ _)
  choose s _ _ h₂ using fun w c => (t w c).seed.fare (seedFit w c) _ (jets' w c)
  refine ⟨m, s, ?_⟩
  intro moving stationary pm ps
  have hm (z : Addr) := h₁ z Hs.ι (cover z.1 z.2)
  have hs (w c) : Stored Hs.ι (stationary w c) (t w c).seed.series :=
    h₂ w c Hs.ι (Hs.e ∘ ψ')
      ((congrArg Hs.e hκ').trans ((t w c).cusp_order Hs (root w c))) (seedField w c)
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

end BlockModel
end SectionConjecture.LogBound.TraceCharts
end
