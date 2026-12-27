import SectionConjecture.LogBound.TraceCharts.ListedShot
import SectionConjecture.LogBound.PriceChange.WireAllowance

/-!
# Repeated moving shots of a single H label

Trchoice 34–60 and 89–104. Price the diagram and the inverse once over
each base lift and admissible block. Keep the pointwise comparison in the
table so that all later choices, including the repeated markings of that
lift in different windows, can use the same allowance.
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

variable [Finite J] {Ω Γ : Type} (h₀ : 1 ≤ b₀)
  (mark : Ω → (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (lift : Ω → Γ) {A₁ X₁ I₁ : Type} [CommRing A₁] [Algebra (MvPolynomial X₁ k) A₁]
  [Algebra.Etale (MvPolynomial X₁ k) A₁]
  [Fintype I₁] {p₁ : Γ → A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : ∀ a, Receiver.Lift k (p₁ a) η)
  (π : C.P.Cover B.ring →+* A₁)
  {Z : Type} [Fintype Z] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes Z}
  (u₁ : Axes.Inputs d₁ E₁ I₁) (e₁ : Z → ℕ+) (B₁ : CompositeHeights.Airy qbar) (n₁ : ℕ)
  (T₁ : Option Nat.Primes → Finset Z) (hT : ∀ p, T₁ p ⊆ d₁.free)
  (test : (Emb qbar → ℝ) → Prop)
  {ι' : Type} (seed : ι' → SeedBase)

open SeedEstimates.ArchSlice Schanuel.Presentation Schanuel.Circuit
open DiagramBounds Seating Arena SeedCompilation Transport Adapter
open Construction BoundaryCosts LeafGates
open scoped Grid Alphabet

open CompositeHeights (Airy)

private theorem pool_by_lift {Γ Λ : Type} [Finite Γ] [Finite Λ]
    (ok : Λ → Prop) (cost : Γ → {i // ok i} → Airy qbar)
    {cap : ℝ} (hc : 0 ≤ cap) (hs : ∀ j i, Emb.Budget (cost j i).val cap) :
    ∃ major : Airy qbar,
      Emb.Budget major.val ((Nat.card Γ : ℝ) * Nat.card Λ * cap) ∧
      ∀ j i v, cost j i v ≤ major v := by
  let Key := Γ × {i // ok i}
  let := Fintype.ofFinite Key
  let w (z : Key) := cost z.1 z.2
  have hc' : Nat.card Key ≤ Nat.card Γ * Nat.card Λ := by
    rw [← Nat.card_prod]
    let f (z : Key) : Γ × Λ := (z.1, z.2.val)
    apply Nat.card_le_card_of_injective f
    exact fun _ _ e => Prod.ext (congrArg (fun y : Γ × Λ => y.1) e)
      (Subtype.ext (congrArg Prod.snd e))
  refine ⟨Airy.joint Finset.univ w, ?_, fun j i v =>
    Airy.le_joint Finset.univ w v (Finset.mem_univ (j, i))⟩
  have hb := Emb.Budget.sum (s := Finset.univ) (f := fun z : Key => (w z).val)
    (a := fun _ => cap) (fun z _ => hs z.1 z.2)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hb
  exact hb.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hc') hc)

local notation "U₀" i:max =>
  R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
local notation "Card" i:max => Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels i)))

set_option maxHeartbeats 400000 in
/-- The only reading needed for a diagram price is the one on the base.
The inverse uses the prescribed lift there. The extra test is retained on
the original cost at this lift, including at the reserved prime. -/
theorem repeated_menu [Finite Γ] [Finite Λ₀] [Finite Ω] [Finite ι']
    (base : Γ → C.P.Cover B.ring →+* qbar) (hx : ∀ o, xb (mark o) = base (lift o))
    {invCap frameCap : ℝ} (hcap : 0 ≤ invCap + frameCap)
    (inverse : ∀ (j : Γ) (i : Λ₀), b₀ ≤ levels i → (e₁ d₁.cusp).val = Card i →
      Emb.Budget (((L₁ j).feasible (U₀ i) (π.comp R.coverBase)).lowest).val invCap)
    (entry : ∀ (j : Γ) (i : Λ₀) (hi : b₀ ≤ levels i), (e₁ d₁.cusp).val = Card i →
      ∃ w : Ink (U₀ i).Var,
        (∀ {l : ℕ} {Y₀ : Type} (pr : Fin (l + 1) → J) (sh : Fin (l + 1) → Equiv.Perm Y₀)
          (γ : ((R.spread ((frames i).level b₀)).route pr sh).Markings
            (R.marked (frames i) h₀ hi ((base j).comp R.coverBase)) (U₀ i)),
          Lit w ((R.spread ((frames i).level b₀)).route pr sh) γ) ∧
        test (fun v => ((L₁ j).feasible (U₀ i) (π.comp R.coverBase)).lowest v + w.s v) ∧
        Emb.Budget w.s.val frameCap)
    (fit : ∀ (o : Ω) {n d : ℕ} {X : Type} (x : R.SheetLeaf paths frames levels b₀ n d X),
      (e₁ d₁.cusp).val = Card (x.moving.i) → ∀ w : Ink (U₀ (x.moving.i)).Var,
      test (fun v =>
        ((L₁ (lift o)).feasible (U₀ (x.moving.i)) (π.comp R.coverBase)).lowest v + w.s v) →
      x.Fitted (mark o) h₀ (L₁ (lift o)) π u₁ w e₁ B₁ n₁ T₁) :
    ∃ major : Airy qbar,
      Emb.Budget major.val ((Nat.card Γ : ℝ) * Nat.card Λ₀ * (invCap + frameCap)) ∧
      ∃ menu, R.ListedPrices paths frames levels h₀ mark (fun o => L₁ (lift o))
        π u₁ e₁ B₁ n₁ T₁ hT (fun f => (∀ v, f v ≤ major v) ∧ test f) seed menu := by
  let ok (i : Λ₀) := b₀ ≤ levels i ∧ (e₁ d₁.cusp).val = Card i
  choose w hw using fun (j : Γ) (i : {i // ok i}) => entry j i.val i.property.1 i.property.2
  let cost (j : Γ) (i : {i // ok i}) : Airy qbar :=
    ((L₁ j).feasible (U₀ (i.val)) (π.comp R.coverBase)).lowest + (w j i).s
  obtain ⟨major, budget, bound⟩ :=
    pool_by_lift ok cost hcap (fun j i =>
      (inverse j i.val i.property.1 i.property.2).add (hw j i).2.2)
  refine ⟨major, budget, R.list_prices paths frames levels h₀ mark (fun o => L₁ (lift o))
    π u₁ e₁ B₁ n₁ T₁ hT (fun f => (∀ v, f v ≤ major v) ∧ test f) seed ?_⟩
  intro o n' d' X x hc
  let i : {i // ok i} := ⟨x.moving.i, x.moving.hi, hc⟩
  have htest := (hw (lift o) i).2.1
  refine ⟨w (lift o) i, ?_, fit o x hc _ htest, bound (lift o) i, htest⟩
  unfold SheetLeaf.LitAt
  rw [hx o]
  exact (hw (lift o) i).1

variable {R paths frames levels h₀ mark lift L₁ π u₁ e₁ B₁ n₁ T₁ hT test seed}

set_option maxHeartbeats 400000 in
/-- One allowance before the choice of registered shots, the branch and
the occurrence. Use the joint allowance of #4275. -/
theorem repeated_shots {major : Airy qbar} {menu : FareMenu Z}
    (prices : R.ListedPrices paths frames levels h₀ mark (fun o => L₁ (lift o))
      π u₁ e₁ B₁ n₁ T₁ hT (fun f => (∀ v, f v ≤ major v) ∧ test f) seed menu)
    {κ d₀ H₀ T₀ : ℝ} (hk : 1 ≤ κ) (hd : 0 ≤ d₀)
    (hm : Emb.Budget major.val H₀) (ha : Emb.Budget B₁.val T₀)
    (hg : geo (fun _ : I₁ => 1) (fun _ => 1) ≤ d₀) (hn : (n₁ : ℝ) ≤ κ ^ 2)
    (joint : ∀ (m b : Airy qbar) {k d H T : ℝ}, 1 ≤ k → 0 ≤ d →
      Emb.Budget m.val H → Emb.Budget b.val T →
      ∃ P : Airy qbar, Emb.Budget P.val (T + (H + 1 + d + 2 * (1 + Real.log k))) ∧
        ∀ {X I : Type} [Fintype I] (w : Ink X) (C B : Airy qbar) (n : ℕ),
          geo (fun _ : I => 1) (fun _ => 1) ≤ d → (n : ℝ) ≤ k ^ 2 →
          (∀ v, C v + w.s v ≤ m v) → (∀ v, B v ≤ b v) →
          ∀ v, newRate I w C B n v ≤ P v) :
    ∃ pay : Airy qbar, Emb.Budget pay.val (T₀ + (H₀ + 1 + d₀ + 2 * (1 + Real.log κ))) ∧
    ∀ {Ψ : Type} {band : Ψ → TensorBand}
      (f : ∀ j, R.BeltSource paths frames levels b₀ (band j)),
      (∀ j, (e₁ d₁.cusp).val = Card ((f j).i)) →
      ∀ (e : Z → ℕ+), e = e₁ → ∀ (ℓ : PrescribedBranch ℂ), e₁ d₁.cusp = ℓ.d →
      ∀ o : Ω, ∃ a : ∀ j, R.ShotPrice paths frames levels (mark o) (f j).i h₀
        (f j).hi (L₁ (lift o)) π u₁ e ℓ,
        ∀ j, (a j).slots = T₁ ∧ (a j).lifts = B₁ ∧ (a j).degree = n₁ ∧
          (a j).change = ((L₁ (lift o)).feasible (U₀ ((f j).i)) (π.comp R.coverBase)).lowest ∧
          test (fun v => (a j).change v + (a j).ink.s v) ∧
          ∀ v, newRate I₁ (a j).ink (a j).change (a j).lifts (a j).degree v ≤ pay v := by
  obtain ⟨pay, hp, hall⟩ := joint major B₁ hk hd hm ha
  refine ⟨pay, hp, ?_⟩
  intro Ψ band f hc e he ℓ hℓ o
  choose a h using fun j =>
    listed_shot (L₁ := fun o => L₁ (lift o)) (p₁ := fun o => p₁ (lift o))
      (f j) prices o e he (hc j) hℓ
  refine ⟨a, ?_⟩
  intro j
  obtain ⟨slots, arc, deg, change, localBound, kept⟩ := h j
  refine ⟨slots, arc, deg, change, kept, ?_⟩
  have degree : ((a j).degree : ℝ) ≤ κ ^ 2 := by rw [deg]; exact hn
  exact hall (I := I₁) (a j).ink (a j).change (a j).lifts (a j).degree hg
    degree localBound (fun v => (congrArg (fun b : Airy qbar => b v) arc).le)

omit [Finite J] [Algebra.Etale (MvPolynomial X₁ k) A₁] in
/-- Read the allowance at the actual registered indices. The registration
may revisit a marking, and the phase can vary from one visit to another. -/
theorem beltRead_allowance [DecidableEq Z] {B₀ : Type} [Fintype B₀]
    {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)] {κ J₀ ε : ℝ}
    (v : Moving ι₀ κ J₀ ε)
    (f : ∀ j, R.BeltSource paths frames levels b₀ (SeedEstimates.band ι₀ v.p j))
    {ℓ : PrescribedBranch ℂ}
    (paid : ∀ o j, R.ShotPrice paths frames levels (mark o) (f j).i h₀ (f j).hi
      (L₁ (lift o)) π u₁ e₁ ℓ)
    {pay : Airy qbar}
    (bound : ∀ o j ξ, newRate I₁ (paid o j).ink (paid o j).change
      (paid o j).lifts (paid o j).degree ξ ≤ pay ξ)
    {A₂ : Type} (reg : A₂ → Ω) (σ₁ : A₂ → qbar →+* ℂ)
    (W : A₂ → Z → ℝ) (hs : ∀ i, W i d₁.sigma = ℓ.S true)
    (hc : ∀ i, W i d₁.cusp = ℓ.S false) (θ : A₂ → Z → Circle)
    (p : A₂ → HRead v)
    (read : ∀ i, p i = beltRead v f (paid (reg i)) (σ₁ i) (W i) (hs i) (hc i) (θ i)) :
    ∀ i (j : B₀ × Fin v.N) (ξ : Emb qbar), ((p i).moving.r j).v.s ξ ≤ pay ξ := by
  intro i j ξ
  rw [read i]
  exact bound (reg i) j ξ

end BlockModel
end SectionConjecture.LogBound.TraceCharts
end
