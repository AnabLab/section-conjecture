import SectionConjecture.LogBound.TraceCharts.ListedPrices
import SectionConjecture.LogBound.TraceCharts.OrderedSheets
import SectionConjecture.LogBound.TraceCharts.EntryInputs
import SectionConjecture.LogBound.TraceCharts.OriginFares

/-!
# The algebraic support of the two lists before the replica

Trperiod 982–1013 and trchoice 34–60. The cutoff is fixed before the
packet. At that packet take one table per block, packet label and joint
mark in each list. No accepted observation or preferred embedding occurs.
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

open LocalSplitting Receiver Pullback Radial Ground OperandSheets HSlots

variable [DecidableEq J] [Finite J] [Finite Λ₀]
  {A₁ : Type} [CommRing A₁] [Algebra k A₁]
  (m : Localization.Away C.P.d →+* A₁) {X₁ Y₁ : Type} [Fintype X₁] [Fintype Y₁]
  (a₁ : X₁ ⊕ Y₁ → A₁) (he : (MvPolynomial.aeval (R := k) a₁).toRingHom.Etale)
  (p₀ : A₁ →ₐ[k] k) (hm : p₀.toRingHom.comp m = C.P.zeroPoint)
  {p₁ : Nat.Primes} {b₀ : ℕ}

local notation "N₁" => C.P.Cover B.ring
local notation "ringC" => Pullback.Cover m N₁
local notation "π" => fromCover m N₁
local notation "Towers" ls =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (ls (Prod.fst t)) (Prod.snd t))

/-- The uniform origin estimate for one value of the prime-power exponent.
Keep the level list, lift and full marking universally quantified. -/
def OriginInks (p' : Nat.Primes) (b₀ c₂ : ℕ) : Prop :=
  let := Pullback.coordinates (k := k) m N₁ a₁
  have := C.P.etale B.ring
  have := cover_etale m N₁ a₁ he
  ∀ (χ : k →+* qbar) (z : Sol C.P.zeroPoint N₁)
    (ls : Λ₀ → ℕ) {N₀ d₀ : ℕ} {Port : Type}
    (x : R.SheetLeaf paths frames ls b₀ N₀ d₀ Port)
    (h₀ : 1 ≤ b₀) (u : (Towers ls) →+* qbar),
    R.coverReading (fun t : Λ₀ × J => paths t.1) (fun t => frames t.1)
      (fun t => ls t.1) Prod.snd u = χ.comp z.toRingHom →
    let W := R.M.D.coords R.M.line R.M.cusp ((frames x.moving.i).level b₀)
    let q₀ := Pullback.origin m p₀ χ ((Pullback.fibre m p₀ hm).symm z)
    ∃ w : Ink W.Var, x.LitAt u h₀ w ∧
      ∀ l : Receiver.Lift k q₀ (some : X₁ ⊕ Y₁ → Option (X₁ ⊕ Y₁)),
      ∀ v : Emb qbar, v.base = some p' →
        (l.feasible W ((π).comp R.coverBase)).lowest v + w.s v ≤ c₂ * Real.log p'.val

set_option maxHeartbeats 400000 in
/-- Choose the exponent before any of the algebraic lists. -/
theorem origin_inks [Algebra.IsAlgebraic ℚ k] [Nonempty J] (b₀ : ℕ) (hp : p₁.val ≠ 2) :
    ∃ c₁ : ℕ, ∀ c₂ ≥ c₁, R.OriginInks paths frames m a₁ he p₀ hm p₁ b₀ c₂ :=
  R.origin_fares paths frames m a₁ he p₀ hm b₀ hp

set_option maxHeartbeats 400000 in
/-- Price all lead marks for arbitrary lifts, retaining the slope bound at p. -/
theorem ordered_arc_menu (h₀ : 1 ≤ b₀) {c₂ : ℕ}
    (cut : R.OriginInks paths frames m a₁ he p₀ hm p₁ b₀ c₂)
    (ls : Λ₀ → ℕ) {Label : Type} [Finite Label] (χ : Label → k →+* qbar)
    {Γ : Label → Type} [∀ a, Fintype (Γ a)] [∀ a, Nonempty (Γ a)]
    (ra : ∀ a, MarkingOrder (Γ a) (fun x : Sol C.P.zeroPoint N₁ => Sol x.toRingHom (Towers ls)))
    {F V₂ D₂ : Type} [Field F] {φ : F →+* qbar} {v : Emb qbar} {b : ℕ}
    (U₂ : Rule φ v p₁ b) [Fintype D₂] {a₂ : ℕ} {H₂ L₂ : ℝ}
    (weight : V₂ → ℕ) (P₂ : Ground.Chart φ V₂ D₂ a₂ H₂ L₂) (y₂ : D₂ → Small φ v U₂.t b)
    {A₂ B₂ : Type} [Fintype A₂] [Fintype B₂] {d : Axes B₂}
    (E₂ : IntermediateField ℚ qbar) (hE : ∀ x, φ x ∈ E₂)
    (eA : A₂ → ℕ+) (e : B₂ → ℕ+) (t : A₂) (err : X₁ → A₂) (n₂ : ℕ)
    (slot : X₁ → V₂) (δ : Y₁ → B₂) (hd : ∀ j, δ j ∈ d.free) (g : qbar →+* qbar)
    (hL : 0 ≤ L₂) (hr : ∀ j, err j ≠ t) (hs : e d.sigma = 1)
    {ι' : Type} [Finite ι'] (seed : ι' → SeedBase) :
    let := Pullback.coordinates (k := k) m N₁ a₁
    have := C.P.etale B.ring
    have := cover_etale m N₁ a₁ he
    let qa := fun a j => Pullback.origin m p₀ (χ a) ((Pullback.fibre m p₀ hm).symm ((ra a).base j))
    let uA := (Axes.arc U₂ weight c₂ P₂ y₂ E₂ eA e t err n₂ slot δ hE hd).transport g
    let ma := fun o : Σ a, Fin (ra a).marks => orderedSheet C.P.zeroPoint (χ o.1) (ra o.1) o.2
    ∀ la : ∀ a j, Receiver.Lift k (qa a j) (some : X₁ ⊕ Y₁ → Option (X₁ ⊕ Y₁)),
    ∃ menu, R.ListedPrices paths frames ls h₀ ma
      (fun o => la o.1 ((ra o.1).lift o.2)) π uA (Sum.elim eA e)
      (Radial.slope p₁ c₂ (U₂.rate_nonneg D₂ hL) n₂) n₂
      (SheetLeaf.timeOnly p₁ t) (SheetLeaf.timeOnly_free (p₂ := p₁) t d)
      (fun f => ∀ v : Emb qbar, v.base = some p₁ → f v ≤ c₂ * Real.log p₁.val) seed menu := by
  intro alg het he' qa uA ma la
  refine R.list_prices paths frames ls h₀ ma (fun o => la o.1 ((ra o.1).lift o.2)) π uA
    (Sum.elim eA e) (Radial.slope p₁ c₂ (U₂.rate_nonneg D₂ hL) n₂) n₂
    (SheetLeaf.timeOnly p₁ t) (SheetLeaf.timeOnly_free (p₂ := p₁) t d)
    (fun f => ∀ v : Emb qbar, v.base = some p₁ → f v ≤ c₂ * Real.log p₁.val) seed ?_
  intro o n' d' X x root
  refine (cut (χ o.1) ((ra o.1).base ((ra o.1).lift o.2)) ls x h₀ (ma o)
    (orderedSheet_cover C.P.zeroPoint (χ o.1) (ra o.1) o.2)).elim fun w hw => ?_
  have small := hw.2 (la o.1 ((ra o.1).lift o.2))
  exact ⟨w, hw.1, x.arc_fitted (ma o) h₀ (la o.1 ((ra o.1).lift o.2)) π U₂ weight c₂ P₂ y₂
    E₂ hE eA e t err n₂ slot δ hd g root hs w hL hr small, small⟩

omit [Fintype X₁] in
set_option maxHeartbeats 400000 in
/-- The common list uses ordinary powers with zero extra slope. -/
theorem ordered_common_menu [Nonempty J] (h₀ : 1 ≤ b₀)
    (ls : Λ₀ → ℕ) {Label : Type} [Finite Label] (χ : Label → k →+* qbar)
    (b₂ : Label → Localization.Away C.P.d →+* k)
    {Γ : Label → Type} [∀ a, Fintype (Γ a)] [∀ a, Nonempty (Γ a)]
    (rb : ∀ a, MarkingOrder (Γ a) (fun x : Sol (b₂ a) N₁ => Sol x.toRingHom (Towers ls)))
    (qb : ∀ a, Γ a → ringC →+* qbar)
    {B₂ : Type} [Fintype B₂] {d : Axes B₂}
    (E₂ : IntermediateField ℚ qbar) (e : B₂ → ℕ+) (n₂ : ℕ)
    (δ : Y₁ → B₂) (hd : ∀ j, δ j ∈ d.free) (hs : e d.sigma = 1)
    {ι' : Type} [Finite ι'] (seed : ι' → SeedBase) :
    let := Pullback.coordinates (k := k) m N₁ a₁
    have := C.P.etale B.ring
    have := cover_etale m N₁ a₁ he
    let uB := Axes.common E₂ e δ hd
    let mb := fun o : Σ a, Fin (rb a).marks => orderedSheet (b₂ o.1) (χ o.1) (rb o.1) o.2
    ∀ lb : ∀ a j, Receiver.Lift k (qb a j) (freeze (X := X₁) (I := Y₁)),
    ∃ menu, R.ListedPrices paths frames ls h₀ mb
      (fun o => lb o.1 ((rb o.1).lift o.2)) π uB e (CompositeHeights.Airy.arch 0 le_rfl) n₂
      (fun _ => ∅) (fun _ => Finset.empty_subset _) (fun _ => True) seed menu := by
  intro alg het he' uB mb lb
  refine R.list_prices paths frames ls h₀ mb (fun o => lb o.1 ((rb o.1).lift o.2)) π uB
    e (CompositeHeights.Airy.arch 0 le_rfl) n₂ (fun _ => ∅)
    (fun _ => Finset.empty_subset _) (fun _ => True) seed ?_
  intro o n' d' X x root
  exact (x.lit_before_draw (mb o) h₀).elim fun w hl =>
    ⟨w, hl, x.common_fitted (mb o) h₀ (lb o.1 ((rb o.1).lift o.2)) π
      E₂ e δ hd root hs w n₂, trivial⟩

/-- Two support predicates on the chosen lifts, with one eventual bound on the replica. -/
def PricePair {L₁ L₂ Z₁ Z₂ : Type} [Fintype Z₁] [Fintype Z₂] (c₀ l₀ κ : ℕ) (C₀ : ℝ)
    (fa : L₁ → FareMenu Z₁ → Prop) (fb : L₂ → FareMenu Z₂ → Prop) : Prop :=
  ∃ la lb menuA menuB FA FB, fa la menuA ∧ fb lb menuB ∧
    ∀ᶠ b in atTop, menuA.Ready c₀ l₀ FA κ b C₀ ∧ menuB.Ready c₀ l₀ FB κ b C₀

private theorem pair_ready {L₁ L₂ Z₁ Z₂ : Type} [Fintype Z₁] [Fintype Z₂]
    {c₀ l₀ κ : ℕ} {C₀ : ℝ} {fa : L₁ → FareMenu Z₁ → Prop} {fb : L₂ → FareMenu Z₂ → Prop}
    (hk : 2 ≤ (κ : ℝ)) (hC : 0 ≤ C₀) (la : L₁) (lb : L₂)
    (ha : ∀ l, ∃ m, fa l m) (hb : ∀ l, ∃ m, fb l m) : PricePair c₀ l₀ κ C₀ fa fb := by
  obtain ⟨menuA, hA⟩ := ha la
  obtain ⟨menuB, hB⟩ := hb lb
  obtain ⟨FA, hFA⟩ := menuA.eventual_ready c₀ l₀ hk hC
  obtain ⟨FB, hFB⟩ := menuB.eventual_ready c₀ l₀ hk hC
  exact ⟨la, lb, menuA, menuB, FA, FB, hA, hB, hFA.and hFB⟩

set_option maxHeartbeats 400000 in
/-- Support on the complete two ordered lists, with the actual centre of each lift. -/
def OrderedMenus (h₀ : 1 ≤ b₀) (ls : Λ₀ → ℕ)
    {Label : Type} (χ : Label → k →+* qbar) (b₂ : Label → Localization.Away C.P.d →+* k)
    {Γ : Label → Type} [∀ a, Fintype (Γ a)] [∀ a, Nonempty (Γ a)]
    (ra : ∀ a, MarkingOrder (Γ a) (fun x : Sol C.P.zeroPoint N₁ => Sol x.toRingHom (Towers ls)))
    (rb : ∀ a, MarkingOrder (Γ a) (fun x : Sol (b₂ a) N₁ => Sol x.toRingHom (Towers ls)))
    (qb : ∀ a, Γ a → ringC →+* qbar)
    {A₂ B₂ : Type} [Fintype A₂] [Fintype B₂] {d : Axes B₂}
    {Ea Eb : IntermediateField ℚ qbar} (uA : Axes.Inputs (d.right A₂) Ea (X₁ ⊕ Y₁))
    (uB : Axes.Inputs d Eb Y₁) (eA : A₂ → ℕ+) (e : B₂ → ℕ+) (t : A₂)
    (p' : Nat.Primes) (c₂ n₂ : ℕ) (rate : CompositeHeights.Airy qbar)
    {ι' : Type} (seed : ι' → SeedBase) (c₀ l₀ κ : ℕ) (C₀ : ℝ) : Prop :=
  let := Pullback.coordinates (k := k) m N₁ a₁
  have := C.P.etale B.ring
  have := cover_etale m N₁ a₁ he
  let qa := fun a j => Pullback.origin m p₀ (χ a) ((Pullback.fibre m p₀ hm).symm ((ra a).base j))
  let ma := fun o : Σ a, Fin (ra a).marks => orderedSheet C.P.zeroPoint (χ o.1) (ra o.1) o.2
  let mb := fun o : Σ a, Fin (rb a).marks => orderedSheet (b₂ o.1) (χ o.1) (rb o.1) o.2
  PricePair c₀ l₀ κ C₀
    (fun (la : ∀ a j, Receiver.Lift k (qa a j) (some : X₁ ⊕ Y₁ → Option (X₁ ⊕ Y₁))) menu =>
      R.ListedPrices paths frames ls h₀ ma
        (fun o => la o.1 ((ra o.1).lift o.2)) π uA (Sum.elim eA e) rate n₂
        (SheetLeaf.timeOnly p' t) (SheetLeaf.timeOnly_free (p₂ := p') t d)
        (fun f => ∀ v : Emb qbar, v.base = some p' → f v ≤ c₂ * Real.log p'.val) seed menu)
    (fun (lb : ∀ a j, Receiver.Lift k (qb a j) (freeze (X := X₁) (I := Y₁))) menu =>
      R.ListedPrices paths frames ls h₀ mb (fun o => lb o.1 ((rb o.1).lift o.2)) π uB
        e (CompositeHeights.Airy.arch 0 le_rfl) n₂ (fun _ => ∅)
        (fun _ => Finset.empty_subset _) (fun _ => True) seed menu)

set_option maxHeartbeats 400000 in
/-- Choose lifts and the two supports for one fixed interpolation and packet. -/
theorem ordered_menus [Nonempty J] (h₀ : 1 ≤ b₀) {c₂ : ℕ}
    (cut : R.OriginInks paths frames m a₁ he p₀ hm p₁ b₀ c₂)
    (ls : Λ₀ → ℕ) {Label : Type} [Finite Label] (χ : Label → k →+* qbar)
    (b₂ : Label → Localization.Away C.P.d →+* k)
    {Γ : Label → Type} [∀ a, Fintype (Γ a)] [∀ a, Nonempty (Γ a)]
    (ra : ∀ a, MarkingOrder (Γ a) (fun x : Sol C.P.zeroPoint N₁ => Sol x.toRingHom (Towers ls)))
    (rb : ∀ a, MarkingOrder (Γ a) (fun x : Sol (b₂ a) N₁ => Sol x.toRingHom (Towers ls)))
    (qb : ∀ a, Γ a → ringC →+* qbar)
    {F V₂ D₂ : Type} [Field F] {φ : F →+* qbar} {v : Emb qbar} {b : ℕ}
    (U₂ : Rule φ v p₁ b) [Fintype D₂] {a₂ : ℕ} {H₂ L₂ : ℝ}
    (weight : V₂ → ℕ) (P₂ : Ground.Chart φ V₂ D₂ a₂ H₂ L₂) (y₂ : D₂ → Small φ v U₂.t b)
    {A₂ B₂ : Type} [Fintype A₂] [Fintype B₂] {d : Axes B₂}
    (E₂ : IntermediateField ℚ qbar) (hE : ∀ x, φ x ∈ E₂)
    (eA : A₂ → ℕ+) (e : B₂ → ℕ+) (t : A₂) (err : X₁ → A₂) (n₂ : ℕ)
    (slot : X₁ → V₂) (δ : Y₁ → B₂) (hd : ∀ j, δ j ∈ d.free) (g : qbar →+* qbar)
    (hL : 0 ≤ L₂) (hr : ∀ j, err j ≠ t) (hs : e d.sigma = 1)
    {ι' : Type} [Finite ι'] (seed : ι' → SeedBase) (c₀ l₀ : ℕ) {κ : ℕ} {C₀ : ℝ}
    (hk : 2 ≤ (κ : ℝ)) (hC : 0 ≤ C₀) :
    R.OrderedMenus paths frames m a₁ he p₀ hm h₀ ls χ b₂ ra rb qb
      ((Axes.arc U₂ weight c₂ P₂ y₂ E₂ eA e t err n₂ slot δ hE hd).transport g)
      (Axes.common E₂ e δ hd) eA e t p₁ c₂ n₂ (Radial.slope p₁ c₂ (U₂.rate_nonneg D₂ hL) n₂)
      seed c₀ l₀ κ C₀ := by
  unfold OrderedMenus
  intro alg het he' qa ma mb
  let la := fun a j => Classical.choice (Receiver.exists_lift (k := k) (qa a j)
    (some : X₁ ⊕ Y₁ → Option (X₁ ⊕ Y₁)))
  let lb := fun a j => Classical.choice (Receiver.exists_lift (k := k) (qb a j)
    (freeze (X := X₁) (I := Y₁)))
  refine pair_ready hk hC la lb ?_ ?_
  · exact R.ordered_arc_menu paths frames m a₁ he p₀ hm h₀ cut ls χ ra U₂ weight P₂ y₂
      E₂ hE eA e t err n₂ slot δ hd g hL hr hs seed
  · exact R.ordered_common_menu paths frames m a₁ he h₀ ls χ b₂ rb qb E₂ e n₂ δ hd hs seed

end BlockModel
end SectionConjecture.LogBound.TraceCharts
end
