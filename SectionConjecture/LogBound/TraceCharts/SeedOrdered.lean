import SectionConjecture.LogBound.TraceCharts.SeedListed
import SectionConjecture.LogBound.TraceCharts.SeedEntries
import SectionConjecture.LogBound.TraceCharts.SeedOrigin
import SectionConjecture.LogBound.TraceCharts.OrderedMenus

/-!
# The algebraic support of the two lists on the joint graph of the seeds

Trperiod 982–1013 and trchoice 34–60. This is the per-seed form of `OriginInks`,
`ordered_arc_menu`, `ordered_common_menu`, `OrderedMenus` and `ordered_menus`. The cutoff
is fixed before the packet, together with the bound `C₀` on the odd part of the joint root
order. At that packet take one table per seed, packet label and joint mark in each list. The
levels, the joint root order `e₀` and its divisibilities are named explicitly. No accepted
observation or preferred embedding occurs.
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

open LocalSplitting Receiver Pullback Radial Ground OperandSheets HSlots

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  {A₁ : Type} [CommRing A₁] [Algebra k A₁]
  (m : Localization.Away C.P.d →+* A₁) {X₁ Y₁ : Type} [Fintype X₁] [Fintype Y₁]
  (a₁ : X₁ ⊕ Y₁ → A₁) (he : (MvPolynomial.aeval (R := k) a₁).toRingHom.Etale)
  (p₀ : A₁ →ₐ[k] k) (hm : p₀.toRingHom.comp m = C.P.zeroPoint)
  {p₁ : Nat.Primes} {b₀ : ℕ}

local notation "N₁" => C.P.Cover B.ring
local notation "ringC" => Pullback.Cover m N₁
local notation "π" => fromCover m N₁

/-- The uniform origin estimate for one value of the prime-power exponent and one bound `C₀`
on the odd part of the joint root order. Keep the levels, the joint root order, the lift and
the full marking universally quantified. -/
def OriginInks (C₀ : ℕ) (p' : Nat.Primes) (b₀ c₂ : ℕ) : Prop :=
  let := Pullback.coordinates (k := k) m N₁ a₁
  have := C.P.etale B.ring
  have := cover_etale m N₁ a₁ he
  ∀ (χ : k →+* qbar) (z : Sol C.P.zeroPoint N₁)
    (levels : S → ℕ) (e₀ : ℕ+)
    (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val),
    (∃ n : ℕ, e₀.val ∣ C₀ * 2 ^ n) →
    ∀ {N₀ d₀ : ℕ} {Port : Type} (x : a.SheetLeaf F levels b₀ N₀ d₀ Port)
      (h₀ : 1 ≤ b₀) (u : AtOrder.joint a F levels e₀ he₀ →+* qbar),
    AtOrder.base a F levels e₀ he₀ u = χ.comp z.toRingHom →
    let W := (a.line x.moving.i).seedCoords (F x.moving.i) b₀
    let q₀ := Pullback.origin m p₀ χ ((Pullback.fibre m p₀ hm).symm z)
    ∃ w : Ink W.Var, x.LitAt e₀ he₀ u h₀ w ∧
      ∀ l : Receiver.Lift k q₀ (some : X₁ ⊕ Y₁ → Option (X₁ ⊕ Y₁)),
      ∀ v : Emb qbar, v.base = some p' →
        (l.feasible W ((π).comp (a.coverBase x.moving.i))).lowest v + w.s v ≤
          c₂ * Real.log p'.val

omit [DecidableEq S] [∀ i, DecidableEq (J i)] in
set_option maxHeartbeats 400000 in
/-- Choose the exponent before any of the algebraic lists, once the odd bound is fixed. -/
theorem origin_inks [Algebra.IsAlgebraic ℚ k] (b₀ : ℕ) (hp : p₁.val ≠ 2) (C₀ : ℕ)
    (hC : 0 < C₀) :
    ∃ c₁ : ℕ, ∀ c₂ ≥ c₁, a.OriginInks F m a₁ he p₀ hm C₀ p₁ b₀ c₂ :=
  a.origin_fares F m a₁ he p₀ hm b₀ hp C₀ hC

variable (levels : S → ℕ) (e₀ : ℕ+)
  (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

local notation "Joint" => AtOrder.joint a F levels e₀ he₀

set_option maxHeartbeats 400000 in
/-- Price all lead marks for arbitrary lifts, retaining the slope bound at p. -/
theorem ordered_arc_menu (h₀ : 1 ≤ b₀) {C₀ c₂ : ℕ}
    (cut : a.OriginInks F m a₁ he p₀ hm C₀ p₁ b₀ c₂) (hd₀ : ∃ n : ℕ, e₀.val ∣ C₀ * 2 ^ n)
    {Label : Type} [Finite Label] (χ : Label → k →+* qbar)
    {Γ : Label → Type} [∀ ℓ, Fintype (Γ ℓ)] [∀ ℓ, Nonempty (Γ ℓ)]
    (ra : ∀ ℓ, MarkingOrder (Γ ℓ) (fun x : Sol C.P.zeroPoint N₁ => Sol x.toRingHom Joint))
    {F' V₂ D₂ : Type} [Field F'] {φ : F' →+* qbar} {v : Emb qbar} {b : ℕ}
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
    let qa := fun ℓ j =>
      Pullback.origin m p₀ (χ ℓ) ((Pullback.fibre m p₀ hm).symm ((ra ℓ).base j))
    let uA := (Axes.arc U₂ weight c₂ P₂ y₂ E₂ eA e t err n₂ slot δ hE hd).transport g
    let ma := fun o : Σ ℓ, Fin (ra ℓ).marks => orderedSheet C.P.zeroPoint (χ o.1) (ra o.1) o.2
    ∀ la : ∀ ℓ j, Receiver.Lift k (qa ℓ j) (some : X₁ ⊕ Y₁ → Option (X₁ ⊕ Y₁)),
    ∃ menu, a.ListedPrices F levels e₀ he₀ h₀ ma
      (fun o => la o.1 ((ra o.1).lift o.2)) π uA (Sum.elim eA e)
      (Radial.slope p₁ c₂ (U₂.rate_nonneg D₂ hL) n₂) n₂
      (BlockModel.SheetLeaf.timeOnly p₁ t)
      (BlockModel.SheetLeaf.timeOnly_free (p₂ := p₁) t d)
      (fun f => ∀ v : Emb qbar, v.base = some p₁ → f v ≤ c₂ * Real.log p₁.val) seed menu := by
  intro alg het he' qa uA ma la
  refine a.list_prices F levels e₀ he₀ h₀ ma (fun o => la o.1 ((ra o.1).lift o.2)) π uA
    (Sum.elim eA e) (Radial.slope p₁ c₂ (U₂.rate_nonneg D₂ hL) n₂) n₂
    (BlockModel.SheetLeaf.timeOnly p₁ t) (BlockModel.SheetLeaf.timeOnly_free (p₂ := p₁) t d)
    (fun f => ∀ v : Emb qbar, v.base = some p₁ → f v ≤ c₂ * Real.log p₁.val) seed ?_
  intro o n' d' X x root
  refine (cut (χ o.1) ((ra o.1).base ((ra o.1).lift o.2)) levels e₀ he₀ hd₀ x h₀ (ma o)
    (orderedSheet_cover C.P.zeroPoint (χ o.1) (ra o.1) o.2)).elim fun w hw => ?_
  have small := hw.2 (la o.1 ((ra o.1).lift o.2))
  exact ⟨w, hw.1, x.arc_fitted e₀ he₀ (ma o) h₀ (la o.1 ((ra o.1).lift o.2)) π U₂ weight c₂
    P₂ y₂ E₂ hE eA e t err n₂ slot δ hd g root hs w hL hr small, small⟩

omit [Fintype X₁] in
set_option maxHeartbeats 400000 in
/-- The common list uses ordinary powers with zero extra slope. -/
theorem ordered_common_menu (h₀ : 1 ≤ b₀)
    {Label : Type} [Finite Label] (χ : Label → k →+* qbar)
    (b₂ : Label → Localization.Away C.P.d →+* k)
    {Γ : Label → Type} [∀ ℓ, Fintype (Γ ℓ)] [∀ ℓ, Nonempty (Γ ℓ)]
    (rb : ∀ ℓ, MarkingOrder (Γ ℓ) (fun x : Sol (b₂ ℓ) N₁ => Sol x.toRingHom Joint))
    (qb : ∀ ℓ, Γ ℓ → ringC →+* qbar)
    {B₂ : Type} [Fintype B₂] {d : Axes B₂}
    (E₂ : IntermediateField ℚ qbar) (e : B₂ → ℕ+) (n₂ : ℕ)
    (δ : Y₁ → B₂) (hd : ∀ j, δ j ∈ d.free) (hs : e d.sigma = 1)
    {ι' : Type} [Finite ι'] (seed : ι' → SeedBase) :
    let := Pullback.coordinates (k := k) m N₁ a₁
    have := C.P.etale B.ring
    have := cover_etale m N₁ a₁ he
    let uB := Axes.common E₂ e δ hd
    let mb := fun o : Σ ℓ, Fin (rb ℓ).marks => orderedSheet (b₂ o.1) (χ o.1) (rb o.1) o.2
    ∀ lb : ∀ ℓ j, Receiver.Lift k (qb ℓ j) (freeze (X := X₁) (I := Y₁)),
    ∃ menu, a.ListedPrices F levels e₀ he₀ h₀ mb
      (fun o => lb o.1 ((rb o.1).lift o.2)) π uB e (CompositeHeights.Airy.arch 0 le_rfl) n₂
      (fun _ => ∅) (fun _ => Finset.empty_subset _) (fun _ => True) seed menu := by
  intro alg het he' uB mb lb
  refine a.list_prices F levels e₀ he₀ h₀ mb (fun o => lb o.1 ((rb o.1).lift o.2)) π uB
    e (CompositeHeights.Airy.arch 0 le_rfl) n₂ (fun _ => ∅)
    (fun _ => Finset.empty_subset _) (fun _ => True) seed ?_
  intro o n' d' X x root
  exact (x.lit_before_draw e₀ he₀ (mb o) h₀).elim fun w hl =>
    ⟨w, hl, x.common_fitted e₀ he₀ (mb o) h₀ (lb o.1 ((rb o.1).lift o.2)) π
      E₂ e δ hd root hs w n₂, trivial⟩

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
/-- Choose both menus and their readiness thresholds at once. The predicates stay abstract,
so the case splits do not see the listed prices. -/
private theorem pair_ready {L₁ L₂ Z₁ Z₂ : Type} [Fintype Z₁] [Fintype Z₂]
    {c₀ l₀ κ : ℕ} {C₀ : ℝ} {fa : L₁ → FareMenu Z₁ → Prop} {fb : L₂ → FareMenu Z₂ → Prop}
    (hk : 2 ≤ (κ : ℝ)) (hC : 0 ≤ C₀) (la : L₁) (lb : L₂)
    (ha : ∀ l, ∃ m, fa l m) (hb : ∀ l, ∃ m, fb l m) :
    BlockModel.PricePair c₀ l₀ κ C₀ fa fb := by
  obtain ⟨menuA, hA⟩ := ha la
  obtain ⟨menuB, hB⟩ := hb lb
  obtain ⟨FA, hFA⟩ := menuA.eventual_ready c₀ l₀ hk hC
  obtain ⟨FB, hFB⟩ := menuB.eventual_ready c₀ l₀ hk hC
  exact ⟨la, lb, menuA, menuB, FA, FB, hA, hB, hFA.and hFB⟩

set_option maxHeartbeats 400000 in
/-- Support on the complete two ordered lists, with the actual centre of each lift. -/
def OrderedMenus (h₀ : 1 ≤ b₀)
    {Label : Type} (χ : Label → k →+* qbar) (b₂ : Label → Localization.Away C.P.d →+* k)
    {Γ : Label → Type} [∀ ℓ, Fintype (Γ ℓ)] [∀ ℓ, Nonempty (Γ ℓ)]
    (ra : ∀ ℓ, MarkingOrder (Γ ℓ) (fun x : Sol C.P.zeroPoint N₁ => Sol x.toRingHom Joint))
    (rb : ∀ ℓ, MarkingOrder (Γ ℓ) (fun x : Sol (b₂ ℓ) N₁ => Sol x.toRingHom Joint))
    (qb : ∀ ℓ, Γ ℓ → ringC →+* qbar)
    {A₂ B₂ : Type} [Fintype A₂] [Fintype B₂] {d : Axes B₂}
    {Ea Eb : IntermediateField ℚ qbar} (uA : Axes.Inputs (d.right A₂) Ea (X₁ ⊕ Y₁))
    (uB : Axes.Inputs d Eb Y₁) (eA : A₂ → ℕ+) (e : B₂ → ℕ+) (t : A₂)
    (p' : Nat.Primes) (c₂ n₂ : ℕ) (rate : CompositeHeights.Airy qbar)
    {ι' : Type} (seed : ι' → SeedBase) (c₀ l₀ κ : ℕ) (C₀ : ℝ) : Prop :=
  let := Pullback.coordinates (k := k) m N₁ a₁
  have := C.P.etale B.ring
  have := cover_etale m N₁ a₁ he
  let qa := fun ℓ j =>
    Pullback.origin m p₀ (χ ℓ) ((Pullback.fibre m p₀ hm).symm ((ra ℓ).base j))
  let ma := fun o : Σ ℓ, Fin (ra ℓ).marks => orderedSheet C.P.zeroPoint (χ o.1) (ra o.1) o.2
  let mb := fun o : Σ ℓ, Fin (rb ℓ).marks => orderedSheet (b₂ o.1) (χ o.1) (rb o.1) o.2
  BlockModel.PricePair c₀ l₀ κ C₀
    (fun (la : ∀ ℓ j, Receiver.Lift k (qa ℓ j) (some : X₁ ⊕ Y₁ → Option (X₁ ⊕ Y₁))) menu =>
      a.ListedPrices F levels e₀ he₀ h₀ ma
        (fun o => la o.1 ((ra o.1).lift o.2)) π uA (Sum.elim eA e) rate n₂
        (BlockModel.SheetLeaf.timeOnly p' t)
        (BlockModel.SheetLeaf.timeOnly_free (p₂ := p') t d)
        (fun f => ∀ v : Emb qbar, v.base = some p' → f v ≤ c₂ * Real.log p'.val) seed menu)
    (fun (lb : ∀ ℓ j, Receiver.Lift k (qb ℓ j) (freeze (X := X₁) (I := Y₁))) menu =>
      a.ListedPrices F levels e₀ he₀ h₀ mb (fun o => lb o.1 ((rb o.1).lift o.2)) π uB
        e (CompositeHeights.Airy.arch 0 le_rfl) n₂ (fun _ => ∅)
        (fun _ => Finset.empty_subset _) (fun _ => True) seed menu)

set_option maxHeartbeats 400000 in
/-- Choose lifts and the two supports for one fixed interpolation and packet. The cutoff
`cut` was chosen for the odd bound `C₀'`, and the joint root order divides `C₀' * 2 ^ n`. -/
theorem ordered_menus (h₀ : 1 ≤ b₀) {C₀' c₂ : ℕ}
    (cut : a.OriginInks F m a₁ he p₀ hm C₀' p₁ b₀ c₂) (hd₀ : ∃ n : ℕ, e₀.val ∣ C₀' * 2 ^ n)
    {Label : Type} [Finite Label] (χ : Label → k →+* qbar)
    (b₂ : Label → Localization.Away C.P.d →+* k)
    {Γ : Label → Type} [∀ ℓ, Fintype (Γ ℓ)] [∀ ℓ, Nonempty (Γ ℓ)]
    (ra : ∀ ℓ, MarkingOrder (Γ ℓ) (fun x : Sol C.P.zeroPoint N₁ => Sol x.toRingHom Joint))
    (rb : ∀ ℓ, MarkingOrder (Γ ℓ) (fun x : Sol (b₂ ℓ) N₁ => Sol x.toRingHom Joint))
    (qb : ∀ ℓ, Γ ℓ → ringC →+* qbar)
    {F' V₂ D₂ : Type} [Field F'] {φ : F' →+* qbar} {v : Emb qbar} {b : ℕ}
    (U₂ : Rule φ v p₁ b) [Fintype D₂] {a₂ : ℕ} {H₂ L₂ : ℝ}
    (weight : V₂ → ℕ) (P₂ : Ground.Chart φ V₂ D₂ a₂ H₂ L₂) (y₂ : D₂ → Small φ v U₂.t b)
    {A₂ B₂ : Type} [Fintype A₂] [Fintype B₂] {d : Axes B₂}
    (E₂ : IntermediateField ℚ qbar) (hE : ∀ x, φ x ∈ E₂)
    (eA : A₂ → ℕ+) (e : B₂ → ℕ+) (t : A₂) (err : X₁ → A₂) (n₂ : ℕ)
    (slot : X₁ → V₂) (δ : Y₁ → B₂) (hd : ∀ j, δ j ∈ d.free) (g : qbar →+* qbar)
    (hL : 0 ≤ L₂) (hr : ∀ j, err j ≠ t) (hs : e d.sigma = 1)
    {ι' : Type} [Finite ι'] (seed : ι' → SeedBase) (c₀ l₀ : ℕ) {κ : ℕ} {C₀ : ℝ}
    (hk : 2 ≤ (κ : ℝ)) (hC : 0 ≤ C₀) :
    a.OrderedMenus F m a₁ he p₀ hm levels e₀ he₀ h₀ χ b₂ ra rb qb
      ((Axes.arc U₂ weight c₂ P₂ y₂ E₂ eA e t err n₂ slot δ hE hd).transport g)
      (Axes.common E₂ e δ hd) eA e t p₁ c₂ n₂ (Radial.slope p₁ c₂ (U₂.rate_nonneg D₂ hL) n₂)
      seed c₀ l₀ κ C₀ := by
  unfold OrderedMenus
  intro alg het he' qa ma mb
  let la := fun ℓ j => Classical.choice (Receiver.exists_lift (k := k) (qa ℓ j)
    (some : X₁ ⊕ Y₁ → Option (X₁ ⊕ Y₁)))
  let lb := fun ℓ j => Classical.choice (Receiver.exists_lift (k := k) (qb ℓ j)
    (freeze (X := X₁) (I := Y₁)))
  refine pair_ready hk hC la lb ?_ ?_
  · exact a.ordered_arc_menu F m a₁ he p₀ hm levels e₀ he₀ h₀ cut hd₀ χ ra U₂ weight P₂ y₂
      E₂ hE eA e t err n₂ slot δ hd g hL hr hs seed
  · exact a.ordered_common_menu F m a₁ he levels e₀ he₀ h₀ χ b₂ rb qb E₂ e n₂ δ hd hs seed

end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
