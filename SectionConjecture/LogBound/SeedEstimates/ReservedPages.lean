import SectionConjecture.LogBound.SeedEstimates.MovingDiagram
import SectionConjecture.LogBound.SeedEstimates.VertexFrames

/-!
# A repeated quotient and a designated cold target

First test for doubt 12, trmark 7–18 and 49–58. Both copies use the
same Laurent arrow. The later cleared map has a separate right target,
with its own input, comparison and prescribed page. The page identity
tests the cold register. It makes no assertion that an arbitrary pair
of ordinary flags realizes that register on a wide band. The two leaf
pages remain arbitrary. The input to the wire row is already merged
and live. Identification with the chosen quotient outputs and analytic
realization at displaced centres remain separate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.RepeatedCut

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Schanuel Circuit HodgeBounds Arena DigitWindows Grid Transport
open Nonstandard Wire
open Wire.Register (baseAnchor)
open FlagInterpolation (push)
open scoped Alphabet LaurentSeries

variable [Tangent.Current] {R P : Type} [CommRing R]

/-- Two individual pages of the repeated input, with a cold right
coordinate for each quotient and a third cold coordinate for the
central map. The geometric marks and the songs have the same labels. -/
def Pages (s t : Input R P) (j : FI) {Γ : Type} (mark : Bool → Γ → P) : Prop :=
  let d := (OrdinaryTree.fuel s.n s).map j
  let T := (d.plus d).plus (.fuel t.n t)
  ∀ {B₀ : Type} {Ib : B₀ → Type} {Rb : B₀ → ℕ → Type}
    {U V : PairedData} {σ τ : BlockShape} (r : Region)
    (x : Bool → Γ → P → BlockPage Ib Rb σ U) (y : Bool → Γ → P → BlockPage Ib Rb τ V)
    {a : Arena} (song : Bool → Γ → BlockStates Ib Rb a) (w : ℝ) (c : Bool) (γ : Γ),
    let p := mark c γ
    let sh : T.Code → BlockShape :=
      Sum.elim (Sum.elim (fun _ => σ) (fun _ => τ)) (fun _ => .single t.n)
    let A : T.Code → PairedData :=
      Sum.elim (Sum.elim (fun _ => U) (fun _ => V)) (fun _ => Band.regionWire r t.n)
    let v : ∀ i, BlockPage Ib Rb (sh i) (A i) :=
      Sum.rec (Sum.rec (fun _ => x c γ p) (fun _ => y c γ p))
        (fun _ => .anchor false r t.n)
    let page := T.recipe.page r v
    let inner := BlockPage.anchor (Ib := Ib) (Rb := Rb) false r j
    let outer := BlockPage.anchor (Ib := Ib) (Rb := Rb) false r t.n
    page.blocks (.inl (.inl (.inr ()))) = inner.blocks () ∧
    page.blocks (.inl (.inr (.inr ()))) = inner.blocks () ∧
    page.regions (.inr ()) = r ∧ HEq (page.blocks (.inr ())) (outer.blocks ()) ∧
    page.value w (song c γ) =
      (((x c γ p).value w (song c γ) ⊠ baseAnchor a (Band.regionWire r j) 0) ⊠
       ((y c γ p).value w (song c γ) ⊠ baseAnchor a (Band.regionWire r j) 0)) ⊠
        baseAnchor a (Band.regionWire r t.n) 0

/-- Ordinary data prior to refinement. The last map is the cleared
central map into the very last factor. It is not a Laurent edge. -/
structure Data (H : Hall) where
  s : Input H.A (EmbeddingReturn H)
  t : Input H.A (EmbeddingReturn H)
  j : FI
  Y : EmbeddingReturn H → PointComparison j
  f : Arrow H.A s.n j
  agree : f.agrees (fun p : EmbeddingReturn H => H.eval p.y) s.shot Y
  onto : Function.Surjective f.betti.mulVec
  W : ModuleFlag ℚ s.n
  U : ModuleFlag ℚ t.n
  left : WeightAt s.shot W
  right : WeightAt t.shot U
  still (p) : (Y p).N = 0
  quiet (p) : (t.shot p).N = 0
  g : Arrow H.A (FI.of (j.α ⊕ j.α)) t.n
  cleared : g.agrees (fun p : EmbeddingReturn H => H.eval p.y)
    (fun p => (Y p).sum (Y p)) t.shot
  integral : Matrix t.n (j.α ⊕ j.α) ℤ
  nonzero : integral ≠ 0
  numerator : g.betti = integral.map (Int.castRingHom ℚ)

/-- Transfer the three cold pages on their original columns. The
external target supplies the right entry of the row of the prescribed
integer matrix on the merged two-factor register. -/
def WireTest {H : Hall} (z : Data H) : Prop :=
  ∀ {B₀ : Type} {Ib : B₀ → Type} {Rb : B₀ → ℕ → Type},
  ∀ᵂ M, ∀ [BandRules M] {ρ : ★ℝ} {a : ★ Arena} {t : Temp}
      (b : RegisterModel ρ a t) (K : Band), t.lo = 0 →
    let A := K.wire ☆(FI.of (z.j.α ⊕ z.j.α))
    let B := K.wire ☆z.t.n
    let h : Grid.Hom A B := K.mapZ ✧(z.integral)
    let cold := Wire.Register.cold a t B
    Emits (fun r : Region => BlockPage.anchor (Ib := Ib) (Rb := Rb) false r z.j)
      K t.width (fun _ => Wire.Register.cold a t (K.wire ☆z.j)) ∧
    Emits (fun r : Region => BlockPage.anchor (Ib := Ib) (Rb := Rb) false r z.t.n)
      K t.width (fun _ => cold) ∧
    b.Rep (Wire.Register.cold a t (K.wire ☆z.j)) ⊥ ∧ b.Rep cold ⊥ ∧
    ∀ x : A.Register a, Live ρ t x →
      ValuedLattice.residue (.row h) (b.obj (x.pack cold)) =
        ValuedLattice.push h (b.obj x)

/-- The inner anchors retain their own addresses even when x and y coincide. -/
theorem pages (s t : Input R P) (j : FI) {Γ : Type} (mark : Bool → Γ → P) :
    Pages s t j mark := by
  intro B₀ Ib Rb U V σ τ r x y a song w c γ p sh A v page inner outer
  refine ⟨rfl, rfl, rfl, HEq.rfl, ?_⟩
  change ((((x c γ p).join inner).join ((y c γ p).join inner)).join outer).value w
      (song c γ) = _
  simp only [BlockPage.value_join, inner, outer, BlockPage.value_anchor, Bool.false_eq_true,
    ↓reduceIte]

/-- Both kinds of cold input represent bottom. On the merged register
the image of the row [g,1] is therefore the image along g. -/
theorem wireTest {H : Hall} (z : Data H) : WireTest z := by
  intro B₀ Ib Rb
  have i := emits_anchor (Ib := Ib) (Rb := Rb) (fun r : Region => r) z.j
  have o := emits_anchor (Ib := Ib) (Rb := Rb) (fun r : Region => r) z.t.n
  eventually M =>
  intro _ ρ a t b K lo A B h cold
  have hK : K = ☆(id K) := by transfer; rfl
  refine ⟨(‡i lo rfl (K := K) (π := K) hK).1, (‡o lo rfl (K := K) (π := K) hK).1,
    b.rep_cold _, b.rep_cold _, ?_⟩
  intro x live
  have rep := (b.rep_obj live).pack (b.rep_cold B)
  rw [rep.obj, ValuedLattice.residue_row, sup_bot_eq]

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.RepeatedCut
