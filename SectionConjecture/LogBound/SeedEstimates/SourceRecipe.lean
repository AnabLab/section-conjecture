import SectionConjecture.LogBound.SeedEstimates.CircleInputs
import SectionConjecture.LogBound.SeedEstimates.CircleMoving

/-!
# Source recipes and their ordinary block lists

Part of #2721 and of doubt 3 in #3672. The sources of the circle readings at the root of a
generation tree are the leaf pages, joined at the sums, with a cold anchor at a quotient and a
hot anchor at a pullback or a change of framing. `SourceRecipe` records this as finite data.

* `SourceRecipe.wire`, `src`: the sources in the internal world.
* `BlockPage`: an ordinary page with its regions, block list and order. Its finite index types
  (`BlockShape`) are separate, since `inputs` needs them before the world.
* `SourceRecipe.page`: the block list and the order of the whole recipe, by recursion.
* `stdSrc_eq`: the ordinary value of the recipe is the value of this page.
* `src_emits`: the internal sources are `inputs v e T s`, where `v` and `e` are the transfer of
  the ordinary block list and order of `page` at an internal parameter.
* `src_eq_inputs`: the same with an arbitrary internal block list and order at every leaf.

In the last two, the recipe `R₀` over codes, the index types of the codes and the ordinary
families are fixed before the world. The nodes needn't be: the statements are about the recipe
`R₀.map node`, for any map `node` from the codes to a type of nodes chosen in the world.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Groups PeriodBounds Schanuel Circuit HodgeBounds
open Arena DigitWindows Nonstandard Grid Wire Wire.Register
open scoped Alphabet

universe u v w

/-- **Source recipes.** The source expression of the circle readings at a node of a generation
tree, as finite data: the leaf pages, joined at the sum nodes, with the cold anchor on the wire
`K.wire ☆n` of an ordinary finite index `n` added at a quotient and the hot anchor added at a
pullback or a change of framing. -/
inductive SourceRecipe (Leaf : Type u) : Type (max u 1)
  | leaf (ℓ : Leaf)
  | plus (r s : SourceRecipe Leaf)
  | cold (r : SourceRecipe Leaf) (n : FI)
  | hot (n : FI) (r : SourceRecipe Leaf)

/-- The finite index types of a block list: the blocks, and the columns of each block. -/
structure BlockShape where
  J : Type
  [fin : Finite J]
  W : J → Type
  [cols : ∀ j, Finite (W j)]

attribute [instance] BlockShape.fin BlockShape.cols

/-- The blocks of both lists. -/
def BlockShape.join (σ τ : BlockShape) : BlockShape where
  J := σ.J ⊕ τ.J
  W := Sum.elim σ.W τ.W
  cols := Sum.rec σ.cols τ.cols

/-- One block with the columns `n`. -/
def BlockShape.single (n : FI) : BlockShape where
  J := Unit
  W _ := n.α

variable {B₀ : Type} {Ib : B₀ → Type} {Rb : B₀ → ℕ → Type}

variable (Ib Rb) in
/-- An ordinary page on the wire `A` with an ordered block list of the given shape. -/
structure BlockPage (σ : BlockShape) (A : PairedData) where
  regions : σ.J → Region
  blocks : ∀ j, SamplePages.Block Ib Rb (σ.W j) (regions j)
  order : (∀ j, panel (σ.W j) (regions j)) ≃+ A.X

namespace BlockPage

variable {σ τ : BlockShape} {A C : PairedData}

/-- The register of the page for one song. -/
def value {a : Arena} (p : BlockPage Ib Rb σ A) (T : ℝ) (s : BlockStates Ib Rb a) : a A.X :=
  run p.order.toEquiv ((SamplePages.sources p.blocks).emit T s)

/-- Two pages side by side. -/
def join (p : BlockPage Ib Rb σ A) (q : BlockPage Ib Rb τ C) :
    BlockPage Ib Rb (σ.join τ) (A.prod C) where
  regions := Sum.elim p.regions q.regions
  blocks := Sum.rec p.blocks q.blocks
  order := SamplePages.order (W := Sum.elim σ.W τ.W) (K := Sum.elim p.regions q.regions)
    p.order q.order

/-- The single anchor block on the band `r`. -/
def anchor (hot : Bool) (r : Region) (n : FI) :
    BlockPage Ib Rb (.single n) (Band.regionWire r n) where
  regions _ := r
  blocks _ := .anchor hot
  order := AddEquiv.funUnique Unit (panel n.α r)

variable {a : Arena} (T : ℝ) (s : BlockStates Ib Rb a)

theorem value_join (p : BlockPage Ib Rb σ A) (q : BlockPage Ib Rb τ C) :
    (p.join q).value T s = p.value T s ⊠ q.value T s :=
  haveI : ∀ j, Finite (Sum.elim σ.W τ.W j) := (σ.join τ).cols
  SamplePages.pair_inputs (J := σ.J) (L := τ.J) (W := Sum.elim σ.W τ.W)
    (K := Sum.elim p.regions q.regions) T s p.order q.order (p.join q).blocks

/-- **The anchors are issued inputs** of one block: the cold one at `0`, the hot one at `T`. -/
theorem value_anchor (hot : Bool) (r : Region) (n : FI) :
    (anchor hot r n).value T s = baseAnchor a (Band.regionWire r n) (if hot then T else 0) :=
  SamplePages.one_input T s (.anchor hot)

end BlockPage

namespace SourceRecipe

variable {Leaf : Type u}

/-- Every leaf of the recipe satisfies `Q`. -/
def All (Q : Leaf → Prop) : SourceRecipe Leaf → Prop
  | leaf ℓ => Q ℓ
  | plus r s => r.All Q ∧ s.All Q
  | cold r _ => r.All Q
  | hot _ r => r.All Q

/-- The same recipe with the leaf `node ℓ` in place of `ℓ`. The anchor indices don't change. -/
def map {Λ : Type v} (node : Leaf → Λ) : SourceRecipe Leaf → SourceRecipe Λ
  | leaf ℓ => leaf (node ℓ)
  | plus r s => (r.map node).plus (s.map node)
  | cold r n => (r.map node).cold n
  | hot n r => .hot n (r.map node)

@[simp] theorem map_id (R : SourceRecipe Leaf) : R.map id = R := by
  induction R <;> simp_all [map]

@[simp] theorem all_map {Λ : Type v} (node : Leaf → Λ) (Q : Λ → Prop) (R : SourceRecipe Leaf) :
    (R.map node).All Q ↔ R.All fun ℓ => Q (node ℓ) := by
  induction R <;> simp_all [map, All]

/-- The wire of the sources of a recipe on the band `K`, given the wires of the leaf pages. -/
def wire [M : World] (K : Band) (lw : Leaf → Wire) : SourceRecipe Leaf → Wire
  | leaf ℓ => lw ℓ
  | plus r s => (r.wire K lw).prod (s.wire K lw)
  | cold r n => (r.wire K lw).prod (K.wire ☆n)
  | hot n r => (K.wire ☆n).prod (r.wire K lw)

/-- The sources of a recipe on the band `K`, given the sources `ls` of the leaf pages: `pack` at
the sum nodes, `cold`/`hot` anchors at the quotients, pullbacks and changes of framing. -/
def src [M : World] (a' : ★ Arena) (t : Temp) (K : Band) (lw : Leaf → Wire)
    (ls : ∀ ℓ, (lw ℓ).Register a') : (r : SourceRecipe Leaf) → (r.wire K lw).Register a'
  | leaf ℓ => ls ℓ
  | plus r s => (r.src a' t K lw ls).pack (s.src a' t K lw ls)
  | cold r n => (r.src a' t K lw ls).pack (Wire.Register.cold a' t (K.wire ☆n))
  | hot n r => (Wire.Register.hot a' t (K.wire ☆n)).pack (r.src a' t K lw ls)

@[simp] theorem wire_map [M : World] {Λ : Type v} (node : Leaf → Λ) (K : Band) (lw : Λ → Wire)
    (R : SourceRecipe Leaf) : (R.map node).wire K lw = R.wire K fun ℓ => lw (node ℓ) := by
  induction R <;> simp_all [map, wire]

theorem src_map [M : World] {Λ : Type v} (node : Leaf → Λ) (a' : ★ Arena) (t : Temp) (K : Band)
    (lw : Λ → Wire) (ls : ∀ ℓ, (lw ℓ).Register a') (R : SourceRecipe Leaf) :
    HEq ((R.map node).src a' t K lw ls)
      (R.src a' t K (fun ℓ => lw (node ℓ)) fun ℓ => ls (node ℓ)) := by
  induction R with
  | leaf => rfl
  | plus r s hr hs => simp only [map, src]; congr 1 <;> simp [*]
  | cold r n hr => simp only [map, src]; congr 1; simp
  | hot n r hr => simp only [map, src]; congr 1; simp

/-- The ordinary wire of the recipe on the band `D`. -/
def stdWire (D : Region) (A : Leaf → PairedData) : SourceRecipe Leaf → PairedData
  | leaf ℓ => A ℓ
  | plus r s => (r.stdWire D A).prod (s.stdWire D A)
  | cold r n => (r.stdWire D A).prod (Band.regionWire D n)
  | hot n r => (Band.regionWire D n).prod (r.stdWire D A)

/-- The ordinary value of the recipe, given the ordinary registers of the leaf pages. -/
def stdSrc (a : Arena) (t : Therm) (D : Region) (A : Leaf → PairedData)
    (x : ∀ ℓ, a (A ℓ).X) : (r : SourceRecipe Leaf) → a (r.stdWire D A).X
  | leaf ℓ => x ℓ
  | plus r s => r.stdSrc a t D A x ⊠ s.stdSrc a t D A x
  | cold r n => r.stdSrc a t D A x ⊠ baseAnchor a (Band.regionWire D n) t.l
  | hot n r => baseAnchor a (Band.regionWire D n) t.u ⊠ r.stdSrc a t D A x

/-- The index types of the block list of the recipe. -/
def shape (sh : Leaf → BlockShape) : SourceRecipe Leaf → BlockShape
  | leaf ℓ => sh ℓ
  | plus r s => (r.shape sh).join (s.shape sh)
  | cold r n => (r.shape sh).join (.single n)
  | hot n r => (BlockShape.single n).join (r.shape sh)

variable {sh : Leaf → BlockShape}

/-- **The page of the recipe**: its regions, its block list and its order, from those of the leaf
pages and one anchor block for every `cold` and `hot`. -/
def page (D : Region) {A : Leaf → PairedData} (p : ∀ ℓ, BlockPage Ib Rb (sh ℓ) (A ℓ)) :
    (r : SourceRecipe Leaf) → BlockPage Ib Rb (r.shape sh) (r.stdWire D A)
  | leaf ℓ => p ℓ
  | plus r s => (r.page D p).join (s.page D p)
  | cold r n => (r.page D p).join (.anchor false D n)
  | hot n r => (BlockPage.anchor true D n).join (r.page D p)

/-- **The ordinary sources of the recipe are the inputs of its block list in its order**, at every
temperature from `0` to `T = t.width` and for every song. -/
theorem stdSrc_eq {a : Arena} {t : Therm} (ht : t.l = 0) (D : Region) {A : Leaf → PairedData}
    (p : ∀ ℓ, BlockPage Ib Rb (sh ℓ) (A ℓ)) (s : BlockStates Ib Rb a) (x : ∀ ℓ, a (A ℓ).X)
    (R : SourceRecipe Leaf) (h : R.All fun ℓ => x ℓ = (p ℓ).value t.width s) :
    R.stdSrc a t D A x = run (R.page D p).order.toEquiv
      ((SamplePages.sources (R.page D p).blocks).emit t.width s) := by
  have hu : t.u = t.width := by rw [Therm.width, ht, sub_zero]
  change _ = (R.page D p).value t.width s
  induction R with
  | leaf ℓ => exact h
  | plus r q hr hq => exact (congrArg₂ _ (hr h.1) (hq h.2)).trans (BlockPage.value_join ..).symm
  | cold r n hr =>
    exact (congrArg₂ _ (hr h) ((congrArg _ ht).trans
      (BlockPage.value_anchor _ s false D n).symm)).trans (BlockPage.value_join ..).symm
  | hot n r hr =>
    exact (congrArg₂ _ ((congrArg _ hu).trans
      (BlockPage.value_anchor _ s true D n).symm) (hr h)).trans (BlockPage.value_join ..).symm

end SourceRecipe

/-! ### The internal sources by transfer -/

/-- The registers `x s` are the inputs of an internal block list in an internal order, the same
for every song `s`. -/
def IsInputs [M : World] (σ : BlockShape) {a : ★ Arena} (T : ★ℝ) {B : Wire}
    (x : ★(BlockStates Ib Rb a) → B.Register a) : Prop :=
  ∃ (K : ★(σ.J → Region)) (v : ★(∀ j, SamplePages.Block Ib Rb (σ.W j) (K j)))
    (e : ★((∀ j, panel (σ.W j) (K j)) ≃+ B.X)), ∀ s, x s = inputs v e T s

section Transfer

variable {P : Type w} [Core.Fits.{w}] {σ τ : BlockShape} {A C : P → PairedData}

/-- The internal regions `K`, block list `v` and order `e` on the wire `B` are the transfer of the
ordinary page `p π`, wire included. (An equation, since `☆((p π).order)` isn't a term of the type
of `e`: `☆` needs a type that is inhabited for all regions and wires.) -/
def IsPage [M : World] (p : ∀ π, BlockPage Ib Rb σ (A π)) (π : ★ P) {B : Wire}
    {K : ★(σ.J → Region)} (v : ★(∀ j, SamplePages.Block Ib Rb (σ.W j) (K j)))
    (e : ★((∀ j, panel (σ.W j) (K j)) ≃+ B.X)) : Prop :=
  ☆((⟨B, ⟨K, v, e⟩⟩ : Σ A : PairedData, BlockPage Ib Rb σ A) = ⟨A π, p π⟩)

/-- The registers `x s` are the inputs of the transferred ordinary page `p π`, for every song. -/
def Emits [M : World] (p : ∀ π, BlockPage Ib Rb σ (A π)) (π : ★ P) {a : ★ Arena} (T : ★ℝ)
    {B : Wire} (x : ★(BlockStates Ib Rb a) → B.Register a) : Prop :=
  ∃ (K : ★(σ.J → Region)) (v : ★(∀ j, SamplePages.Block Ib Rb (σ.W j) (K j)))
    (e : ★((∀ j, panel (σ.W j) (K j)) ≃+ B.X)), IsPage p π v e ∧ ∀ s, x s = inputs v e T s

theorem emits_pack (p : ∀ π, BlockPage Ib Rb σ (A π)) (q : ∀ π, BlockPage Ib Rb τ (C π)) :
    ∀ᵂ M, ∀ {π : ★ P} {a : ★ Arena} {T : ★ℝ} {B D : Wire}
      {x : ★(BlockStates Ib Rb a) → B.Register a} {y : ★(BlockStates Ib Rb a) → D.Register a},
      Emits p π T x → Emits q π T y →
      Emits (fun π => (p π).join (q π)) π T (fun s => (x s).pack (y s)) := by
  eventually M =>
  rintro π a T B D x y ⟨K, v, e, hp, hx⟩ ⟨K', v', e', hq, hy⟩
  simp only [Emits, hx, hy]
  unfold IsPage inputs at *
  clear hx hy
  transfer +merge [hp, hq]
  obtain ⟨rfl, hp⟩ := Sigma.mk.inj hp
  obtain ⟨rfl, hq⟩ := Sigma.mk.inj hq
  exact ⟨_, _, _, congrArg _ (congrArg₂ BlockPage.join (eq_of_heq hp) (eq_of_heq hq)),
    fun s => (BlockPage.value_join T s ⟨K, v, e⟩ ⟨K', v', e'⟩).symm⟩

/-- The anchors of the wire `K.wire ☆n` are the inputs of one anchor block. -/
theorem emits_anchor (D : P → Region) (n : FI) :
    ∀ᵂ M, ∀ {π : ★ P} {a : ★ Arena} {t : Temp} {T : ★ℝ}, t.lo = 0 → T = t.width →
      ∀ {K : Band}, K = ☆(D π) →
      Emits (fun π => BlockPage.anchor (Ib := Ib) (Rb := Rb) false (D π) n) π T
        (fun _ => Wire.Register.cold a t (K.wire ☆n)) ∧
      Emits (fun π => BlockPage.anchor (Ib := Ib) (Rb := Rb) true (D π) n) π T
        (fun _ => Wire.Register.hot a t (K.wire ☆n)) := by
  eventually M =>
  intro π a t T lo hT K hK
  unfold Emits IsPage inputs
  transfer +merge [lo, hT, hK]
  subst hK
  have hu : T = t.u := by rw [hT, Therm.width, lo, sub_zero]
  exact ⟨⟨_, _, _, rfl, fun s => ((BlockPage.value_anchor T s false (D π) n).trans
      (congrArg _ lo.symm)).symm⟩,
    ⟨_, _, _, rfl, fun s => ((BlockPage.value_anchor T s true (D π) n).trans
      (congrArg _ hu)).symm⟩⟩

/-- **The sources of a recipe are issued inputs.** Let `R₀` be a recipe over codes fixed before
the world, and `node` any map from the codes to nodes chosen in the world. If for every code `ℓ`
of `R₀` the registers of the node `node ℓ` are the inputs of the transfer of an ordinary page
`p ℓ π`, then the sources of `R₀.map node` are the inputs of the transfer of the ordinary page
`R₀.page (D π) (p · π)`: one ordinary block list and one ordinary order, at the internal
parameter `π`. -/
theorem SourceRecipe.src_emits {Leaf : Type u} {sh : Leaf → BlockShape} (R₀ : SourceRecipe Leaf)
    (D : P → Region) {A : Leaf → P → PairedData} (p : ∀ ℓ π, BlockPage Ib Rb (sh ℓ) (A ℓ π)) :
    ∀ᵂ M, ∀ {π : ★ P} {a' : ★ Arena} {t : Temp} {T : ★ℝ}, t.lo = 0 → T = t.width →
      ∀ {K : Band}, K = ☆(D π) → ∀ {Λ : Type v} (node : Leaf → Λ) (lw : Λ → Wire)
        (ls : ∀ ν, ★(BlockStates Ib Rb a') → (lw ν).Register a'),
      (R₀.All fun ℓ => Emits (p ℓ) π T (ls (node ℓ))) →
      Emits (fun π => R₀.page (D π) fun ℓ => p ℓ π) π T
        (fun s => (R₀.map node).src a' t K lw fun ν => ls ν s) := by
  induction R₀ with
  | leaf ℓ =>
    eventually M =>
    intro π a t T _ _ K _ Λ node lw ls h
    exact h
  | plus r q hr hq =>
    eventually M =>
    intro π a t T lo hT K hK Λ node lw ls h
    exact ‡(emits_pack (fun π => r.page (D π) (p · π)) (fun π => q.page (D π) (p · π)))
      (‡hr lo hT hK node lw ls h.1) (‡hq lo hT hK node lw ls h.2)
  | cold r n hr =>
    eventually M =>
    intro π a t T lo hT K hK Λ node lw ls h
    exact ‡(emits_pack (fun π => r.page (D π) (p · π)) (fun π => .anchor false (D π) n))
      (‡hr lo hT hK node lw ls h) (‡(emits_anchor (Ib := Ib) (Rb := Rb) D n) lo hT hK).1
  | hot n r hr =>
    eventually M =>
    intro π a t T lo hT K hK Λ node lw ls h
    exact ‡(emits_pack (fun π => .anchor true (D π) n) (fun π => r.page (D π) (p · π)))
      (‡(emits_anchor (Ib := Ib) (Rb := Rb) D n) lo hT hK).2 (‡hr lo hT hK node lw ls h)

/-- Readings from registers emitted by a page are readings from the issued inputs, in the form
that `local_circle` takes (with `T = t.width`), for the same `v` and `e` at all labels. -/
theorem Emits.reads [M : World] [Arith M] [BandRules M] {p : ∀ π, BlockPage Ib Rb σ (A π)}
    {π : ★ P} {a : ★ Arena} {T : ★ℝ} {B D : Wire} {x : ★(BlockStates Ib Rb a) → B.Register a}
    (h : Emits p π T x) {ρ : ★ℝ} {t : Temp} {b : RegisterModel ρ a t} {L : Type}
    {song : L → ★(BlockStates Ib Rb a)} {X : L → b.Obj D} (r : Reads b (fun j => x (song j)) X) :
    ∃ (K : ★(σ.J → Region)) (v : ★(∀ j, SamplePages.Block Ib Rb (σ.W j) (K j)))
      (e : ★((∀ j, panel (σ.W j) (K j)) ≃+ B.X)),
      IsPage p π v e ∧ Reads b (fun j => inputs v e T (song j)) X := by
  obtain ⟨K, v, e, hp, hx⟩ := h
  simp only [hx] at r
  exact ⟨K, v, e, hp, r⟩

end Transfer

theorem isInputs_pack (σ τ : BlockShape) :
    ∀ᵂ M, ∀ {a : ★ Arena} {T : ★ℝ} {B D : Wire} {x : ★(BlockStates Ib Rb a) → B.Register a}
      {y : ★(BlockStates Ib Rb a) → D.Register a}, IsInputs σ T x → IsInputs τ T y →
      IsInputs (σ.join τ) T (fun s => (x s).pack (y s)) := by
  eventually M =>
  rintro a T B D x y ⟨K, v, e, hx⟩ ⟨K', v', e', hy⟩
  simp only [IsInputs, hx, hy]
  unfold inputs
  clear hx hy
  transfer +merge
  exact ⟨_, _, _, fun s => (BlockPage.value_join T s ⟨K, v, e⟩ ⟨K', v', e'⟩).symm⟩

theorem isInputs_anchor (n : FI) :
    ∀ᵂ M, ∀ {a : ★ Arena} {t : Temp} {T : ★ℝ}, t.lo = 0 → T = t.width → ∀ K : Band,
      IsInputs (Ib := Ib) (Rb := Rb) (.single n) T
        (fun _ => Wire.Register.cold a t (K.wire ☆n)) ∧
      IsInputs (Ib := Ib) (Rb := Rb) (.single n) T
        (fun _ => Wire.Register.hot a t (K.wire ☆n)) := by
  eventually M =>
  intro a t T lo hT K
  have hK : K = ☆(id K) := by transfer; rfl
  obtain ⟨⟨_, v, e, -, h⟩, ⟨_, v', e', -, h'⟩⟩ :=
    ‡(emits_anchor (Ib := Ib) (Rb := Rb) id n) (a := a) lo hT hK
  exact ⟨⟨_, v, e, h⟩, ⟨_, v', e', h'⟩⟩

/-- **The sources of a recipe are issued inputs, with internal leaf data.** `R₀` and `node` are as
in `src_emits`. If for every code `ℓ` of `R₀` the registers of `node ℓ` are the inputs of an
internal block list in an internal order, of the shape `sh ℓ` fixed before the world, then so are
the sources of `R₀.map node`, with the shape `R₀.shape sh`. -/
theorem SourceRecipe.src_eq_inputs {Leaf : Type u} (sh : Leaf → BlockShape)
    (R₀ : SourceRecipe Leaf) :
    ∀ᵂ M, ∀ {a' : ★ Arena} {t : Temp} {T : ★ℝ}, t.lo = 0 → T = t.width →
      ∀ (K : Band) {Λ : Type v} (node : Leaf → Λ) (lw : Λ → Wire)
        (ls : ∀ ν, ★(BlockStates Ib Rb a') → (lw ν).Register a'),
      (R₀.All fun ℓ => IsInputs (sh ℓ) T (ls (node ℓ))) →
      IsInputs (R₀.shape sh) T (fun s => (R₀.map node).src a' t K lw fun ν => ls ν s) := by
  induction R₀ with
  | leaf ℓ =>
    eventually M =>
    intro a t T _ _ K Λ node lw ls h
    exact h
  | plus r q hr hq =>
    eventually M =>
    intro a t T lo hT K Λ node lw ls h
    exact ‡(isInputs_pack (Ib := Ib) (Rb := Rb) (r.shape sh) (q.shape sh))
      (‡hr lo hT K node lw ls h.1) (‡hq lo hT K node lw ls h.2)
  | cold r n hr =>
    eventually M =>
    intro a t T lo hT K Λ node lw ls h
    exact ‡(isInputs_pack (Ib := Ib) (Rb := Rb) (r.shape sh) (.single n))
      (‡hr lo hT K node lw ls h) (‡(isInputs_anchor (Ib := Ib) (Rb := Rb) n) lo hT K).1
  | hot n r hr =>
    eventually M =>
    intro a t T lo hT K Λ node lw ls h
    exact ‡(isInputs_pack (Ib := Ib) (Rb := Rb) (.single n) (r.shape sh))
      (‡(isInputs_anchor (Ib := Ib) (Rb := Rb) n) lo hT K).2 (‡hr lo hT K node lw ls h)

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
