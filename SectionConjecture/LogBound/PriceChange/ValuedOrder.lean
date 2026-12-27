import SectionConjecture.LogBound.PriceChange.FixedWindow
import SectionConjecture.LogBound.PriceChange.PortSets

/-!
# The prescribed arithmetic bank on the valued receiver

Trwindow 209–222 and Proof-TemplateProducts §§4–6. Read the raw
day of the receiver, preserving the scores of every slot as well as
the two projections under the final reindexing of the active rows.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.FixedPorts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Schanuel.Circuit Schanuel.Presentation Schanuel.Window
open Tensor PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open Schanuel.ShiftedLattice OAI.Analysis FlagTests ValuedCenter FullRows
open scoped ValuedScan Classical

variable (X : Reg ℕ) (τ : ℕ → ℕ) [HasFullValueGroup] {b : ChargeScale ℕ}
    (k : DenseValueField) (s : ℕ → Side) (p : ∀ l, NonarchimedeanPrice ℂ (b.t l))

/-- Read an arithmetic register on the days selected by the clock. -/
abbrev atDays (Y : Reg ℕ) (σ : ℕ → ℕ) := Reg.mkOf fun i => Y (σ i)

local notation "Z" => Reg.safe (atDays X τ) (ChargeScale.frost b k)

/-- The tree of passive copies at the given cloud index. -/
def valuedPad (l : ℕ) : (q : ℕ) → pad X q (τ l) ≃ (ampR Z q) l
  | 0 => Equiv.refl _
  | q+1 => (valuedPad l q).prodCongr (valuedPad l q)

private def canonical {A : Type} [Fintype A] (u : Scored.Wire A) : Scored.Bank A where
  W := u
  sites := u.gen.portLayout.sites
  anchor := ⟨0, u.gen.portLayout.zero_mem_sites⟩
  cover := fun _ h => (PortLayout.mem_sites ..).mpr (.inr h)

variable (t : ℝ) (l : ℕ)

private theorem ordered_pad (q : ℕ) :
    (⟨(ampR Z q).toReg, (ValuedProducts.bank s p Z t q).bank l,
      valuedPad X τ (b := b) k l q, ValuedProducts.bankLeg s p Z t l q⟩ :
      Ordered l (pad X q (τ l))) =
    ⟨atDays (pad X q) τ, canonical (padWire X (t * b.step l) (τ l) q),
      Equiv.refl _, padLeg X (t * b.step l) (τ l) q⟩ := by
  induction q with
  | zero => rfl
  | succ q ih =>
    let next (v : Ordered l (pad X q (τ l))) : Ordered l (pad X (q+1) (τ l)) :=
      ⟨v.1.prod v.1, canonical (v.2.1.W.prod (.atom 0 (v.1 l))),
        v.2.2.1.prodCongr v.2.2.1, v.2.2.2.prodCongr (Equiv.refl _)⟩
    exact congrArg next ih

variable (P : ℕ) [NeZero P] (m : ℕ → ℕ) [∀ i, NeZero (m i)]

local notation "P₀" q:max => ValuedProducts.both s p Z 0 t q
local notation "leg₀" q:max => ValuedProducts.bothLeg s p Z 0 t q

/-- The receiver has the bank fixed on the raw day, including its actual
site set, when the step of its price system is the prescribed pace. -/
theorem valued_ordered (q : ℕ) {ε : ℝ} (step : b.step l = ε) :
    (⟨(belt P (fun v => m (τ v))).prod (Z ◇ ampR Z q).toReg,
      (receiverProduct (P := P) (m := fun v => m (τ v)) (P₀ q)).bank l,
      (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (valuedPad X τ (b := b) k l q)),
      receiverLeg (P := P) (m := fun v => m (τ v)) (P₀ q) (leg₀ q) l⟩ :
      Ordered l (row X P m q (τ l))) =
    ⟨atDays (row X P m q) τ, bank X P m t ε q (τ l), Equiv.refl _, leg X P m t ε q (τ l)⟩ := by
  subst ε
  let front (v : Ordered l (pad X q (τ l))) : Ordered l (row X P m q (τ l)) :=
    ⟨(belt P (fun v => m (τ v))).prod ((atDays X τ).prod v.1),
      canonical ((Scored.Wire.atom 0 (belt P m (τ l))).prod
        ((Scored.Wire.atom (0 * b.step l) (X (τ l))).prod v.2.1.W)),
      (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr v.2.2.1),
      (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr v.2.2.2)⟩
  exact congrArg front (ordered_pad X τ k s p t l q)

/-- Keep both belt projections, the entire port layout and the finite
score set. The ambient row register may have been reindexed. -/
structure BeltLayout where
  M : PortLayout
  sites : Finset ℝ
  present : Set M.port
  future : Set M.port

variable {Y : Reg ℕ}

/-- Record the layout on the physical belt for the given window. -/
def beltLayout {W : ValuedEnvironment ℕ} {V : Reg ℕ}
    (G : ValuedReading.Product W V) (leg : ∀ i, V i ≃ (G.wire i).gen.portLayout.port)
    (pp : Fin P) (d : ℕ → ℕ) [∀ i, NeZero (d i)] (i : ℕ) : BeltLayout :=
  let A := (receiverProduct (P := P) (m := d) G).bank i
  let f := receiverLeg (P := P) (m := d) G leg i
  ⟨A.W.gen.portLayout, A.sites, f.symm ⁻¹' presentSet pp d V i,
    f.symm ⁻¹' futureSet pp d V i⟩

set_option maxHeartbeats 400000 in
/-- The reindexing used by the arithmetic receiver leaves both leg
sets and all sites exactly as prescribed on the original day. -/
theorem valued_layout (q : ℕ)
    (iY : ∀ i, (Z ◇ ampR Z q).toReg i ≃ Y i) (pp : Fin P) {ε : ℝ} (step : b.step l = ε) :
    beltLayout (P := P) ((ValuedProducts.both s p Z 0 t q).reindex (T := Y) iY)
      (ValuedProducts.reindexedLeg (Y := Y) s p Z 0 t q iY) pp (fun v => m (τ v)) l =
    ⟨(bank X P m t ε q (τ l)).W.gen.portLayout, (bank X P m t ε q (τ l)).sites,
      (leg X P m t ε q (τ l)).symm ⁻¹' presentSet pp m (X.prod (pad X q)) (τ l),
      (leg X P m t ε q (τ l)).symm ⁻¹' futureSet pp m (X.prod (pad X q)) (τ l)⟩ := by
  let read (a : Ordered l (row X P m q (τ l))) : BeltLayout :=
    ⟨a.2.1.W.gen.portLayout, a.2.1.sites,
      (a.2.2.1.trans a.2.2.2).symm ⁻¹' presentSet pp m (X.prod (pad X q)) (τ l),
      (a.2.2.1.trans a.2.2.2).symm ⁻¹' futureSet pp m (X.prod (pad X q)) (τ l)⟩
  exact congrArg read (valued_ordered X τ k s p t l P m q step)

namespace BeltLayout

open VolumeComparison Puiseux OperandLetters OperandSheets

variable {D : Design} {J L : Type} [Fintype J] [Field L] [NumberField L]
    {A : Type} [Fintype A] {a : Scored.Bank A}

/-- A bank and its two projections, with no dependence on the direction. -/
def atWindow (r : OperandSheets.Window D a J L) : BeltLayout :=
  ⟨a.W.gen.portLayout, a.sites, r.present, r.future⟩

private def make (w : BeltLayout) (h : w.sites.Nonempty)
    (u : Placement D w.M J L) (last : Bool → (Block w.M J L)ˣ)
    (R : ℝ) (dir : Bool) : RowData J L :=
  ⟨w.M, Address D.I D.q, Address D.J D.q, D.pair.term R dir, D.pair.term R (!dir),
    u.point, u.ref, last dir, last (!dir), w.present, w.future, w.sites, h,
    D.pair.radius R dir, D.pair.radius R (!dir)⟩

omit [HasFullValueGroup] in
private theorem make_congr {v w : BeltLayout} (h : v = w)
    (hv : v.sites.Nonempty) (hw : w.sites.Nonempty)
    (u : Placement D v.M J L) (last : Bool → (Block v.M J L)ˣ)
    (R : ℝ) (dir : Bool) :
    make v hv u last R dir =
    make w hw (cast (congrArg (fun a => Placement D a J L) (congrArg BeltLayout.M h)) u)
      (cast (congrArg (fun a => Bool → (Block a J L)ˣ) (congrArg BeltLayout.M h)) last)
      R dir := by
  subst w
  rfl

variable {M N : PortLayout}

/-- Transport each gate and preparation along the layout identity. -/
def placement (e : M = N) (u : Placement D M J L) : Placement D N J L :=
  cast (congrArg (fun a => Placement D a J L) e) u

/-- Both terminal actions use the very same identification. -/
def terminal (e : M = N) (last : Bool → (Block M J L)ˣ) : Bool → (Block N J L)ˣ :=
  cast (congrArg (fun a => Bool → (Block a J L)ˣ) e) last

variable {G : ValuedEnvironment ℕ} {P : ℕ} [NeZero P]
    {n : ℕ → ℕ} [∀ i, NeZero (n i)] {W : Reg ℕ}
    (H : ValuedReading.Product G W) (leg : ∀ i, W i ≃ (H.wire i).gen.portLayout.port)
    (pp : Fin P) (l : ℕ)

local notation "bank₁" => ValuedReading.Product.bank (receiverProduct (P := P) (m := n) H) l
local notation "leg₁" => receiverLeg (P := P) (m := n) H leg l

/-- With this layout the same placements on the belt give the entire
ordered sheet, including the terminal values on the actual windows. -/
theorem data_on_belt (v : OperandSheets.Window D a J L)
    (e : (⟨(bank₁).W.gen.portLayout, (bank₁).sites,
        (leg₁).symm ⁻¹' presentSet pp n W l,
        (leg₁).symm ⁻¹' futureSet pp n W l⟩ : BeltLayout) = atWindow v)
    (R : ℝ) (dir : Bool) :
    let eqn : a.W.gen.portLayout = (bank₁).W.gen.portLayout := congrArg BeltLayout.M e.symm
    (v.sheet R dir).data =
      ((onBelt (m := n) H leg pp l (placement eqn v.placement)
        (terminal eqn v.last)).sheet R dir).data := by
  exact make_congr e.symm ⟨a.anchor, a.anchor.property⟩
    ⟨(bank₁).anchor, (bank₁).anchor.property⟩ v.placement v.last R dir

end BeltLayout

open VolumeComparison Puiseux OperandLetters OperandSheets

variable {J L : Type} [Fintype J] [Field L] [NumberField L]
    (D : Design) (A : ∀ u, Fin (D.g u) → Reg ℕ)
    (cf : ∀ u a i, GHZ.Config (A u a i)) (f : ∀ u i, X i ≃ ∀ a, A u a i)
    (pp : Fin P) {ε : ℝ}

local notation "bank₂" => bank X P m t ε D.q (τ l)
local notation "rawH" u:max =>
  ValuedReading.Product.reindex (T := Y) (ValuedProducts.both s p Z 0 t D.q) u
local notation "rawLeg" u:max => ValuedProducts.reindexedLeg (Y := Y) s p Z 0 t D.q u

set_option maxHeartbeats 400000 in
/-- At the receiver, read the prescribed window of the raw day with
its actual placements and both final matrices, in either order. -/
theorem valued_window (step : b.step l = ε) (e : ∀ v, (Z ◇ ampR Z D.q).toReg v ≃ Y v)
    (u : D.I → (Block (bank₂).W.gen.portLayout J L)ˣ)
    (last : Bool → (Block (bank₂).W.gen.portLayout J L)ˣ) (R : ℝ) (dir : Bool) :
    let v := window X P m D A cf f (τ l) pp t ε u last
    let eqn := congrArg BeltLayout.M (valued_layout (Y := Y) X τ k s p t l P m D.q e pp step).symm
    (v.sheet R dir).data =
      ((onBelt (X := Y) (m := fun i => m (τ i)) (rawH e) (rawLeg e) pp l
        (BeltLayout.placement eqn v.placement) (BeltLayout.terminal eqn last)).sheet R dir).data :=
  BeltLayout.data_on_belt (W := Y) (n := fun i => m (τ i)) (rawH e) (rawLeg e) pp l
    (window X P m D A cf f (τ l) pp t ε u last)
    (valued_layout (Y := Y) X τ k s p t l P m D.q e pp step) R dir

end
end SectionConjecture.LogBound.PriceChange.FixedPorts
