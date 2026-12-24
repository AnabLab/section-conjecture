import SectionConjecture.LogBound.TapPrices.Realize
import SectionConjecture.LogBound.WireDecay.Window

/-!
# Ordinary wires in the finite price system

Lemma 22.1 (`lem:compile5`). The temperature multiplier of
a tapped register is the step of the charge scale. It may be
different from the ambient comparison parameter. Use the
literal sites on both sides and keep the unshifted product.
-/

namespace SectionConjecture.LogBound.ValuedProducts

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan
open PeriodBounds Schanuel.Circuit FlagTests
open ValuedReading ValuedCenter

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    {k : DenseValueField} (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    {X Y : Safe (b.frost k)}

local notation "C₀" => PriceSystem.frost b k s p
local notation "W₀" => b.envₚ s p

omit [OperatorBounds] in
private theorem mild (t : ℝ) : (W₀).Mild (fun i => |t * b.step i| / b.eps i) := by
  refine ((W₀).mild_const |t|).of_le fun i => ?_
  rw [abs_mul, abs_of_pos (b.step_pos i)]
  exact (div_le_iff₀ (b.eps_pos i)).mpr
    (mul_le_mul_of_nonneg_left (b.step_le i) (abs_nonneg _))

/-- The exact wire, with its site on the step of the marked chart. -/
def wire (X : Safe (b.frost k)) (t : ℝ) : Product W₀ X.toReg :=
  Product.atom W₀ X.toReg (fun i => t * b.step i) (mild s p t)

/-- An unshifted product with a marked presentation by the same
sites and a zero-volume point. -/
def Presents (G : Product W₀ X.toReg) (x : Hall C₀ X) : Prop :=
  vol x = 0 ∧ vol G.native.lat = 0 ∧ ∃ q : Track X, x.val = q.lat C₀ ∧
    ∀ i, (q.tile i).gen = (G.wire i).gen

/-- The literal heated wire presents the diagonal point. -/
theorem diagonal (w : FlagTemplateLaws C₀) (hx : X.Warm) (t : ℝ) :
    Presents s p (X := X) (wire s p X t) ((C₀).ghz X t t) := by
  exact ⟨w.vol_ghz hx ..,
    WireBound.volume (W := W₀) (a := fun i => t * b.step i) (mild s p t) X.toReg,
    Track.wireAt X t, w.val_wire hx t, fun _ => rfl⟩

omit [OperatorBounds] in
private theorem nativeVol {η : Type} {V : ValuedEnvironment η} {D E : Reg η}
    [ValuedLatticeLaws] (A : Product V D) (B : Product V E) :
    vol (A.prod B).native.lat = vol A.native.lat + vol B.native.lat :=
  WireTensor.Source.volume_prod A.source B.source

namespace Presents

variable {G : Product (b.envₚ s p) X.toReg} {F : Product (b.envₚ s p) Y.toReg}
    {x : Hall (PriceSystem.frost b k s p) X} {y : Hall (PriceSystem.frost b k s p) Y}

/-- Tensor the unshifted products before taking any limits. -/
theorem prod (h : Presents s p (X := X) G x) (h' : Presents s p (X := Y) F y) (l : Laced C₀) :
    Presents s p (X := X ◇ Y) (G.prod F) (x ⊠ y) := by
  obtain ⟨hx, hx', q, he, hq⟩ := h
  obtain ⟨hy, hy', r, hf, hr⟩ := h'
  refine ⟨by rw [LatticeAction.vol_pack, hx, hy, add_zero], ?_, q.prod r,
    l.pack he hf, fun i => ?_⟩
  · exact (nativeVol G F).trans
      ((congrArg₂ (· + ·) hx' hy').trans (zero_add _))
  · change ((q.tile i).gen.prod (r.tile i).gen) = _
    rw [hq, hr]
    rfl

/-- The price marks disappear exactly, since both volumes vanish. -/
theorem value (h : Presents s p (X := X) G x) : x.val = G.native.lat := by
  obtain ⟨hx, hg, q, he, hq⟩ := h
  have hv : vol x.val = 0 := by
    rw [← Zone.liftH_vol, hx]
    simp
  have eq : TapPrices.bare s p q = G.native := by
    apply ValuedPresentation.ext
    intro i
    exact congrArg Gen.pp (hq i)
  rw [he, TapPrices.paid, eq] at hv ⊢
  have h₀ : move G.native.lat (fun _ => 0) = G.native.lat := shift_zero _
  exact (unique _ (hv.trans ((congrArg vol h₀).trans hg).symm)).trans h₀

/-- The product is in the finite origin component on its native bulk. -/
theorem plays (h : Presents s p (X := X) G x) : G.Plays := by
  unfold Product.Plays
  rw [← value s p h]
  exact x.point.same

/-- Read the marked point on the very product used to compile. -/
theorem point (h : Presents s p (X := X) G x) : G.point (plays s p h) = x.point :=
  Component.ext (value s p h).symm

end Presents

end
end SectionConjecture.LogBound.ValuedProducts
