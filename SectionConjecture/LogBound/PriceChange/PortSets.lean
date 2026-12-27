import SectionConjecture.LogBound.OperandSheets.Belts
import SectionConjecture.LogBound.PriceChange.Plain

/-!
# Window coordinates on the two wire banks

Trwindow 209–222 and Proof-TemplateProducts §5. The same window has
the same belt width at the two readings. The active rows may be
numbered differently. Pulling the receiver sets back to the source
ports preserves the present, future and nonpast projections.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Window
open scoped Classical

namespace FullRows

variable {ι κ A B : Type} {P : ℕ} [NeZero P]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {n : κ → ℕ} [∀ l, NeZero (n l)]
    {X : Reg ι} {Y : Reg κ} {i : ι} {l : κ}
    (r : (belt P m) i × X i ≃ A) (s : (belt P n) l × Y l ≃ B)
    (h : m i = n l) (e : X i ≃ Y l)

/-- Match the ports by going back to the physical rows, preserving the
belt coordinate and applying the active row identification. -/
def matchLeg : A ≃ B :=
  r.symm.trans (((finCongr (congrArg (P * ·) h)).prodCongr e).trans s)

omit [NeZero P] in
private theorem cast_ranges (pp : Fin P) {a b : ℕ} (hab : a = b) (j : Fin (P * a)) :
    (finCongr (congrArg (P * ·) hab) j ∈ Set.range (port pp b) ↔
      j ∈ Set.range (port pp a)) ∧
    (finCongr (congrArg (P * ·) hab) j ∈ Set.range (seat pp b) ↔
      j ∈ Set.range (seat pp a)) := by
  subst b
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The active identification drops out of both membership tests. -/
theorem matchLeg_sets (pp : Fin P) :
    matchLeg r s h e ⁻¹' (s.symm ⁻¹' presentSet pp n Y l) =
      r.symm ⁻¹' presentSet pp m X i ∧
    matchLeg r s h e ⁻¹' (s.symm ⁻¹' futureSet pp n Y l) =
      r.symm ⁻¹' futureSet pp m X i := by
  constructor <;> ext x <;>
    simp only [Set.mem_preimage, matchLeg, Equiv.trans_apply, Equiv.symm_apply_apply]
  · exact (cast_ranges pp h (r.symm x).1).1
  · have hc := cast_ranges pp h (r.symm x).1
    exact and_congr hc.2 (not_congr hc.1)

/-- When both readings are given in one port type, the order used by
the receiver preparation gives literal equality of the two sets. -/
theorem common_order_sets (pp : Fin P) :
    let order := (finCongr (congrArg (P * ·) h)).prodCongr e
    let t := order.symm.trans r
    t.symm ⁻¹' presentSet pp n Y l = r.symm ⁻¹' presentSet pp m X i ∧
    t.symm ⁻¹' futureSet pp n Y l = r.symm ⁻¹' futureSet pp m X i := by
  intro order t
  have eq : matchLeg r t h e = Equiv.refl _ := by
    apply Equiv.ext
    intro x
    change r (order.symm (order (r.symm x))) = x
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have ht := matchLeg_sets r t h e pp
  rw [eq] at ht
  exact ht

variable (R : Type*) [Zero R] [One R] [DecidableEq A] [DecidableEq B]

/-- Pulling a coordinate projection back along a port bijection. -/
theorem proj_submatrix (u : A ≃ B) {S : Set B} {T : Set A}
    [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] (h : u ⁻¹' S = T) :
    (proj R S).submatrix u u = proj R T := by
  subst T
  ext a a'
  simp only [Matrix.submatrix_apply, proj, Matrix.diagonal_apply, u.apply_eq_iff_eq,
    Set.mem_preimage]

/-- The present block of the positive row and the two fills of both
signs agree after the same change of port numbering. -/
theorem matchLeg_proj (pp : Fin P) :
    let u := matchLeg r s h e
    (proj R (s.symm ⁻¹' presentSet pp n Y l)).submatrix u u =
        proj R (r.symm ⁻¹' presentSet pp m X i) ∧
    (proj R (s.symm ⁻¹' futureSet pp n Y l)).submatrix u u =
        proj R (r.symm ⁻¹' futureSet pp m X i) ∧
    (proj R (s.symm ⁻¹' presentSet pp n Y l ∪ s.symm ⁻¹' futureSet pp n Y l)).submatrix u u =
        proj R (r.symm ⁻¹' presentSet pp m X i ∪ r.symm ⁻¹' futureSet pp m X i) := by
  obtain ⟨hp, hf⟩ := matchLeg_sets r s h e pp
  refine ⟨proj_submatrix R _ hp, proj_submatrix R _ hf, proj_submatrix R _ ?_⟩
  rw [Set.preimage_union, hp, hf]

section Receiver

open PadicSchanuel.LocalWeights

variable [HasFullValueGroup] {W : ValuedEnvironment ℕ}
    {Z Z' : Reg ℕ} {d : ℕ → ℕ} [∀ j, NeZero (d j)] {j : ℕ}
    (G : ValuedReading.Product W Z) (f : ∀ g, Z g ≃ (G.wire g).gen.portLayout.port)
    (π : ∀ g, Z g ≃ Z' g) (hd : m i = d j) (a : X i ≃ Z j)

omit [DecidableEq A] in
/-- Reindexing the active rows changes the receiver leg by the inverse
bijection. The resulting port identification is independent of this choice. -/
theorem matchLeg_reindex :
    matchLeg r (receiverLeg (P := P) (m := d) (G.reindex π)
      (fun g => (π g).symm.trans (f g)) j) hd (a.trans (π j)) =
    matchLeg r (receiverLeg (P := P) (m := d) G f j) hd a := by
  apply Equiv.ext
  intro x
  exact Prod.ext rfl (congrArg (f j) ((π j).symm_apply_apply (a (r.symm x).2)))

end Receiver

end FullRows

namespace OperandSheets

open FullRows OperandLetters PlacementMean Schanuel.Pairing PadicSchanuel.LocalWeights

variable {L K : Type} [Fintype L] [Field K] [NumberField K]
    {ι : Type} {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)] {X : Reg ι}
    {i : ι} {D : Design} {A : Scored.Bank ((belt P m) i × X i)}
    (r : (belt P m) i × X i ≃ A.Leg) (pp : Fin P)
    (u : Placement D A.W.gen.portLayout L K) (last : Bool → (Block A.W.gen.portLayout L K)ˣ)

/-- Source window in the numbering of the compiled bank. Its forward
sheet has the raw fields of the issued row at either sign. -/
def onSource : Window D A L K where
  placement := u
  last := last
  present := r.symm ⁻¹' presentSet pp m X i
  future := r.symm ⁻¹' futureSet pp m X i
  disjoint := Set.disjoint_left.mpr (fun _ hp hf => hf.2 hp)

variable [HasFullValueGroup] {W : ValuedEnvironment ℕ}
    {Y : Reg ℕ} {n : ℕ → ℕ} [∀ l, NeZero (n l)] {l : ℕ}
    (G : ValuedReading.Product W Y) (f : ∀ g, Y g ≃ (G.wire g).gen.portLayout.port)
    (h : m i = n l) (e : X i ≃ Y l)

local notation "B₀" => ValuedReading.Product.bank (receiverProduct (P := P) (m := n) G) l

/-- The two sheets may have different placements and last gates.
Their sets of ports are related by the same identification as the
coordinate rows. This applies before rounding and in either order. -/
theorem onSource_sets
    (v : Placement D (B₀).W.gen.portLayout L K)
    (T : Bool → (Block (B₀).W.gen.portLayout L K)ˣ) (R : ℝ) (dir : Bool) :
    let σ := matchLeg r (receiverLeg (P := P) (m := n) G f l) h e
    let a := (onSource (A := A) r pp u last).sheet R dir
    let b := (onBelt (m := n) G f pp l v T).sheet R dir
    σ ⁻¹' b.present = a.present ∧ σ ⁻¹' b.future = a.future := by
  dsimp only
  rw [belt_present, belt_future]
  exact matchLeg_sets r (receiverLeg (P := P) (m := n) G f l) h e pp

end OperandSheets

namespace PriceChange

open Filter Schanuel.Circuit OAI.Analysis.Harmonic CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open FinitePanels PassiveWindows Schanuel.Pairing
open FullRows OperandSheets
open scoped Alphabet

local instance portSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    (B : OperandLetters.Design) {X : ThermalReg c.F.W.thermalScale}
    (g : B.I → beltP P c.w.m ◇ X ⇝ beltP P c.w.m ◇ X)
    {p' : ∀ i, ThermalPrice.Thermal (c.F.W.t i)}
    (he : ∀ᶠ i in c.F.W.U, c.F.W.price i = p' i) (G : GHZ.System (modify c.F.W p'))
    (hw : X.Warm) (D : ∀ l, Fin (B.g l) → ThermalReg c.F.W.thermalScale)
    (cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, X i ≃ ∀ j, D l j i)
    (τ : ℝ) {R : ℝ} (hR : 0 < R) (i : c.ι) (pp : Fin P)

local notation "A₀" => physicalCode (c := c) B g he G hw D cf π τ hR
local notation "leg₀" => physicalLeg (c := c) B g he G hw D cf π τ hR i
local notation "reg₀" => ThermalReg.toReg (X ◇ ampR X B.q)

/-- The forward source sheet is the unrounded row of the physical
instruction, including the two clipping floors of its compilation. -/
theorem physical_data {L K : Type} [Fintype L] [Field K] [NumberField K]
    (u : Placement B ((A₀).bank i).W.gen.portLayout L K)
    (last : Bool → (Block ((A₀).bank i).W.gen.portLayout L K)ˣ) :
    ((onSource (A := (A₀).bank i) (leg₀) pp u last).sheet R false).data =
    (⟨((A₀).bank i).W.gen.portLayout, OperandLetters.Address B.I B.q,
      OperandLetters.Address B.J B.q, B.pair.term R false, B.pair.term R true,
      u.point, u.ref, last false, last true, (leg₀).symm ⁻¹' presentSet pp c.w.m (reg₀) i,
      (leg₀).symm ⁻¹' futureSet pp c.w.m (reg₀) i, ((A₀).bank i).sites,
      ⟨((A₀).bank i).anchor, ((A₀).bank i).anchor.property⟩,
      (A₀).r false, (A₀).r true⟩ : RowData L K) := rfl

open Tensor PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open Schanuel.ShiftedLattice OAI.Analysis FlagTests ValuedCenter
open scoped ValuedScan

/-- The physical projections are the receiver projections pulled back
along the original port identification, even when the receiver has
reordered the active rows before reading the bank. -/
theorem physical_projections [HasFullValueGroup] {b : ChargeScale ℕ}
    {K : DenseValueField} (s : ℕ → Side) (p : ∀ l, NonarchimedeanPrice ℂ (b.t l))
    (Z : Safe (b.frost K)) (t : ℝ) {Y : Reg ℕ}
    (ρ : ∀ l, (Z ◇ ampR Z B.q).toReg l ≃ Y l)
    {n : ℕ → ℕ} [∀ l, NeZero (n l)] (l : ℕ) (h : c.w.m i = n l)
    (e : (reg₀) i ≃ (Z ◇ ampR Z B.q).toReg l) (F : Type*) [Zero F] [One F] :
    let H := ValuedProducts.both s p Z 0 t B.q
    let u := matchLeg (leg₀)
      (receiverLeg (P := P) (m := n) H (ValuedProducts.bothLeg s p Z 0 t B.q) l) h e
    let v := receiverLeg (P := P) (m := n) (H.reindex ρ)
      (ValuedProducts.reindexedLeg s p Z 0 t B.q ρ) l
    (proj F (v.symm ⁻¹' presentSet pp n Y l)).submatrix u u =
        proj F ((leg₀).symm ⁻¹' presentSet pp c.w.m (reg₀) i) ∧
    (proj F (v.symm ⁻¹' futureSet pp n Y l)).submatrix u u =
        proj F ((leg₀).symm ⁻¹' futureSet pp c.w.m (reg₀) i) ∧
    (proj F (v.symm ⁻¹' presentSet pp n Y l ∪ v.symm ⁻¹' futureSet pp n Y l)).submatrix u u =
        proj F ((leg₀).symm ⁻¹' presentSet pp c.w.m (reg₀) i ∪
          (leg₀).symm ⁻¹' futureSet pp c.w.m (reg₀) i) := by
  intro H u v
  have hu : matchLeg (leg₀) v h (e.trans (ρ l)) = u :=
    matchLeg_reindex (leg₀) H (ValuedProducts.bothLeg s p Z 0 t B.q) ρ h e
  rw [← hu]
  exact matchLeg_proj (leg₀) v h (e.trans (ρ l)) F pp

end PriceChange

end
end SectionConjecture.LogBound
