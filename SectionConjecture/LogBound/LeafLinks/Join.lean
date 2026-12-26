import SectionConjecture.LogBound.FinitePanels.Scan
import SectionConjecture.LogBound.PassiveWindows.Align
import SectionConjecture.LogBound.ArchProducts.Input

/-!
# The spectral register and the passive factors of one sampled leaf

Lemma 22.1, trmean.tex 53–58, trwindow.tex 209–221 and
Proof-TemplateProducts §§2 and 6. Keep the belt first, and keep
a common spectator and ordering for all leaves of the tree.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction FinitePanels PassiveWindows
open scoped Classical

local instance : InterpolationSystem := recovery.sky

variable {ι : Type} {W : Env ι} {B X D Q Y Z : ThermalReg W.thermalScale}

/-- Regroup the empty slots with the template before interleaving
the two trays. This gate does not involve the frequency register. -/
def order (w : (X ◇ D ◇ Q) ◇ Y ⇝ Z) : (X ◇ D) ◇ (Q ◇ Y) ⇝ Z :=
  invG assocG ⨟ (assocG ⨷ idG) ⨟ w

/-- An arbitrary state after the sampled gate may still couple
the sample and the active register. Only reassociate the slots
that have been left untouched. -/
theorem regroup (w : (X ◇ D ◇ Q) ◇ Y ⇝ Z) (u : Cell W (B ◇ X))
    (d : Cell W D) (q : Cell W Q) (y : Cell W Y) :
    run (idG ⨷ w) (run assocG (run assocG (u ⊠ (d ⊠ q)) ⊠ y)) =
      augment (order w) (q ⊠ y) (run assocG (u ⊠ d)) := by
  unfold augment order
  circuit

/-- Apply the same active gate with two different amounts of
origin padding. After the change of order the two cells agree. -/
theorem join_padded {n : ℕ} (w : (X ◇ ampR X n ◇ Q) ◇ Y ⇝ Z)
    (g : B ◇ X ⇝ B ◇ X) (x : Cell W X) (y : Cell W Y) :
    run (idG ⨷ w) (run assocG
        (run (invG assocG ⨟ (g ⨷ idG) ⨟ assocG)
          (cellO W B ⊠ x ⊠ cellO W (ampR X n ◇ Q)) ⊠ y)) =
      augment (order w) (cellO W Q ⊠ y)
        ((invG assocG ⨟ (g ⨷ idG) ⨟ assocG).enter
          (cellO W B ⊠ x ⊠ amp (cellO W X) n)) := by
  have he {A : ThermalReg W.thermalScale} (f : A ⇝ A) (z : Cell W A) :
      f.enter z = run f z := Cell.ext (Cell.run_val f z).symm
  rw [he, ArchProducts.empty, (HasCellAction.wired W).base_pair]
  rw [run_seq, run_seq, run_inv_assoc, run_par, run_id,
    run_seq, run_seq, run_inv_assoc, run_par, run_id]
  exact regroup w _ _ _ _

variable {P N n : ℕ} [NeZero P] [NeZero N] {m : ι → ℕ} [∀ i, NeZero (m i)]

/-- Transport the sampled gate with the same equality of widths
used by `PassiveWindows.transfer`. -/
def gate (hp : P = N) (g : beltP N m ◇ X ⇝ beltP N m ◇ X) :
    beltP P m ◇ X ⇝ beltP P m ◇ X := by
  subst N
  exact g

/-- Expose the dyadic part of the moving tray, keeping the
scalar operand and the old moving tray together. -/
def layout (hd : D = ampR X n ◇ Q) (w : (X ◇ D) ◇ Y ⇝ Z) :
    (X ◇ ampR X n) ◇ (Q ◇ Y) ⇝ Z := by
  subst D
  exact order w

/-- The frequency cast and the tray identification only change
indices. The spectator is the same for every gate and input. -/
theorem transfer_padded (hp : P = N) (hd : D = ampR X n ◇ Q)
    (w : (X ◇ D) ◇ Y ⇝ Z) (g : beltP N m ◇ X ⇝ beltP N m ◇ X)
    (x : Cell W X) (y : Cell W Y) :
    transfer hp (run (idG ⨷ w) (run assocG
        (run (invG assocG ⨟ (g ⨷ idG) ⨟ assocG)
          (cellO W (beltP N m) ⊠ x ⊠ cellO W D) ⊠ y))) =
      augment (layout hd w) (cellO W Q ⊠ y)
        ((invG assocG ⨟ (gate hp g ⨷ idG) ⨟ assocG).enter
          (cellO W (beltP P m) ⊠ x ⊠ amp (cellO W X) n)) := by
  subst D N
  exact join_padded w g x y

section Trays

variable {F : Pod ι} {p : Pitch F} {s v u : p.Stock}
    {A R : Safe F.C.mood} (w : Board ι) (h : Couple s v u) (t : s.Tray) (q : v.Tray)

/-- The actual interleaving of the moving and scalar trays. -/
def trays : (A.post ◇ t.reg.post) ◇ (R ◇ q.reg).post ⇝
    ((A ◇ R) ◇ (h.tray t q).reg).post :=
  AdmissibleGate.toDoor (weaveG :
    ((A ◇ t.reg) ◇ (R ◇ q.reg)) ⇝ ((A ◇ R) ◇ (h.tray t q).reg))

/-- Join the sampled leaf to the scalar operand before taking
the window. Every scalar coordinate stays in the spectator. -/
theorem link (hp : P = w.P) (Q : ThermalReg F.W.thermalScale)
    (hd : t.reg.post = ampR A.post n ◇ Q)
    (g : w.Belt F ◇ A ⇝ w.Belt F ◇ A) (x : Hall F.C A) (y : Hall F.C (R ◇ q.reg)) :
    transfer (m := w.m) hp (joined w h t q
      (run (invG assocG ⨟ (g ⨷ idG) ⨟ assocG)
        (hallO F.C (w.Belt F) ⊠ (x ⊠ hallO F.C t.reg))) y).toCell =
      augment (layout hd (trays (A := A) (R := R) h t q)) (cellO F.W Q ⊠ y.toCell)
        ((invG assocG ⨟ (gate (m := w.m) hp (AdmissibleGate.toDoor g) ⨷ idG) ⨟ assocG).enter
          (cellO F.W (beltP P w.m) ⊠ (x.toCell ⊠ amp (cellO F.W A.post) n))) := by
  rw [joined, Zone.toCell_run, Zone.toCell_run, Zone.toCell_pack, Zone.toCell_run,
    Zone.toCell_pack, Zone.toCell_pack, Zone.toCell_hallO, Zone.toCell_hallO]
  exact transfer_padded (m := w.m) hp hd (trays (A := A) (R := R) h t q)
    (AdmissibleGate.toDoor g) x.toCell y.toCell

end Trays


end
end SectionConjecture.LogBound.LeafLinks
