import SectionConjecture.LogBound.ArchDecay.Gates
import SectionConjecture.LogBound.WindowPrice.List

/-!
# Uniform complex tails after scanning and both last gates

Lemma 22.1 (`lem:compile5`) and §23.7. Apply the clip
before restoring the gates. Pass to the present using the
order and translation properties of the [S] scan.
-/

namespace SectionConjecture.LogBound.ArchDecay

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Window
open Schanuel.Circuit Schanuel.ShiftedLattice Filter
open Circuit.LatticeAction
open WireDecay (Bound decay)
open Volume (Decay)
open scoped Kronecker Classical

variable {ι α : Type} {W : Env ι} {X Y : ThermalReg W.thermalScale}
  [Presentation.Sound]

open ScanReading (Product)
variable {L C H K : ℝ} {u v : Term α}

/-- Both directions of the relative comparison are charged to
the same function in signal units. -/
def Covered (a : Decay) (L : ℝ) {p : ℝ} (z : WindowPrice.Reading u v p) : Prop :=
  a.Controls L z.x z.y ∧ a.Controls L z.y z.x

/-- A common tail bound for all entries suffices for the two
orders, without identifying their underlying lattices. -/
theorem controlled {n : ℕ} {q : ℝ} {z : Fin n → WindowPrice.Reading u v q}
    {D : Decay} (hn : 0 < n) (hL : 0 < L) (hz : ∀ i, Covered D L (z i)) :
    (WindowPrice.operands z hn hL).Controlled D ∧
      (WindowPrice.operands z hn hL).reverse.Controlled D :=
  ⟨fun i => (hz i).1, fun i => (hz i).2⟩

variable [HasCellAction] [HasInterchange] {P : ℕ} [NeZero P] (p : Fin P)
  {m : ι → ℕ} [∀ i, NeZero (m i)] {G : Product W X}
  {V : α → (beltP P m ◇ X) ⇝ (beltP P m ◇ X)} {r : Bool → ℝ} {o : α}
  {T : Bool → X ⇝ X} {Q : (rackP m ◇ X) ⇝ (rackP m ◇ X)} {a b d : ℝ}

/-- At each window the baseline is the very same active tensor
with one passive present. -/
theorem scan_clip {s : ℝ} (hu : u.Sealed o s) (ho : V o = idG) (g : Product W X)
    (A : X ⇝ X) :
    let F := ((Product.origin W (beltP P m)).prod g).x
    let y := u.read (fun i => (V i).enter F)
    Strip (scan p (((MatrixIso.ident (beltP P m)).par A).enter y))
      (((MatrixIso.ident (rackP m)).par A).enter
        (((Product.origin W (rackP m)).prod g).x)) s := by
  intro F y
  have h := hu.strip fun i => (V i).enter F
  rw [ho, ScanReading.identity] at h
  have hs := scan_flag.strip h p
  dsimp only [F] at hs
  rw [g.scan_origin p m] at hs
  rw [ScanReading.commute]
  exact interval hs _

/-- Exponential decay on the active factors and scaled bounds for
the three restored gates imply the uniform estimate for the two
operands of the actual compiled reading. -/
theorem window (hL : 0 < L) (hC : 0 < C) (h : Rate G (L * C))
    (hu : u.Sealed o (r false)) (hv : v.Sealed o (r true)) (ho : V o = idG)
    (hr : ∀ i, r i ≤ L * H) (ht : Within (T false) a) (ht' : Within (T true) b)
    (hq : Within Q d) (hk : a + (d + b) ≤ L * K) :
    Covered (decay hC H K) L
      ((((Product.origin W (beltP P m)).prod G).compile hu hv ho).reading p T Q) := by
  have hx := (scan_clip p hu ho G (T false)).mono (hr false)
  have hy := (interval (scan_clip p hv ho G (T true)) Q).mono (hr true)
  have hh := (link ht ht' hq).mono hk
  have hz := h.passive (rackP m)
  let U := (MatrixIso.ident (rackP m)).par (T false)
  let V' := (MatrixIso.ident (rackP m)).par (T true)
  exact ⟨WireDecay.chain hL hC hx hy (transport hz.inward U)
      (transport (transport hz.outward V') Q) hh,
    WireDecay.chain hL hC hy hx (transport (transport hz.inward V') Q)
      (transport hz.outward U) hh.symm⟩

end
end SectionConjecture.LogBound.ArchDecay
