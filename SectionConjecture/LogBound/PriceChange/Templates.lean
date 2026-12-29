import SectionConjecture.LogBound.PriceChange.Action

/-!
# The original valued templates at the supported prices

Section 23.8 and Proof-TemplateProducts §4. Apply the cell isometry
to the midpoint identity before identifying the complex template.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit

variable {ι : Type} {b : ChargeScale ι} {s : ι → Side}
    {p p' : ∀ i, ThermalPrice.Thermal (b.t i)} {X : Safe b.arch}

variable [OperatorBounds] (L : FlagTests.FlagTemplateLaws (.arch b s p))
    (T : GHZ.System (b.env s p')) (hs : b.step = b.eps)
    (he : ∀ᶠ i in b.U, p i = p' i)

open LeafLinks
local notation "send" => PriceChange.cell (W := b.env s p) (p' := p') he
local notation "C" => PriceSystem.arch b s p

include L hs in
/-- A wire has the same generators for both price systems. -/
theorem cell_wire (hx : X.Warm) (hd : X.toReg.Dyadic) (a : ℝ) :
    send ((C).ghz X a a).toCell = T.ghz X.post a a := by
  apply Cell.ext
  rw [cell_val, Zone.val_toCell, L.val_wire hx, FlagTests.Track.wireAt,
    FlagTests.Track.lat_wire, T.val_wire (warm_post hs hx hd)]
  change lat (W := b.env s p) (p' := p') he (Scroll.arch _ s p).lat = _
  rw [lat_rep]
  apply congrArg
  apply Rep.ext
  intro i
  change (Gen.wire (a * b.step i) (X i)).pp = (Gen.wire (a * b.eps i) (X i)).pp
  rw [hs]

private theorem first_eq {W : Env ι} {A B : ThermalReg W.thermalScale}
    {x y : Cell W A} {z w : Cell W B}
    (hx : Balanced (cellO W A) x) (hy : Balanced (cellO W A) y)
    (h : x ⊠ z = y ⊠ w) : x = y := by
  have he := (hx.symm.trans hy).sq_pack_left z w
  rw [h, dist_self] at he
  exact dist_eq_zero.mp (by nlinarith [sq_nonneg (dist z w)])

private theorem balanced {W : Env ι} {A : ThermalReg W.thermalScale}
    {q : ∀ i, ThermalPrice.Thermal (W.t i)}
    (e : ∀ᶠ i in W.U, W.price i = q i) {x y : Cell W A} (h : Balanced x y) :
    Balanced (cell e x) (cell e y) := by
  unfold Circuit.Balanced
  rw [← cell_pack, ← cell_pack, cell_dist, cell_dist]
  exact h

include L hs in
/-- The positive-interval template of the price system becomes the
GHZ template of the same width after changing the prices. -/
theorem cell_ghz (hx : X.Warm) (hd : X.toReg.Dyadic) {a t : ℝ} (h : a ≤ t) :
    send ((C).ghz X a t).toCell = T.ghz X.post a t := by
  let c := fun i => (hd.nonempty_config i).some
  have hsx : (FlagTests.shear X (fun i => TemplateWires.bits (c i))).toDoor =
      GHZ.shear X.post c := by
    simp only [FlagTests.shear, TemplateWires.agreement]
    rfl
  have hm := congrArg (fun y => send (Zone.toCell y)) (L.midpoint hx (fun i => TemplateWires.bits (c i))
    (show a ≤ 2 * t - a by linarith))
  rw [Zone.toCell_chord, Zone.toCell_run, Zone.toCell_pack, Zone.toCell_pack,
    cell_chord, cell_run, cell_pack, cell_pack,
    cell_wire L T hs he hx hd, cell_wire L T hs he hx hd, hsx,
    TemplateWires.complex_chord T (warm_post hs hx hd) c h,
    show (a + (2 * t - a)) / 2 = t by ring] at hm
  refine first_eq ?_ (T.balanced_ghz ..) hm.symm
  have hb := L.balanced_ghz X a t
  change Balanced (send (cellO (b.env s p) X.post)) _
  apply balanced (W := b.env s p) (q := p') he
  unfold Circuit.Balanced at hb ⊢
  rw [← Zone.toCell_hallO (s := s) (p := p) (A := X), ← Zone.toCell_pack, ← Zone.toCell_pack,
    Zone.dist_toCell, Zone.dist_toCell]
  exact hb

variable {g : ℕ}

include L hs in
/-- The two template products use the same tuple coordinates at every
step of their recursion. -/
theorem cell_templates (D : Fin g → Safe b.arch) (u : Fin g → ℝ)
    (hw : ∀ j, (D j).Warm) (hd : ∀ j, (D j).toReg.Dyadic) (hu : ∀ j, 0 ≤ u j) :
    send (ValuedProducts.templates (C) D u).toCell =
      ArchProducts.templates T (fun j => (D j).post) u := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [ValuedProducts.templates, Zone.toCell_run, Zone.toCell_pack, cell_run, cell_pack,
      cell_ghz L T hs he (hw 0) (hd 0) (hu 0),
      ih (Fin.tail D) (Fin.tail u) (fun j => hw j.succ) (fun j => hd j.succ)
        (fun j => hu j.succ), ArchProducts.templates]
    rfl


end
end SectionConjecture.LogBound.PriceChange
