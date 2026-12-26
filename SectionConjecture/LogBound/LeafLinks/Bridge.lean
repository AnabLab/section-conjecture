import SectionConjecture.LogBound.MarkedWindows.TemplateProducts
import SectionConjecture.LogBound.PassiveWindows.TemplateProducts
import SectionConjecture.LogBound.TemplateWires.Labels
import SectionConjecture.LogBound.TemplateWires.Complex

/-!
# The same binary template in the hall and the cell

Proof-TemplateProducts §4 and Addendum W3. Match the diagonal
wires at the actual temperature scale. The two interpolation
identities give the same midpoint in the cell. Balance separates
its first factor without any choice of Fourier coordinates on
the other factor. Carry the equality through the ordered product
and use a zero-width first digit for the spare origin.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit

variable {ι : Type} {b : ChargeScale ι} {s : ι → Side}
    {p : ∀ i, ThermalPrice.Thermal (b.t i)} {X : Safe b.arch}

/-- At a common scale, dyadic warm registers are warm in the cell. -/
theorem warm_post (hs : b.step = b.eps) (hx : X.Warm) (hd : X.toReg.Dyadic) :
    X.post.Warm := by
  refine ThermalReg.HasRate.warm (c := X.rate) ?_ hd
  change Filter.Tendsto (fun i => b.eps i ^ 2 * Real.log (X.dim i)) b.U _
  rw [← hs]
  exact hx.hasRate

variable [OperatorBounds] (L : FlagTests.FlagTemplateLaws (.arch b s p))
    (T : GHZ.System (b.env s p)) (hs : b.step = b.eps)

local notation "C" => PriceSystem.arch b s p

include L hs in
/-- Both definitions of a wire use the same single-leg generators. -/
theorem toCell_wire (hx : X.Warm) (hd : X.toReg.Dyadic) (a : ℝ) :
    ((C).ghz X a a).toCell = T.ghz X.post a a := by
  apply Cell.ext
  rw [Zone.val_toCell, L.val_wire hx, FlagTests.Track.wireAt,
    FlagTests.Track.lat_wire, T.val_wire (warm_post hs hx hd)]
  change (Scroll.arch _ s p).lat = _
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

include L hs in
/-- The positive-interval template of the price system becomes the
GHZ template of the same width in the cell. -/
theorem toCell_ghz (hx : X.Warm) (hd : X.toReg.Dyadic) {a t : ℝ} (h : a ≤ t) :
    ((C).ghz X a t).toCell = T.ghz X.post a t := by
  let c := fun i => (hd.nonempty_config i).some
  have he : (FlagTests.shear X (fun i => TemplateWires.bits (c i))).toDoor =
      GHZ.shear X.post c := by
    simp only [FlagTests.shear, TemplateWires.agreement]
    rfl
  have hm := congrArg Zone.toCell (L.midpoint hx (fun i => TemplateWires.bits (c i))
    (show a ≤ 2 * t - a by linarith))
  rw [Zone.toCell_chord, Zone.toCell_run, Zone.toCell_pack, Zone.toCell_pack,
    toCell_wire L T hs hx hd, toCell_wire L T hs hx hd, he,
    TemplateWires.complex_chord T (warm_post hs hx hd) c h,
    show (a + (2 * t - a)) / 2 = t by ring] at hm
  refine first_eq ?_ (T.balanced_ghz ..) hm.symm
  have hb := L.balanced_ghz X a t
  unfold Circuit.Balanced at hb ⊢
  rw [← Zone.toCell_hallO (s := s) (p := p) (A := X), ← Zone.toCell_pack, ← Zone.toCell_pack,
    Zone.dist_toCell, Zone.dist_toCell]
  exact hb

variable {g : ℕ}

include L hs in
/-- The two template products use the same tuple coordinates at every
step of their recursion. -/
theorem toCell_templates (D : Fin g → Safe b.arch) (u : Fin g → ℝ)
    (hw : ∀ j, (D j).Warm) (hd : ∀ j, (D j).toReg.Dyadic) (hu : ∀ j, 0 ≤ u j) :
    (ValuedProducts.templates (C) D u).toCell =
      ArchProducts.templates T (fun j => (D j).post) u := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [ValuedProducts.templates, Zone.toCell_run, Zone.toCell_pack,
      toCell_ghz L T hs (hw 0) (hd 0) (hu 0),
      ih (Fin.tail D) (Fin.tail u) (fun j => hw j.succ) (fun j => hd j.succ)
        (fun j => hu j.succ), ArchProducts.templates]
    rfl

open ArchProducts in
/-- Prepending a digit at width zero puts the origin on its register,
in the tuple order given by the first digit and the remaining digits. -/
theorem prepend_origin (B : ThermalReg b.climate)
    (D : Fin g → ThermalReg b.climate) (u : Fin g → ℝ) :
    ∃ e : ∀ i, (B ◇ row D) i ≃ row (Fin.cons B D) i,
      run (MatrixIso.perm (X := row (Fin.cons B D)) (Y := B ◇ row D)
        fun i => (e i).symm) (templates T (Fin.cons B D) (Fin.cons 0 u)) =
          cellO (b.env s p) B ⊠ templates T D u := by
  have h (A : Fin (g + 1) → ThermalReg b.climate) (v : Fin (g + 1) → ℝ) :
      ∃ e : ∀ i, (A 0 ◇ row (Fin.tail A)) i ≃ row A i,
        run (MatrixIso.perm (X := row A) (Y := A 0 ◇ row (Fin.tail A))
          fun i => (e i).symm) (templates T A v) =
          T.ghz (A 0) 0 (v 0) ⊠ templates T (Fin.tail A) (Fin.tail v) := by
    rw [templates]
    refine ⟨fun i => Fin.consEquiv fun j => A j i, ?_⟩
    exact run_inv (X := Cell (b.env s p)) (MatrixIso.perm (X := A 0 ◇ row (Fin.tail A)) (Y := row A)
      fun i => Fin.consEquiv fun j => A j i) _
  specialize h (Fin.cons B D) (Fin.cons 0 u)
  rw [Fin.cons_zero, Fin.cons_zero, Fin.tail_cons, Fin.tail_cons, T.ghz_zero] at h
  exact h

include L hs in
/-- A product with a trailing origin, permuted into the physical
register, is a single permuted product with one extra zero width. -/
theorem toCell_spare (D : Fin g → Safe b.arch) (B : Safe b.arch) (u : Fin g → ℝ)
    (hw : ∀ j, (D j).Warm) (hd : ∀ j, (D j).toReg.Dyadic) (hu : ∀ j, 0 ≤ u j)
    (π : ∀ i, (TapTemplates.row D ◇ B) i ≃ X i) :
    let A : Fin (g + 1) → ThermalReg b.climate := Fin.cons B.post (fun j => (D j).post)
    ∃ φ : ∀ i, X.post i ≃ ∀ j, A j i,
      (run (AdmissibleGate.perm π)
        (ValuedProducts.templates (C) D u ⊠ hallO (C) B)).toCell =
      run (MatrixIso.perm (X := ArchProducts.row A) (Y := X.post) fun i => (φ i).symm)
        (ArchProducts.templates T A (Fin.cons 0 u)) := by
  intro A
  obtain ⟨e, he⟩ := prepend_origin T B.post (fun j => (D j).post) u
  refine ⟨fun i => ((π i).symm.trans (Equiv.prodComm _ _)).trans (e i), ?_⟩
  rw [Zone.toCell_run, Zone.toCell_pack, Zone.toCell_hallO, toCell_templates L T hs D u hw hd hu]
  have h := congrArg (fun x => run (MatrixIso.perm (X := (TapTemplates.row D ◇ B).post)
    (Y := X.post) π) (run swapG x)) he
  rw [run_swap, ← run_seq, ← run_seq, MatrixIso.perm_swapG, MatrixIso.perm_seq,
    MatrixIso.perm_seq] at h
  exact h.symm

end
end SectionConjecture.LogBound.LeafLinks
