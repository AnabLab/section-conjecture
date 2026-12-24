import SectionConjecture.LogBound.ValuedOutput.Ports
import SectionConjecture.LogBound.Scored.Program
import OAI.NumberTheory.Transcendence.VolumeComparison.Test

/-!
# A test on the bank ports and the row of the bank

A test of `VolumeComparison` and a scored row on a bank (`Scored.Program`) present the same
blocks with differently ordered ports. The test uses the bands `(Y → C) × M.port`: the flags at
the sites `Y` first, then the ports of `M` (`VolumeComparison.bands`, `stitch`). The bank uses
`B.Leg × (B.sites → J)`: the ports of the wire product first, then the flags
(`Scored.Bank.layout`, `Scored.Bank.flat`). Both matrices are zero off the synchronized flags and
are the blocks on them.

So, over the bank ports (`M = B.W.gen.portLayout`, `Y = B.sites`), the two generators have the
same valued volume when their blocks agree after a relabelling of the rows
(`volₚ_stitch_flat`). The ports differ by `Equiv.prodComm`, which is local
(`ValuedOutput.volₚ_equiv`).

* `volₚ_stitch_flat`: the stitched matrix on the bands and the flat matrix on the bank layout.
* `test_vol_eq_flat`: the frost volume of a test with port scalars `w` is the valued volume of
  the bank row whose blocks are the scaled evaluated blocks `w c • p.evalM (T.block i c)`, at the
  east hub.
* `test_vol_eq_program`: the same for a scored row `F : Scored.Program B Q C`
  (`Scored.Program.gen`, the presentation of the hub volume of the readings).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ValuedOutput

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Presentation Schanuel.ThermalPrice Tensor PeriodBounds VolumeComparison
open PadicSchanuel.LocalWeights

variable {X : Type} [Fintype X] (B : Scored.Bank X) {Q C : Type} [Fintype Q] [Fintype C]
  [Nonempty C]

/-- The flags of the bands and of the bank layout, interchanged, are local. -/
theorem local_bands_layout :
    (bands B.W.gen.portLayout B.sites C).net.Local (B.layout C).net
      (Equiv.prodComm (B.sites → C) B.Leg) :=
  fun _ _ _ h => ⟨h.2, h.1⟩

omit [Fintype Q] in
/-- The flat matrix of the bank, read with the ports interchanged and the rows relabelled, is the
stitched matrix of the blocks. -/
theorem flat_stitch (r : X ≃ B.Leg) (Bl : Q → C → Matrix B.Leg B.Leg ℂ)
    (A : Q → C → Matrix X B.Leg ℂ) (hA : ∀ i c x q, A i c x q = Bl i c (r x) q)
    (x : Q × B.Leg) (q : (bands B.W.gen.portLayout B.sites C).port) :
    B.flat A ((Equiv.prodCongr (Equiv.refl Q) r.symm) x)
      ((Equiv.prodComm (B.sites → C) B.Leg) q) =
      stitch B.W.gen.portLayout B.sites Bl x q := by
  obtain ⟨i, z⟩ := x
  obtain ⟨y, p⟩ := q
  by_cases hy : ∃ c, y = fun _ => c
  · obtain ⟨c, rfl⟩ := hy
    rw [stitch_sync _ _ _ ⟨_, B.anchor.2⟩]
    refine (B.flat_pin A i c (r.symm z) p).trans ?_
    rw [hA, Equiv.apply_symm_apply]
  · rw [stitch_off _ _ _ _ _ fun c h => hy ⟨c, h⟩]
    simp only [Scored.Bank.flat, Matrix.of_apply, Equiv.prodCongr_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk]
    split_ifs with h
    · exact absurd ⟨_, h⟩ hy
    · rfl

variable [HasFullValueGroup]

/-- **The stitched matrix on the bands and the flat matrix on the bank have the same valued
volume**, when the blocks agree after a relabelling `r` of the rows. -/
theorem volₚ_stitch_flat (r : X ≃ B.Leg) (Bl : Q → C → Matrix B.Leg B.Leg ℂ)
    (A : Q → C → Matrix X B.Leg ℂ) (hA : ∀ i c x q, A i c x q = Bl i c (r x) q)
    (hs : Surj (stitch B.W.gen.portLayout B.sites Bl)) (hf : Surj (B.flat A))
    (b : ValuedVolumeData) :
    (⟨bands B.W.gen.portLayout B.sites C, stitch _ _ Bl, hs⟩ : Gen (Q × B.Leg)).volₚ b =
      (⟨B.layout C, B.flat A, hf⟩ : Gen (Q × X)).volₚ b :=
  volₚ_equiv _ _ (Equiv.prodCongr (Equiv.refl Q) r.symm) (Equiv.prodComm (B.sites → C) B.Leg)
    (local_bands_layout B) (flat_stitch B r Bl A hA) b

variable {J K : Type} [Field K] [Fintype J] {box : DenseValueField}

/-- **The frost volume of a test is the valued volume of the bank row.** A test on the bank ports
with port scalars `w` has the frost volume, at the east hub, of the bank row whose blocks are its
scaled evaluated blocks, after a relabelling `r` of the rows. -/
theorem test_vol_eq_flat (T : VolumeComparison.Test B.W.gen.portLayout B.sites Q C J K) (p : Port J K (.frost box))
    (w : C → ℂ) (hn : ∀ c, w c ≠ 0) (r : X ≃ B.Leg) (A : Q → C → Matrix X B.Leg ℂ)
    (hA : ∀ i c x q, A i c x q = w c * p.evalM (T.block i c) (r x) q) (hf : Surj (B.flat A))
    {t : ℝ} (P : NonarchimedeanPrice ℂ t) :
    T.vol p w P = (⟨B.layout C, B.flat A, hf⟩ : Gen (Q × X)).volₚ ⟨t, P, .east⟩ := by
  rw [T.vol_frost p w P hn]
  exact volₚ_stitch_flat B r _ A (fun i c x q => (hA i c x q).trans rfl) _ hf _

/-- **The frost volume of a test is the hub volume of a scored row** (`Scored.Program.gen`),
when the blocks of the row are the scaled evaluated blocks of the test after a relabelling `r`
of the rows. -/
theorem test_vol_eq_program (T : VolumeComparison.Test B.W.gen.portLayout B.sites Q C J K)
    (p : Port J K (.frost box)) (w : C → ℂ) (hn : ∀ c, w c ≠ 0) (r : X ≃ B.Leg)
    (F : Scored.Program B Q C)
    (hA : ∀ i c x q, F.A i c x q = w c * p.evalM (T.block i c) (r x) q)
    {t : ℝ} (P : NonarchimedeanPrice ℂ t) :
    T.vol p w P = F.gen.volₚ ⟨t, P, .east⟩ :=
  test_vol_eq_flat B T p w hn r F.A hA F.surj P

end

end SectionConjecture.LogBound.ValuedOutput
