import SectionConjecture.LogBound.Scored.Program
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.SectorBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeBounds
import OAI.NumberTheory.Transcendence.VolumeComparison.Test
import SectionConjecture.LogBound.ReceiverRows.Actual
import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.ChangeOfSites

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
(`volₚ_stitch_flat`). The rows are relabelled by `Gen.vol_reindexₚ`. The ports differ by
`Equiv.prodComm`, which is local because the relation of a product is the conjunction of the
relations of its factors, and onto; so the bank row registers the stitched matrix
(`Gen.Injection`, `injection`), and `Gen.Injection.volₚ` compares the volumes.

* `injection`: the bank row, with the rows relabelled, registers the stitched matrix on the bands.
* `volₚ_stitch_flat`: the stitched matrix on the bands and the flat matrix on the bank layout.
* `test_vol_eq_flat`: the frost volume of a test with port scalars `w` is the valued volume of
  the bank row whose blocks are the scaled evaluated blocks `w c • p.evalM (T.block i c)`, at the
  east hub.
* `test_vol_eq_program`: the same for a scored row `F : Scored.Program B Q C`
  (`Scored.Program.gen`, the presentation of the hub volume of the readings).
* `program_volₚ_eq_limit`: with `ReceiverRows.vol_actual`, the hub volume of such a scored row
  at the lifted price is the hub limit of the receiver row of the test at the corresponding
  point of the common torus. This is the actual side of a matched row (`Signed.Matched`), whose
  best side is `PriceRows.FrostTest.values_eq`.
* `test_vol_recolor`, `program_volₚ_eq_limit_of_scored`: the scalars of the scored row need not be
  those of the receiver row. Two choices of port scalars that both realize the scores exactly
  give the same volume (`Test.vol_recolor` with tolerances `0`). So the blocks of the scored row
  may carry their own exact scalars, such as `ValuedStack.Window.scoresₚ`.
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

/-- **The bank row registers the stitched matrix.** With the rows relabelled by `r`, the flat
matrix of the bank on its layout is the stitched matrix of the blocks on the bands, through the
local interchange of the flags and the ports. -/
def injection (r : X ≃ B.Leg) (Bl : Q → C → Matrix B.Leg B.Leg ℂ)
    (A : Q → C → Matrix X B.Leg ℂ) (hA : ∀ i c x q, A i c x q = Bl i c (r x) q)
    (hs : Surj (stitch B.W.gen.portLayout B.sites Bl)) (hf : Surj (B.flat A)) :
    Gen.Injection (⟨bands B.W.gen.portLayout B.sites C, stitch _ _ Bl, hs⟩ : Gen (Q × B.Leg))
      ((⟨B.layout C, B.flat A, hf⟩ : Gen (Q × X)).rows (Equiv.prodCongr (Equiv.refl Q) r.symm)
        (Equiv.injective _)) where
  map := Equiv.prodComm (B.sites → C) B.Leg
  loc := local_bands_layout B
  inj := (Equiv.prodComm _ _).injective
  eq x q := flat_stitch B r Bl A hA x q
  zero _ q hq := absurd ⟨(Equiv.prodComm _ _).symm q, Equiv.apply_symm_apply _ q⟩ hq

variable [HasFullValueGroup]

/-- **The stitched matrix on the bands and the flat matrix on the bank have the same valued
volume**, when the blocks agree after a relabelling `r` of the rows. -/
theorem volₚ_stitch_flat (r : X ≃ B.Leg) (Bl : Q → C → Matrix B.Leg B.Leg ℂ)
    (A : Q → C → Matrix X B.Leg ℂ) (hA : ∀ i c x q, A i c x q = Bl i c (r x) q)
    (hs : Surj (stitch B.W.gen.portLayout B.sites Bl)) (hf : Surj (B.flat A))
    (b : ValuedVolumeData) :
    (⟨bands B.W.gen.portLayout B.sites C, stitch _ _ Bl, hs⟩ : Gen (Q × B.Leg)).volₚ b =
      (⟨B.layout C, B.flat A, hf⟩ : Gen (Q × X)).volₚ b :=
  ((injection B r Bl A hA hs hf).volₚ b).symm.trans (Gen.vol_reindexₚ _ b _)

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

variable {p N : ℕ} [Fact p.Prime] [Nonempty Q] {θ : ℝ}

/-- **The actual row of the readings as a hub limit.** A scored row on the bank whose blocks are
the scaled evaluated blocks of a test at the embedded tuple `x j · z_{slot j}^{wind j}` of the
common torus has, at the lifted price and the east hub, the hub volume of the receiver row of
the test at `z` (`ReceiverRows.vol_actual`). -/
theorem program_volₚ_eq_limit (T : VolumeComparison.Test B.W.gen.portLayout B.sites Q C J K)
    (y : B.sites) (σ : K →+* ℂ_[p]) (w : C → ℂ_[p]) (x : J → ℂ_[p]) (wind : J → ℕ)
    (slot : J → Fin N) (hw : ∀ c, w c ≠ 0) (P : NonarchimedeanPrice ℂ_[p] θ)
    (L : LocalPriceExtension p) (z : UnitGrid.Torus p N) (r : X ≃ B.Leg)
    (F : Scored.Program B Q C)
    (hA : ∀ i c x' q, F.A i c x' q = L.ι (w c) *
      (Port.frozen box L σ fun j => glaze L (x j * ReceiverRows.restrict slot z j ^ wind j)).evalM
        (T.block i c) (r x') q) :
    F.gen.volₚ ⟨θ, L.up P, .east⟩ = (ReceiverRows.row T y σ w x wind slot hw P).limit z :=
  (test_vol_eq_program B T _ (L.ι ∘ w) (fun c => (map_ne_zero L.ι).mpr (hw c)) r F hA
    (L.up P)).symm.trans (ReceiverRows.vol_actual T y σ w x wind slot hw P box L z)

omit [HasFullValueGroup] [Nonempty Q] in
/-- **Exact scores fix the volume.** Two choices of port scalars that both realize the scores of
a test exactly give the same volume (`Test.vol_recolor` with tolerances `0`). -/
theorem test_vol_recolor {M : PortLayout} {Y : Finset ℝ} {f : ValuationType}
    (T : VolumeComparison.Test M Y Q C J K) (p' : Port J K f) {t : ℝ} (P : f.Price t)
    {w w' : C → ℂ} (hw : T.Scored f t 0 w) (hw' : T.Scored f t 0 w') :
    T.vol p' w P = T.vol p' w' P := by
  have h := T.vol_recolor p' P hw hw'
  rw [add_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- **The actual row of the readings as a hub limit, with its own exact scalars.** As
`program_volₚ_eq_limit`, for a scored row whose blocks carry port scalars `w'` that realize the
scores of the test exactly, as do the scalars `w` of the receiver row (after the embedding). -/
theorem program_volₚ_eq_limit_of_scored
    (T : VolumeComparison.Test B.W.gen.portLayout B.sites Q C J K)
    (y : B.sites) (σ : K →+* ℂ_[p]) (w : C → ℂ_[p]) (x : J → ℂ_[p]) (wind : J → ℕ)
    (slot : J → Fin N) (hw : ∀ c, w c ≠ 0) (P : NonarchimedeanPrice ℂ_[p] θ)
    (L : LocalPriceExtension p) (z : UnitGrid.Torus p N) (r : X ≃ B.Leg)
    (F : Scored.Program B Q C) (w' : C → ℂ)
    (hsw : T.Scored (.frost box) θ 0 (L.ι ∘ w)) (hsw' : T.Scored (.frost box) θ 0 w')
    (hA : ∀ i c x' q, F.A i c x' q = w' c *
      (Port.frozen box L σ fun j => glaze L (x j * ReceiverRows.restrict slot z j ^ wind j)).evalM
        (T.block i c) (r x') q) :
    F.gen.volₚ ⟨θ, L.up P, .east⟩ = (ReceiverRows.row T y σ w x wind slot hw P).limit z :=
  (test_vol_eq_program B T _ w' hsw'.nonzero r F hA (L.up P)).symm.trans
    ((test_vol_recolor T _ (f := .frost box) (L.up P) hsw' hsw).trans
      (ReceiverRows.vol_actual T y σ w x wind slot hw P box L z))

end

end SectionConjecture.LogBound.ValuedOutput
