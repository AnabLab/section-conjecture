import SectionConjecture.LogBound.ValuedOutput.TestBank

/-!
# A test on the bank ports and the row of the bank, at the complex place

Lemma 22.2 (`lem:pivot`) and trchoice.tex 413–421, at the infinite place. This is the complex
analogue of `ValuedOutput.TestBank`. A test of `VolumeComparison` at an archimedean port and a
scored row on a bank (`Scored.Program`) present the same blocks with differently ordered ports.
Over the bank ports the two generators have the same hub volume when their blocks agree after a
relabelling of the rows. The bank row registers the stitched matrix of the test
(`ValuedOutput.injection`, which does not depend on the place); `Gen.Injection.vol` and
`Gen.vol_reindex` compare the volumes.

* `vol_stitch_flat`: the stitched matrix on the bands and the flat matrix on the bank layout.
* `test_vol_eq_flat`: the volume of a test at an archimedean port with port scalars `w` is the hub
  volume of the bank row whose blocks are the scaled evaluated blocks `w c • p.evalM (T.block i c)`,
  at the east hub.
* `test_vol_eq_program`: the same for a scored row `F : Scored.Program B Q C`.
* `test_vol_eq_program_of_scored`: the scalars of the scored row need not be those of the test,
  if both realize the scores exactly (`ValuedOutput.test_vol_recolor`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ArchOutput

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Presentation Schanuel.ThermalPrice Tensor PeriodBounds VolumeComparison

variable {X : Type} [Fintype X] (B : Scored.Bank X) {Q C : Type} [Fintype Q] [Fintype C]
  [Nonempty C]

/-- **The stitched matrix on the bands and the flat matrix on the bank have the same hub
volume**, when the blocks agree after a relabelling `r` of the rows. -/
theorem vol_stitch_flat (r : X ≃ B.Leg) (Bl : Q → C → Matrix B.Leg B.Leg ℂ)
    (A : Q → C → Matrix X B.Leg ℂ) (hA : ∀ i c x q, A i c x q = Bl i c (r x) q)
    (hs : Surj (stitch B.W.gen.portLayout B.sites Bl)) (hf : Surj (B.flat A))
    (b : VolumeData) :
    (⟨bands B.W.gen.portLayout B.sites C, stitch _ _ Bl, hs⟩ : Gen (Q × B.Leg)).vol b =
      (⟨B.layout C, B.flat A, hf⟩ : Gen (Q × X)).vol b :=
  ((ValuedOutput.injection B r Bl A hA hs hf).vol b).symm.trans (Gen.vol_reindex _ b _)

variable {J K : Type} [Field K] [Fintype J]

/-- **The volume of a test at an archimedean port is the hub volume of the bank row.** A test on
the bank ports with port scalars `w` has the volume, at the east hub, of the bank row whose
blocks are its scaled evaluated blocks, after a relabelling `r` of the rows. -/
theorem test_vol_eq_flat (T : VolumeComparison.Test B.W.gen.portLayout B.sites Q C J K)
    (p : Port J K .arch) (w : C → ℂ) (hn : ∀ c, w c ≠ 0) (r : X ≃ B.Leg)
    (A : Q → C → Matrix X B.Leg ℂ)
    (hA : ∀ i c x q, A i c x q = w c * p.evalM (T.block i c) (r x) q) (hf : Surj (B.flat A))
    {t : ℝ} (P : Thermal t) :
    T.vol p w P = (⟨B.layout C, B.flat A, hf⟩ : Gen (Q × X)).vol ⟨t, P, .east⟩ := by
  rw [T.vol_arch p w P hn]
  exact vol_stitch_flat B r _ A (fun i c x q => (hA i c x q).trans rfl) _ hf _

/-- **The volume of a test at an archimedean port is the hub volume of a scored row**
(`Scored.Program.gen`), when the blocks of the row are the scaled evaluated blocks of the test
after a relabelling `r` of the rows. -/
theorem test_vol_eq_program (T : VolumeComparison.Test B.W.gen.portLayout B.sites Q C J K)
    (p : Port J K .arch) (w : C → ℂ) (hn : ∀ c, w c ≠ 0) (r : X ≃ B.Leg)
    (F : Scored.Program B Q C)
    (hA : ∀ i c x q, F.A i c x q = w c * p.evalM (T.block i c) (r x) q)
    {t : ℝ} (P : Thermal t) :
    T.vol p w P = F.gen.vol ⟨t, P, .east⟩ :=
  test_vol_eq_flat B T p w hn r F.A hA F.surj P

/-- **The scored row with its own exact scalars.** As `test_vol_eq_program`, for a scored row
whose blocks carry port scalars `w'` that realize the scores of the test exactly, as do the
scalars `w` of the test (`ValuedOutput.test_vol_recolor` with tolerances `0`). -/
theorem test_vol_eq_program_of_scored
    (T : VolumeComparison.Test B.W.gen.portLayout B.sites Q C J K)
    (p : Port J K .arch) (w w' : C → ℂ) (r : X ≃ B.Leg) (F : Scored.Program B Q C) {t : ℝ}
    (P : Thermal t) (hsw : T.Scored .arch t 0 w) (hsw' : T.Scored .arch t 0 w')
    (hA : ∀ i c x q, F.A i c x q = w' c * p.evalM (T.block i c) (r x) q) :
    T.vol p w P = F.gen.vol ⟨t, P, .east⟩ :=
  (ValuedOutput.test_vol_recolor T p (f := .arch) P hsw hsw').trans
    (test_vol_eq_program B T p w' hsw'.nonzero r F hA P)

end

end SectionConjecture.LogBound.ArchOutput
