import SectionConjecture.LogBound.LeafLinks.Bridge
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.SingularValues

/-!
# The cell system from the archimedean flag laws

Proof-TemplateProducts §4 and Addendum W3. The binary Fourier table
is exactly the Walsh matrix of the bit chart. Thus the signed second
factor in the flag interpolation law gives the required Walsh image
in the cell. The same price samples are used throughout.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit

/-- Enumerate the characters of the binary group by its own elements. -/
def bitTable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (c : GHZ.Config I) :
    FlagTests.Table (TemplateWires.bits c) := by
  refine @FlagTests.Table.of I _ (TemplateWires.bits c) c.phase ?_ c.phase_xor ?_
  · intro k
    change c.phase (c.encode.symm fun _ => false) k = 1
    simp [GHZ.Config.phase]
  · intro k l h
    by_contra hn
    have he := c.autocorrelation k l
    have hw (x : I) : c.phase k x = c.phase l x :=
      (c.phase_comm k x).trans ((h x).trans (c.phase_comm x l))
    simp [hn, hw] at he

/-- The Fourier gate has the same normalization as the Walsh gate. -/
theorem bitTable_wing {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (c : GHZ.Config I) : (bitTable c).wing = c.walsh := rfl

variable {ι : Type} {b : ChargeScale ι} {s : ι → Side}
    {p : ∀ i, ThermalPrice.Thermal (b.t i)} {X : ThermalReg b.climate}

local notation "C" => PriceSystem.arch b s p
local notation "W" => b.env s p

/-- A common scale identifies the rate of a cell register with its
rate in the archimedean price system. -/
theorem rate_safe (hs : b.step = b.eps) (X : ThermalReg b.climate) :
    (X.toReg.safe b.arch).rate = X.rate := by
  change Filter.limUnder b.U (fun i => b.step i ^ 2 * Real.log (X.dim i)) =
    Filter.limUnder b.U (fun i => b.eps i ^ 2 * Real.log (X.dim i))
  rw [hs]

theorem warm_safe (hs : b.step = b.eps) (hx : X.Warm) : (X.toReg.safe b.arch).Warm := by
  refine Safe.HasRate.warm_pow (c := X.rate) ?_ ((ValuationType.allows_arch 2).mpr (by decide))
    hx.dyadic
  change Filter.Tendsto (fun i => b.step i ^ 2 * Real.log (X.dim i)) b.U _
  rw [hs]
  exact hx.hasRate

private theorem unitary_tight (g : X ⇝ X)
    (hu : ∀ i, (g.mat i).conjTranspose * g.mat i = 1) :
    AdmissibleGate.Tight b.arch g.mat ∧ AdmissibleGate.Tight b.arch g.back := by
  refine ⟨AdmissibleGate.tight_arch.mpr (MatrixIso.Tight.unitary X _ fun i =>
    mul_eq_one_comm.mp (hu i)), AdmissibleGate.tight_arch.mpr (MatrixIso.Tight.unitary X _ ?_)⟩
  intro i
  rw [show g.back i = (g.mat i).conjTranspose from left_inv_eq_right_inv (g.backward i)
    (mul_eq_one_comm.mp (hu i)), Matrix.conjTranspose_conjTranspose, hu]

variable [OperatorBounds] (L : FlagTests.FlagTemplateLaws (.arch b s p))

include L in
/-- A reversed binary flag is the Walsh image of the positive
interval with the two endpoints exchanged. -/
theorem flag_walsh {A : Safe b.arch} (hA : A.Warm) (c : ∀ i, GHZ.Config (A i))
    {a t : ℝ} (h : a ≤ t) :
    ((C).flag A (fun i => TemplateWires.bits (c i)) t a).toCell =
    run (GHZ.wing A.post c) ((C).ghz A a t).toCell := by
  rw [← L.wing_ghz hA (fun i => bitTable (c i)) h, Zone.toCell_run]
  congr 1
  exact MatrixIso.ext (funext fun i => bitTable_wing (c i))

include L in
private theorem shear_chord {A : Safe b.arch} (hA : A.Warm) (c : ∀ i, GHZ.Config (A i))
    {a t : ℝ} (h : a ≤ t) (θ : unitInterval) (hθ : (θ : ℝ) ≤ 1 / 2) :
    CAT.chord (((C).ghz A a a).toCell ⊠ ((C).ghz A t t).toCell)
      (run (GHZ.shear A.post c) (((C).ghz A a a).toCell ⊠ ((C).ghz A t t).toCell)) θ =
    ((C).ghz A a (a + θ * (t - a))).toCell ⊠
      run (GHZ.wing A.post c) ((C).ghz A (t - θ * (t - a)) t).toCell := by
  have he : (FlagTests.shear A (fun i => TemplateWires.bits (c i))).toDoor =
      GHZ.shear A.post c := by
    simp only [FlagTests.shear, TemplateWires.agreement]
    rfl
  have hm := congrArg Zone.toCell (L.hail hA (fun i => TemplateWires.bits (c i)) h θ hθ)
  rw [Zone.toCell_chord, Zone.toCell_run, Zone.toCell_pack, Zone.toCell_pack, he,
    flag_walsh L hA c (sub_le_self _ (mul_nonneg θ.2.1 (sub_nonneg.mpr h)))] at hm
  exact hm

/-- Build the GHZ system of the given samples from the flag laws
when a thermal step has the same length in both conventions. -/
def flagSystem (L : FlagTests.FlagTemplateLaws (.arch b s p)) (hs : b.step = b.eps)
    (sampled : ∃ v : Tensor.Flat.Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧
      ∀ i, ∃ sample : Places.Sample v (b.t i), sample.P = p i) :
    GHZ.System (W) where
  ghz X a t := ((C).ghz (X.toReg.safe b.arch) a t).toCell
  ghz_zero X := by
    rw [L.ghz_zero]
    rfl
  val_wire {X} hx a := by
    rw [Zone.val_toCell, L.val_wire (warm_safe hs hx), FlagTests.Track.wireAt,
      FlagTests.Track.lat_wire]
    change (Scroll.arch _ s p).lat = _
    apply congrArg
    apply Rep.ext
    intro i
    change (Gen.wire (a * b.step i) (X i)).pp = (Gen.wire (a * b.eps i) (X i)).pp
    rw [hs]
  balanced_ghz X a t := by
    change Circuit.Balanced (hallO (C) (X.toReg.safe b.arch)).toCell _
    unfold Circuit.Balanced
    rw [← Zone.toCell_pack, ← Zone.toCell_pack, Zone.dist_toCell, Zone.dist_toCell]
    exact L.balanced_ghz _ _ _
  pack_ghz hx hy _ _ _ := by
    rw [← Zone.toCell_pack, L.pack_ghz (warm_safe hs hx) (warm_safe hs hy)]
  dist_ghz_sq hx _ _ _ _ h h' := by
    rw [Zone.dist_toCell, L.dist_ghz_sq (warm_safe hs hx) h h', rate_safe hs]
  run_ghz {X Y} e hx a t _ := by
    have ht := congrArg Zone.toCell
      (L.run_ghz (Y := Y.toReg.safe b.arch) e (warm_safe hs hx) a t)
    rw [Zone.toCell_run] at ht
    exact ht
  ghz_ctrl e he hx hy _ _ _ _ ha hb hc := by
    have ht := congrArg Zone.toCell (L.ghz_ctrl e he (warm_safe hs hx) (warm_safe hs hy) ha hb hc)
    rw [Zone.toCell_run, Zone.toCell_pack] at ht
    exact ht
  ghz_unitary {X} g hu hx a := by
    obtain ⟨hf, hb⟩ := unitary_tight g hu
    have ht := congrArg Zone.toCell (L.run_wire (X := X.toReg.safe b.arch)
      (AdmissibleGate.ofDoor g) hf hb (warm_safe hs hx) a)
    rw [Zone.toCell_run_ofDoor] at ht
    exact ht
  unit_ctrl hx hy _ _ _ ha hb g hu hz := by
    obtain ⟨hf, hk⟩ := unitary_tight g hu
    have ht := congrArg Zone.toCell (L.unit_ctrl (warm_safe hs hx) (warm_safe hs hy) ha hb
      (AdmissibleGate.ofDoor g) hf hk hz)
    rw [Zone.toCell_run_ofDoor, Zone.toCell_pack] at ht
    exact ht
  call_decay hx a t a' t' _ _ _ h := by
    rw [Zone.call_toCell, Zone.dist_toCell]
    exact L.decay_ghz (warm_safe hs hx) a t a' t' h
  shear_chord hx c _ _ h θ hθ := shear_chord L (warm_safe hs hx) c h θ hθ
  sampled := sampled

end
end SectionConjecture.LogBound.LeafLinks
