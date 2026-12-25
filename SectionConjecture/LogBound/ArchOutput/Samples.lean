import SectionConjecture.LogBound.ArchOutput.Picture
import SectionConjecture.LogBound.PassiveWindows.Batch
import SectionConjecture.LogBound.ValuedWindow.Limits

/-!
# The source programs of the windows read the complex test values (S3d of #2078)

Scratch statement, not a proof. The per-window hypotheses of `ArchOutput.Picture` are bundled
in `MinusWindow` and `PlusWindow`: the price `x` is the picture of a full row at a sampled
embedding, the window is read at the thermal price of the sample on the east side
(`hbell`, which also fixes the temperature `W.t k = t`), and the gates of the window are the
evaluations of the gates of the row at the tinted port of the sample. With an index map `g` of
the cloud into the windows of each chart (`g := id` when `ι := ℕ` and `W.U = r.cloud`), they give
the field `source` of `ValuedWindow.Rows` for `PassiveWindows.programs a e`, in both orders, and
the field `infinite` from the convergence of the internal prices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ArchOutput

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice Schanuel.Window Schanuel.Pairing
open Schanuel.Circuit
open Pivot Matrix Filter Topology
open FullRows (Block Rows Cols Fills row canonicalScore proj futureSet presentSet)
open scoped Classical Kronecker

variable {α : Type} {u v : Term α}

section Window

variable {ι : Type} {W : Env ι} {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
  {X : ThermalReg W.thermalScale} [Presentation.Sound]

/-- **The negative price of the window `k` is a picture.** The data of
`compiled_minus_eq_picture`, with the clipping floors of `A`: the window is read at the thermal
price `zp.1.2` of the sample `zp`, at its temperature `t`, on the east side, and its leaf gates are
the evaluations at the tinted port of `zp` of the gates `G` of a negative full row, relabelled
along a plain wire; `x` is the picture of that row at `zp`. -/
structure MinusWindow (A : ScanReading.Compiled W (beltP P m ◇ X) u v) (pp : Fin P) (q : ℝ)
    (k : ι) (x : ℝ) where
  J : Type
  K : Type
  F : Type
  [finJ : Fintype J]
  [fieldK : Field K]
  [charK : CharZero K]
  [fieldF : Field F]
  hY : (A.bank k).sites.Nonempty
  i : K →+* F
  e : J → ℕ+
  S : J → ℝ
  t : ℝ
  zp : Palette F t J
  hbell : W.bell k = ⟨t, zp.1.2, .east⟩
  G : α → (Block (A.bank k).W.gen.portLayout J K)ˣ
  hG : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).val
  hG' : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).inv
  r : (belt P m) k × X.toReg k ≃ (A.bank k).Leg
  hW : (A.bank k).W.Plain r
  hV : ∀ b, (A.V b).mat k =
    ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM (G b).val).submatrix r r
  L₁ : (Block (A.bank k).W.gen.portLayout J K)ˣ
  L₂ : (Block (A.bank k).W.gen.portLayout J K)ˣ
  qProj : Block (A.bank k).W.gen.portLayout J K
  w : Cols u v ⊕ Fills → ℂ
  hsw : (row u v G L₁ L₂ qProj (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X.toReg k))
    (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k ∪
      r.symm ⁻¹' futureSet pp m X.toReg k))
    false hY (canonicalScore u v q (A.r false) (A.r true))).Scored .arch t 0 w
  eq : x = (row u v G L₁ L₂ qProj (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X.toReg k))
    (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k ∪
      r.symm ⁻¹' futureSet pp m X.toReg k))
    false hY (canonicalScore u v q (A.r false) (A.r true))).picture i e S w zp

/-- **The positive price of the window `k` is a picture.** As `MinusWindow`, for the positive
full row; moreover the last gates `1 ⊗ T_b` of the window are the evaluations at the tinted port
of `zp` of the last gates `L₁`, `L₂` of the row, which converge absolutely there. -/
structure PlusWindow (A : ScanReading.Compiled W (beltP P m ◇ X) u v) (pp : Fin P)
    (T : Bool → X ⇝ X) (q : ℝ) (k : ι) (x : ℝ) where
  J : Type
  K : Type
  F : Type
  [finJ : Fintype J]
  [fieldK : Field K]
  [charK : CharZero K]
  [fieldF : Field F]
  hY : (A.bank k).sites.Nonempty
  i : K →+* F
  e : J → ℕ+
  S : J → ℝ
  t : ℝ
  zp : Palette F t J
  hbell : W.bell k = ⟨t, zp.1.2, .east⟩
  G : α → (Block (A.bank k).W.gen.portLayout J K)ˣ
  L₁ : (Block (A.bank k).W.gen.portLayout J K)ˣ
  L₂ : (Block (A.bank k).W.gen.portLayout J K)ˣ
  hG : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).val
  hG' : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).inv
  hL₁ : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₁.val
  hL₁' : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₁.inv
  hL₂ : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₂.val
  hL₂' : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₂.inv
  r : (belt P m) k × X.toReg k ≃ (A.bank k).Leg
  hW : (A.bank k).W.Plain r
  hV : ∀ b, (A.V b).mat k =
    ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM (G b).val).submatrix r r
  hT₁ : (ScanReading.replicate (P * m k) (ScanReading.unit (T false) k)).val =
    ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM L₁.val).submatrix r r
  hT₂ : (ScanReading.replicate (P * m k) (ScanReading.unit (T true) k)).val =
    ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM L₂.val).submatrix r r
  w : Cols u v ⊕ Fills → ℂ
  hsw : (row u v G L₁ L₂ (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k))
    (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X.toReg k))
    (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k ∪
      r.symm ⁻¹' futureSet pp m X.toReg k))
    true hY (canonicalScore u v q (A.r false) (A.r true))).Scored .arch t 0 w
  eq : x = (row u v G L₁ L₂ (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k))
    (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X.toReg k))
    (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k ∪
      r.symm ⁻¹' futureSet pp m X.toReg k))
    true hY (canonicalScore u v q (A.r false) (A.r true))).picture i e S w zp

attribute [instance] MinusWindow.finJ MinusWindow.fieldK MinusWindow.charK MinusWindow.fieldF
  PlusWindow.finJ PlusWindow.fieldK PlusWindow.charK PlusWindow.fieldF

/-- The negative price of a window with a `MinusWindow` is its picture. -/
theorem MinusWindow.minus_eq {A : ScanReading.Compiled W (beltP P m ◇ X) u v} {pp : Fin P}
    {q : ℝ} {k : ι} {x : ℝ} (h : MinusWindow A pp q k x) (T : Bool → X ⇝ X)
    (Q : (rackP m ◇ X) ⇝ (rackP m ◇ X)) : (A.reading pp T Q).minus q k = x := by
  obtain ⟨J, K, F, hY, i, e, S, t, zp, hbell, G, hG, hG', r, hW, hV, L₁, L₂, qProj, w,
    hsw, rfl⟩ := h
  have ht : W.t k = t := congrArg VolumeData.t hbell
  subst ht
  exact compiled_minus_eq_picture A pp T Q q _ _ k (W.t_pos k).ne' rfl rfl hY i e S zp G hG hG' r
    hW hV L₁ L₂ qProj w hbell hsw

/-- The positive price of a window with a `PlusWindow` and the identity transfer is its
picture. -/
theorem PlusWindow.plus_eq {A : ScanReading.Compiled W (beltP P m ◇ X) u v} {pp : Fin P}
    {T : Bool → X ⇝ X} {q : ℝ} {k : ι} {x : ℝ} (h : PlusWindow A pp T q k x)
    (Q : (rackP m ◇ X) ⇝ (rackP m ◇ X)) (hQ : Q.mat k = 1) :
    (A.reading pp T Q).plus q k = x := by
  obtain ⟨J, K, F, hY, i, e, S, t, zp, hbell, G, L₁, L₂, hG, hG', hL₁, hL₁', hL₂, hL₂',
    r, hW, hV, hT₁, hT₂, w, hsw, rfl⟩ := h
  have ht : W.t k = t := congrArg VolumeData.t hbell
  subst ht
  exact compiled_plus_eq_picture A pp T Q q _ _ k (W.t_pos k).ne' rfl rfl hY hQ i e S zp G L₁ L₂
    hG hG' hL₁ hL₁' hL₂ hL₂' r hW hV hT₁ hT₂ w hbell hsw

end Window

namespace Samples

open PassiveWindows ValuedWindow WindowErrors
local instance : InterpolationSystem := Construction.recovery.sky
attribute [local instance] WindowErrors.Arch.nonzero Reverse.Arch.nonzero

variable [Presentation.Sound] {rg : Construction.Regime} {κ : ℝ} {d n : ℕ}
  {q : ProductDisks.Grouped rg κ d} [NeZero q.P] {p : ∀ j, FinitePanels.Factors (q.v j)}

/-- **S3d, forward order.** If, at every window `f` and eventually along the cloud, the two
source entries of the block are the pictures of the full rows of the window `g l` of its chart
(`MinusWindow`, `PlusWindow`), and the transfer of the terms is the identity (`Terms.fold`), then
the source programs `PassiveWindows.programs a e` read the source entries of the blocks. -/
theorem forward (a : ∀ j, Terms u v (p j)) (e : Fin n ≃ Fin q.n) {U : Ultrafilter ℕ} {t : ℝ}
    {b : ℕ → Signed.Block n} (g : ∀ j, ℕ → (q.v j).ι) (hg : ∀ j, Tendsto (g j) U (q.v j).F.W.U)
    (hQ : ∀ j l, (a j).Q.mat l = 1)
    (hm : ∀ f, ∀ᶠ l in U, Nonempty (MinusWindow (a (labels q e f).1).A (labels q e f).2 t
      (g (labels q e f).1 l) ((b l).source.minus f)))
    (hp : ∀ f, ∀ᶠ l in U, Nonempty (PlusWindow (a (labels q e f).1).A (labels q e f).2
      (a (labels q e f).1).T t (g (labels q e f).1 l) ((b l).source.plus f))) :
    WindowPrice.Samples U (fun f => (programs a e f).forward) t (fun l => (b l).source) := by
  intro f
  refine ⟨g (labels q e f).1, hg _, ?_⟩
  filter_upwards [hm f, hp f] with l ⟨hml⟩ ⟨hpl⟩
  have hQ' : ((a (labels q e f).1).program.Q (labels q e f).2).mat (g (labels q e f).1 l) = 1 := by
    change (1 : Matrix _ _ ℂ) ⊗ₖ (a (labels q e f).1).Q.mat (g (labels q e f).1 l) = 1
    rw [hQ, Matrix.one_kronecker_one]
  exact ⟨(hpl.plus_eq _ hQ').symm, (hml.minus_eq _ _).symm⟩

/-- **S3d, backward order.** The same for the reversed pair `v, u`: the windows of the flipped
reading (`Reverse.flipComplex`, clipping floors and last gates interchanged). -/
theorem backward (a : ∀ j, Terms u v (p j)) (e : Fin n ≃ Fin q.n) {U : Ultrafilter ℕ} {t : ℝ}
    {b : ℕ → Signed.Block n} (g : ∀ j, ℕ → (q.v j).ι) (hg : ∀ j, Tendsto (g j) U (q.v j).F.W.U)
    (hQ : ∀ j l, (a j).Q.mat l = 1)
    (hm : ∀ f, ∀ᶠ l in U, Nonempty (MinusWindow (Reverse.flipComplex (a (labels q e f).1).A)
      (labels q e f).2 t (g (labels q e f).1 l) ((b l).source.minus f)))
    (hp : ∀ f, ∀ᶠ l in U, Nonempty (PlusWindow (Reverse.flipComplex (a (labels q e f).1).A)
      (labels q e f).2 (fun c => (a (labels q e f).1).T (!c)) t (g (labels q e f).1 l)
      ((b l).source.plus f))) :
    WindowPrice.Samples U (fun f => (programs a e f).backward) t (fun l => (b l).source) := by
  intro f
  refine ⟨g (labels q e f).1, hg _, ?_⟩
  filter_upwards [hm f, hp f] with l ⟨hml⟩ ⟨hpl⟩
  have hQ' : ((a (labels q e f).1).program.Q (labels q e f).2).mat (g (labels q e f).1 l) = 1 := by
    change (1 : Matrix _ _ ℂ) ⊗ₖ (a (labels q e f).1).Q.mat (g (labels q e f).1 l) = 1
    rw [hQ, Matrix.one_kronecker_one]
  exact ⟨(hpl.plus_eq _ (invG_mat_eq_one _ _ hQ')).symm,
    (hml.minus_eq (fun c => (a (labels q e f).1).T (!c))
      (invG ((a (labels q e f).1).program.Q (labels q e f).2))).symm⟩

/-- **The field `infinite`.** Once the source programs read the source entries, a real limit of
every internal price (`WindowPrice.Reading.converges_of_control`, from `InternalSheets.control`)
bounds the negative source entries along the cloud. -/
theorem infinite {n : ℕ} {p : ℝ} {c : Fin n → WindowPrice.Reading u v p} {U : Ultrafilter ℕ}
    {t : ℝ} {b : ℕ → Signed.Block n} (hs : WindowPrice.Samples U c t (fun l => (b l).source))
    (hc : ∀ f, (c f).Converges t) : ∀ f, Limited U (fun l => (b l).source.minus f) := by
  intro f
  obtain ⟨g, hg, he⟩ := hs f
  have h₁ : Tendsto (fun l => (c f).minus t (g l)) U (𝓝 ((c f).negative t)) := (hc f).comp hg
  refine ⟨|(c f).negative t| + 1, ?_⟩
  filter_upwards [he, h₁.eventually (Metric.ball_mem_nhds _ one_pos)] with l hl hb
  rw [hl.2]
  have := abs_sub_abs_le_abs_sub ((c f).minus t (g l)) ((c f).negative t)
  rw [Real.dist_eq] at hb
  linarith

end Samples

end

end SectionConjecture.LogBound.ArchOutput
