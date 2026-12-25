import SectionConjecture.LogBound.ArchOutput.TestBank
import SectionConjecture.LogBound.ArchOutput.Evaluate
import SectionConjecture.LogBound.FullRows.WindowFills
import SectionConjecture.LogBound.ScanReading.Compiled

/-!
# The negative full row of a compiled complex reading

Lemma 22.1 (`lem:compile5`), equations (22.1)–(22.3) and trchoice.tex 413–421, at the infinite
place. This is the complex analogue of `FullRows.minus_eq_limit_of_absolute` and
`FullRows.compiled_minus_eq_limit`. A complex reading (`WindowPrice.Reading`) prices its
windows by the internal programs of the struck windows (`WindowPrice.strike`). If at the window
`k` the leaf gates and the fills are the evaluations, at an archimedean port `⟨σ, z⟩` and
relabelled along a plain wire `r`, of gates and fills of a full row that converge absolutely at
`z`, then the negative price `minus q k` is the volume of the negative full row at that port,
with the canonical column scores `FullRows.canonicalScore u v q C₁ C₂` (S3a:
`ArchOutput.test_vol_eq_program_of_scored`; S3b: `ArchOutput.struck_A_apply_of_absolute`). As at
the receiver, the window must be read on the east side (`hbell`), where the archimedean test
volume is taken (`VolumeComparison.Test.vol_arch`).

* `struck_vol_eq_test`: the internal volume of a struck window of evaluated gates.
* `minus_eq_test`: the negative price of a complex reading at one window.
* `arch_proj`, `arch_fills_false`, `arch_fills_true`: the fills of a window
  (`ScanReading.fills`) are the relabelled evaluations, at an archimedean port, of the projections
  of a full row onto the future ports and onto the present and future ports.
* `compiled_minus_eq_test`: the negative price of a compiled complex reading
  (`ScanReading.Compiled.reading`), whose fills are the window fills and whose floors are the
  clipping bounds `A.r`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ArchOutput

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice Schanuel.Window Schanuel.Pairing
open Schanuel.Circuit
open Pivot Matrix
open FullRows (Block Rows Cols Fills row canonicalScore proj futureSet presentSet)
open scoped Classical

variable {α : Type} {u v : Term α} {J K : Type} [Field K] [CharZero K] [Fintype J]

section Struck

variable {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X} {θ : ℝ}

/-- **The internal volume of a struck window of evaluated gates.** A window over the struck
second operand (`D` is `compile v` with the scores shifted by `-q`), with floors `C₁` and
`C₂ - q`, whose gates and projections are the evaluations at the archimedean port `⟨σ, z⟩`,
relabelled along a plain wire, of gates and fills converging absolutely at `z`, has at the east
hub the volume of the negative full row at that port with the canonical scores. -/
theorem struck_vol_eq_test (q C₁ C₂ : ℝ) {D : Branch α}
    (hD : D = SignalTerms.scores 1 (-q) (Branch.compile v))
    (T : Stack.Window B θ (Branch.compile u) D) (hθ : θ ≠ 0) (hC₁ : T.floor false = C₁)
    (hC₂ : T.floor true = C₂ - q) (hY : B.sites.Nonempty) (σ : K →+* ℂ) (z : J → ℂ)
    (G : α → (Block B.W.gen.portLayout J K)ˣ) (F₁ F₂ : Block B.W.gen.portLayout J K)
    (hG : ∀ a, AbsoluteM σ z (G a).val) (hG' : ∀ a, AbsoluteM σ z (G a).inv)
    (hF₁ : AbsoluteM σ z F₁) (hF₂ : AbsoluteM σ z F₂) (r : X ≃ B.Leg) (hW : B.W.Plain r)
    (hV : ∀ a, (T.V a).val = ((⟨σ, z⟩ : Port J K .arch).evalM (G a).val).submatrix r r)
    (hP₁ : T.P false = ((⟨σ, z⟩ : Port J K .arch).evalM F₁).submatrix r r)
    (hP₂ : T.P true = ((⟨σ, z⟩ : Port J K .arch).evalM F₂).submatrix r r)
    (L₁ L₂ : (Block B.W.gen.portLayout J K)ˣ) (qProj : Block B.W.gen.portLayout J K)
    (w : Cols u v ⊕ Fills → ℂ) (P : Thermal θ)
    (hsw : (row u v G L₁ L₂ qProj F₁ F₂ false hY (canonicalScore u v q C₁ C₂)).Scored .arch θ 0
      w) :
    T.internal.gen.vol ⟨θ, P, .east⟩ =
      (row u v G L₁ L₂ qProj F₁ F₂ false hY (canonicalScore u v q C₁ C₂)).vol
        (⟨σ, z⟩ : Port J K .arch) w P := by
  subst hD
  exact (test_vol_eq_program_of_scored B _ ⟨σ, z⟩ w T.scores r T.internal P hsw
    (struck_scored q C₁ C₂ T hθ hC₁ hC₂ hY G L₁ L₂ qProj F₁ F₂)
    (struck_A_apply_of_absolute 1 (-q) T hY σ z G F₁ F₂ hG hG' hF₁ hF₂ r hW hV hP₁ hP₂ L₁ L₂
      qProj _)).symm

end Struck

/-- **The negative price of a complex reading at one window is the volume of the negative full
row.** If at the window `k` the leaf gates and the projections of the reading are the
evaluations at the archimedean port `⟨σ, z⟩`, relabelled along a plain wire `r`, of gates (with
their inverses) and fills of a full row converging absolutely at `z`, its floors are `C₁` and
`C₂`, and the window is read on the east side, then `minus q k` is the volume at that port of the
negative full row with the canonical scores `canonicalScore u v q C₁ C₂`. -/
theorem minus_eq_test [Presentation.Sound] {pr : ℝ} (a : WindowPrice.Reading u v pr)
    (q C₁ C₂ : ℝ) (k : a.ι) (hθ : a.W.t k ≠ 0) (hC₁ : (a.S.T k).floor false = C₁)
    (hC₂ : (a.S.T k).floor true = C₂)
    (hY : (a.S.bank k).sites.Nonempty) (σ : K →+* ℂ) (z : J → ℂ)
    (G : α → (Block (a.S.bank k).W.gen.portLayout J K)ˣ)
    (F₁ F₂ : Block (a.S.bank k).W.gen.portLayout J K)
    (hG : ∀ b, AbsoluteM σ z (G b).val) (hG' : ∀ b, AbsoluteM σ z (G b).inv)
    (hF₁ : AbsoluteM σ z F₁) (hF₂ : AbsoluteM σ z F₂)
    (r : a.R k ≃ (a.S.bank k).Leg) (hW : (a.S.bank k).W.Plain r)
    (hV : ∀ b, ((a.S.T k).V b).val =
      ((⟨σ, z⟩ : Port J K .arch).evalM (G b).val).submatrix r r)
    (hP₁ : (a.S.T k).P false = ((⟨σ, z⟩ : Port J K .arch).evalM F₁).submatrix r r)
    (hP₂ : (a.S.T k).P true = ((⟨σ, z⟩ : Port J K .arch).evalM F₂).submatrix r r)
    (L₁ L₂ : (Block (a.S.bank k).W.gen.portLayout J K)ˣ)
    (qProj : Block (a.S.bank k).W.gen.portLayout J K) (w : Cols u v ⊕ Fills → ℂ)
    (P : Thermal (a.W.t k)) (hbell : a.W.bell k = ⟨a.W.t k, P, .east⟩)
    (hsw : (row u v G L₁ L₂ qProj F₁ F₂ false hY (canonicalScore u v q C₁ C₂)).Scored .arch
      (a.W.t k) 0 w) :
    a.minus q k =
      (row u v G L₁ L₂ qProj F₁ F₂ false hY (canonicalScore u v q C₁ C₂)).vol
        (⟨σ, z⟩ : Port J K .arch) w P := by
  change ((WindowPrice.strike a.S q).T k).internal.gen.vol (a.W.bell k) = _
  rw [hbell]
  refine struck_vol_eq_test q C₁ C₂ (FullRows.compile_bump v (-q))
    ((WindowPrice.strike a.S q).T k) hθ hC₁ ?_ hY σ z G F₁ F₂ hG hG' hF₁ hF₂ r hW hV hP₁ hP₂
    L₁ L₂ qProj w P hsw
  change (a.S.T k).floor true + -q = C₂ - q
  rw [hC₂, sub_eq_add_neg]

section Fills

variable {X' P' : Type} [DecidableEq X'] [DecidableEq P']

omit [CharZero K] in
/-- **The archimedean evaluation of a projection.** A `0/1` projection of series evaluates to
the same projection at an archimedean port, and relabelling along `r` pulls its set back along
`r`. -/
theorem arch_proj (σ : K →+* ℂ) (z : J → ℂ) (r : X' ≃ P') (S : Set P') [DecidablePred (· ∈ S)] :
    ((⟨σ, z⟩ : Port J K .arch).evalM (proj (Puiseux J K) S)).submatrix r r =
      proj ℂ (r ⁻¹' S) := by
  rw [← FullRows.proj_map (absoluteRing σ z).subtype S, arch_evalM, FullRows.proj_map]
  ext x x'
  simp only [submatrix_apply, proj, diagonal_apply, r.apply_eq_iff_eq, Set.mem_preimage]

variable {ι : Type} {P : ℕ} [NeZero P] (pp : Fin P) (m : ι → ℕ) [∀ i, NeZero (m i)]
  (X : Reg ι)

omit [CharZero K] in
/-- **The first fill of a window is the first fill of the full row**: the relabelled
archimedean evaluation of the projection onto the future ports, pushed forward along `r`. -/
theorem arch_fills_false (σ : K →+* ℂ) (z : J → ℂ) (i : ι) (r : (belt P m) i × X i ≃ P') :
    ScanReading.fills pp m X i false =
      ((⟨σ, z⟩ : Port J K .arch).evalM
        (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X i))).submatrix r r := by
  rw [arch_proj, ← Set.preimage_comp, r.symm_comp_self, Set.preimage_id]
  convert Frequency.future_eq_proj pp m X.toFrame i using 1
  · rfl
  · unfold futureSet
    congr

omit [CharZero K] in
/-- **The second fill of a window is the second fill of the full row**: the relabelled
archimedean evaluation of the projection onto the present and future ports, pushed forward
along `r`. -/
theorem arch_fills_true (σ : K →+* ℂ) (z : J → ℂ) (i : ι) (r : (belt P m) i × X i ≃ P') :
    ScanReading.fills pp m X i true =
      ((⟨σ, z⟩ : Port J K .arch).evalM
        (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X i ∪
          r.symm ⁻¹' futureSet pp m X i))).submatrix r r := by
  rw [arch_proj, ← Set.preimage_union, ← Set.preimage_comp, r.symm_comp_self, Set.preimage_id]
  convert Frequency.nonpast_eq_proj pp m X.toFrame i using 2
  · rfl
  ext x
  simp only [presentSet, futureSet, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · exact Frequency.range_port_subset pp m i h
    · exact h.1
  · intro h
    by_cases hp : x.1 ∈ Set.range (port pp (m i))
    · exact Or.inl hp
    · exact Or.inr ⟨h, hp⟩

end Fills

omit [CharZero K] in
/-- A projection of series converges absolutely everywhere. -/
theorem absoluteM_proj (σ : K →+* ℂ) (z : J → ℂ) {Z : Type} (S : Set Z) [DecidableEq Z]
    {_ : DecidablePred (· ∈ S)} : AbsoluteM σ z (proj (Puiseux J K) S) := by
  intro i j
  rw [← FullRows.proj_map (absoluteRing σ z).subtype S]
  exact ((proj (absoluteRing σ z) S) i j).2

variable {ι : Type} {W : Env ι} {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
  {X : ThermalReg W.thermalScale} [Presentation.Sound]

/-- **The negative full row of a compiled complex reading.** At the window `k`, let the leaf
gates of the compiled program `A` be the evaluations, at the archimedean port `⟨σ, z⟩` and
relabelled along a plain wire `r`, of the gates `G` of a full row converging absolutely at `z`
(with their inverses), and let the clipping bounds be `C₁` and `C₂`. If the window is read on the
east side, the negative price `minus q k` of the reading is the volume at that port of the
negative full row with the gates `G`, the fills of the window pulled back along `r` and the
column scores `canonicalScore u v q C₁ C₂`. -/
theorem compiled_minus_eq_test (A : ScanReading.Compiled W (beltP P m ◇ X) u v) (pp : Fin P)
    (T : Bool → X ⇝ X) (Q : (rackP m ◇ X) ⇝ (rackP m ◇ X)) (q C₁ C₂ : ℝ) (k : ι)
    (hθ : W.t k ≠ 0) (hC₁ : A.r false = C₁) (hC₂ : A.r true = C₂)
    (hY : (A.bank k).sites.Nonempty) (σ : K →+* ℂ) (z : J → ℂ)
    (G : α → (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM σ z (G b).val) (hG' : ∀ b, AbsoluteM σ z (G b).inv)
    (r : (belt P m) k × X.toReg k ≃ (A.bank k).Leg) (hW : (A.bank k).W.Plain r)
    (hV : ∀ b, (A.V b).mat k = ((⟨σ, z⟩ : Port J K .arch).evalM (G b).val).submatrix r r)
    (L₁ L₂ : (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (qProj : Block (A.bank k).W.gen.portLayout J K) (w : Cols u v ⊕ Fills → ℂ)
    (Pr : Thermal (W.t k)) (hbell : W.bell k = ⟨W.t k, Pr, .east⟩)
    (hsw : (row u v G L₁ L₂ qProj (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X.toReg k))
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k ∪
        r.symm ⁻¹' futureSet pp m X.toReg k))
      false hY (canonicalScore u v q C₁ C₂)).Scored .arch (W.t k) 0 w) :
    (A.reading pp T Q).minus q k =
      (row u v G L₁ L₂ qProj (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X.toReg k))
        (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k ∪
          r.symm ⁻¹' futureSet pp m X.toReg k))
        false hY (canonicalScore u v q C₁ C₂)).vol (⟨σ, z⟩ : Port J K .arch) w Pr :=
  minus_eq_test (A.reading pp T Q) q C₁ C₂ k hθ hC₁ hC₂ hY σ z G _ _ hG hG'
    (absoluteM_proj σ z _) (absoluteM_proj σ z _) r hW hV
    (arch_fills_false pp m X.toReg σ z k r) (arch_fills_true pp m X.toReg σ z k r)
    L₁ L₂ qProj w Pr hbell hsw

end

end SectionConjecture.LogBound.ArchOutput
