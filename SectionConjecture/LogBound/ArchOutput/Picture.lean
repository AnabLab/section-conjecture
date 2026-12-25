import SectionConjecture.LogBound.ArchOutput.Orders

/-!
# Complex readings at a sampled embedding

trchoice.tex 413–421 and §23.8, at the infinite place. The complex tests of the catalogue
(`PriceRows.ArchTest.values`) observe a test at a sampled embedding through
`VolumeComparison.Test.picture`: the volume at the tinted archimedean port
`Port.tinted (σ.comp ι) e S θ` (radii `rad e S`, angles `θ`), at the thermal price of the sample.
So if the window `k` of a compiled complex reading is read at the temperature and on the east side
of the thermal price of a sample `zp`, and its leaf gates (and last gates) are the evaluations at
the tinted port of that sample of the gates of a full row, then its two prices are the pictures
of the full rows at `zp` (`ArchOutput.compiled_minus_eq_test`, `ArchOutput.compiled_plus_eq_test`).
This is the per-window identity of S3d in #2078; it is stated for both orders of a complex program
(`Reverse.Arch.forward`, `Reverse.Arch.backward`).

* `compiled_minus_eq_picture`, `compiled_plus_eq_picture`;
* `Arch.forward_minus_eq_picture`, `Arch.forward_plus_eq_picture`,
  `Arch.backward_minus_eq_picture`, `Arch.backward_plus_eq_picture`.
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
  {F : Type} [Field F]

section Compiled

variable {ι : Type} {W : Env ι} {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
  {X : ThermalReg W.thermalScale} [Presentation.Sound]

/-- **The negative price of a compiled complex reading at a sampled embedding.** If the window `k`
is read at the thermal price of the sample `zp` on the east side, and its leaf gates are the
evaluations, at the tinted port of `zp` and relabelled along a plain wire, of the gates `G` of a
full row converging absolutely there, then `minus q k` is the picture at `zp` of the negative full
row with the canonical scores. -/
theorem compiled_minus_eq_picture (A : ScanReading.Compiled W (beltP P m ◇ X) u v) (pp : Fin P)
    (T : Bool → X ⇝ X) (Q : (rackP m ◇ X) ⇝ (rackP m ◇ X)) (q C₁ C₂ : ℝ) (k : ι)
    (hθ : W.t k ≠ 0) (hC₁ : A.r false = C₁) (hC₂ : A.r true = C₂)
    (hY : (A.bank k).sites.Nonempty) (i : K →+* F) (e : J → ℕ+) (S : J → ℝ)
    (zp : Palette F (W.t k) J) (G : α → (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).val)
    (hG' : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).inv)
    (r : (belt P m) k × X.toReg k ≃ (A.bank k).Leg) (hW : (A.bank k).W.Plain r)
    (hV : ∀ b, (A.V b).mat k =
      ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM (G b).val).submatrix r r)
    (L₁ L₂ : (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (qProj : Block (A.bank k).W.gen.portLayout J K) (w : Cols u v ⊕ Fills → ℂ)
    (hbell : W.bell k = ⟨W.t k, zp.1.2, .east⟩)
    (hsw : (row u v G L₁ L₂ qProj (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X.toReg k))
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k ∪
        r.symm ⁻¹' futureSet pp m X.toReg k))
      false hY (canonicalScore u v q C₁ C₂)).Scored .arch (W.t k) 0 w) :
    (A.reading pp T Q).minus q k =
      (row u v G L₁ L₂ qProj (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X.toReg k))
        (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k ∪
          r.symm ⁻¹' futureSet pp m X.toReg k))
        false hY (canonicalScore u v q C₁ C₂)).picture i e S w zp :=
  compiled_minus_eq_test A pp T Q q C₁ C₂ k hθ hC₁ hC₂ hY (zp.1.1.comp i) (tint e S zp.2) G hG
    hG' r hW hV L₁ L₂ qProj w zp.1.2 hbell hsw

/-- **The positive price of a compiled complex reading at a sampled embedding.** As
`compiled_minus_eq_picture`; moreover the transfer is the identity at `k` and the last gates
`1 ⊗ T_b` are the evaluations at the tinted port of `zp` of the last gates `L₁`, `L₂`. -/
theorem compiled_plus_eq_picture (A : ScanReading.Compiled W (beltP P m ◇ X) u v) (pp : Fin P)
    (T : Bool → X ⇝ X) (Q : (rackP m ◇ X) ⇝ (rackP m ◇ X)) (q C₁ C₂ : ℝ) (k : ι)
    (hθ : W.t k ≠ 0) (hC₁ : A.r false = C₁) (hC₂ : A.r true = C₂)
    (hY : (A.bank k).sites.Nonempty) (hQ : Q.mat k = 1) (i : K →+* F) (e : J → ℕ+)
    (S : J → ℝ) (zp : Palette F (W.t k) J) (G : α → (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (L₁ L₂ : (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).val)
    (hG' : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).inv)
    (hL₁ : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₁.val)
    (hL₁' : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₁.inv)
    (hL₂ : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₂.val)
    (hL₂' : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₂.inv)
    (r : (belt P m) k × X.toReg k ≃ (A.bank k).Leg) (hW : (A.bank k).W.Plain r)
    (hV : ∀ b, (A.V b).mat k =
      ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM (G b).val).submatrix r r)
    (hT₁ : (ScanReading.replicate (P * m k) (ScanReading.unit (T false) k)).val =
      ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM L₁.val).submatrix r r)
    (hT₂ : (ScanReading.replicate (P * m k) (ScanReading.unit (T true) k)).val =
      ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM L₂.val).submatrix r r)
    (w : Cols u v ⊕ Fills → ℂ) (hbell : W.bell k = ⟨W.t k, zp.1.2, .east⟩)
    (hsw : (row u v G L₁ L₂ (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k))
      (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X.toReg k))
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k ∪
        r.symm ⁻¹' futureSet pp m X.toReg k))
      true hY (canonicalScore u v q C₁ C₂)).Scored .arch (W.t k) 0 w) :
    (A.reading pp T Q).plus q k =
      (row u v G L₁ L₂ (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k))
        (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X.toReg k))
        (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k ∪
          r.symm ⁻¹' futureSet pp m X.toReg k))
        true hY (canonicalScore u v q C₁ C₂)).picture i e S w zp :=
  compiled_plus_eq_test A pp T Q q C₁ C₂ k hθ hC₁ hC₂ hY hQ (zp.1.1.comp i) (tint e S zp.2) G L₁
    L₂ hG hG' hL₁ hL₁' hL₂ hL₂' r hW hV hT₁ hT₂ w zp.1.2 hbell hsw

end Compiled

namespace Arch

open Reverse

variable {P : ℕ} [NeZero P] [Presentation.Sound]

attribute [local instance] Reverse.Arch.nonzero

/-- The negative price of the forward reading at a sampled embedding. -/
theorem forward_minus_eq_picture (a : Reverse.Arch u v P) (q C₁ C₂ : ℝ) (k : a.ι)
    (hθ : a.W.t k ≠ 0) (hC₁ : a.A.r false = C₁) (hC₂ : a.A.r true = C₂)
    (hY : (a.A.bank k).sites.Nonempty) (i : K →+* F) (e : J → ℕ+) (S : J → ℝ)
    (zp : Palette F (a.W.t k) J) (G : α → (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).val)
    (hG' : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).inv)
    (r : (belt P a.m) k × a.X.toReg k ≃ (a.A.bank k).Leg) (hW : (a.A.bank k).W.Plain r)
    (hV : ∀ b, (a.A.V b).mat k =
      ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM (G b).val).submatrix r r)
    (L₁ L₂ : (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (qProj : Block (a.A.bank k).W.gen.portLayout J K) (w : Cols u v ⊕ Fills → ℂ)
    (hbell : a.W.bell k = ⟨a.W.t k, zp.1.2, .east⟩)
    (hsw : (row u v G L₁ L₂ qProj (proj (Puiseux J K) (r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k ∪
        r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
      false hY (canonicalScore u v q C₁ C₂)).Scored .arch (a.W.t k) 0 w) :
    a.forward.minus q k =
      (row u v G L₁ L₂ qProj (proj (Puiseux J K) (r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
        (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k ∪
          r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
        false hY (canonicalScore u v q C₁ C₂)).picture i e S w zp :=
  compiled_minus_eq_picture a.A a.p a.T a.Q q C₁ C₂ k hθ hC₁ hC₂ hY i e S zp G hG hG' r hW hV
    L₁ L₂ qProj w hbell hsw

/-- The positive price of the forward reading at a sampled embedding. -/
theorem forward_plus_eq_picture (a : Reverse.Arch u v P) (q C₁ C₂ : ℝ) (k : a.ι)
    (hθ : a.W.t k ≠ 0) (hC₁ : a.A.r false = C₁) (hC₂ : a.A.r true = C₂)
    (hY : (a.A.bank k).sites.Nonempty) (hQ : a.Q.mat k = 1) (i : K →+* F) (e : J → ℕ+)
    (S : J → ℝ) (zp : Palette F (a.W.t k) J)
    (G : α → (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (L₁ L₂ : (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).val)
    (hG' : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).inv)
    (hL₁ : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₁.val)
    (hL₁' : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₁.inv)
    (hL₂ : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₂.val)
    (hL₂' : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₂.inv)
    (r : (belt P a.m) k × a.X.toReg k ≃ (a.A.bank k).Leg) (hW : (a.A.bank k).W.Plain r)
    (hV : ∀ b, (a.A.V b).mat k =
      ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM (G b).val).submatrix r r)
    (hT₁ : (ScanReading.replicate (P * a.m k) (ScanReading.unit (a.T false) k)).val =
      ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM L₁.val).submatrix r r)
    (hT₂ : (ScanReading.replicate (P * a.m k) (ScanReading.unit (a.T true) k)).val =
      ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM L₂.val).submatrix r r)
    (w : Cols u v ⊕ Fills → ℂ) (hbell : a.W.bell k = ⟨a.W.t k, zp.1.2, .east⟩)
    (hsw : (row u v G L₁ L₂ (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k))
      (proj (Puiseux J K) (r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k ∪
        r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
      true hY (canonicalScore u v q C₁ C₂)).Scored .arch (a.W.t k) 0 w) :
    a.forward.plus q k =
      (row u v G L₁ L₂ (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k))
        (proj (Puiseux J K) (r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
        (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k ∪
          r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
        true hY (canonicalScore u v q C₁ C₂)).picture i e S w zp :=
  compiled_plus_eq_picture a.A a.p a.T a.Q q C₁ C₂ k hθ hC₁ hC₂ hY hQ i e S zp G L₁ L₂ hG hG'
    hL₁ hL₁' hL₂ hL₂' r hW hV hT₁ hT₂ w hbell hsw

/-- The negative price of the backward reading at a sampled embedding: the reversed pair `v, u`,
with the clipping bounds interchanged. -/
theorem backward_minus_eq_picture (a : Reverse.Arch u v P) (q C₁ C₂ : ℝ) (k : a.ι)
    (hθ : a.W.t k ≠ 0) (hC₁ : a.A.r true = C₁) (hC₂ : a.A.r false = C₂)
    (hY : (a.A.bank k).sites.Nonempty) (i : K →+* F) (e : J → ℕ+) (S : J → ℝ)
    (zp : Palette F (a.W.t k) J) (G : α → (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).val)
    (hG' : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).inv)
    (r : (belt P a.m) k × a.X.toReg k ≃ (a.A.bank k).Leg) (hW : (a.A.bank k).W.Plain r)
    (hV : ∀ b, (a.A.V b).mat k =
      ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM (G b).val).submatrix r r)
    (L₁ L₂ : (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (qProj : Block (a.A.bank k).W.gen.portLayout J K) (w : Cols v u ⊕ Fills → ℂ)
    (hbell : a.W.bell k = ⟨a.W.t k, zp.1.2, .east⟩)
    (hsw : (row v u G L₁ L₂ qProj (proj (Puiseux J K) (r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k ∪
        r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
      false hY (canonicalScore v u q C₁ C₂)).Scored .arch (a.W.t k) 0 w) :
    a.backward.minus q k =
      (row v u G L₁ L₂ qProj (proj (Puiseux J K) (r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
        (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k ∪
          r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
        false hY (canonicalScore v u q C₁ C₂)).picture i e S w zp :=
  compiled_minus_eq_picture (flipComplex a.A) a.p (fun b => a.T (!b)) (invG a.Q) q C₁ C₂ k hθ
    hC₁ hC₂ hY i e S zp G hG hG' r hW hV L₁ L₂ qProj w hbell hsw

/-- The positive price of the backward reading at a sampled embedding: the reversed pair `v, u`,
with the clipping bounds and the last gates interchanged. -/
theorem backward_plus_eq_picture (a : Reverse.Arch u v P) (q C₁ C₂ : ℝ) (k : a.ι)
    (hθ : a.W.t k ≠ 0) (hC₁ : a.A.r true = C₁) (hC₂ : a.A.r false = C₂)
    (hY : (a.A.bank k).sites.Nonempty) (hQ : a.Q.mat k = 1) (i : K →+* F) (e : J → ℕ+)
    (S : J → ℝ) (zp : Palette F (a.W.t k) J)
    (G : α → (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (L₁ L₂ : (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).val)
    (hG' : ∀ b, AbsoluteM (zp.1.1.comp i) (tint e S zp.2) (G b).inv)
    (hL₁ : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₁.val)
    (hL₁' : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₁.inv)
    (hL₂ : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₂.val)
    (hL₂' : AbsoluteM (zp.1.1.comp i) (tint e S zp.2) L₂.inv)
    (r : (belt P a.m) k × a.X.toReg k ≃ (a.A.bank k).Leg) (hW : (a.A.bank k).W.Plain r)
    (hV : ∀ b, (a.A.V b).mat k =
      ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM (G b).val).submatrix r r)
    (hT₁ : (ScanReading.replicate (P * a.m k) (ScanReading.unit (a.T true) k)).val =
      ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM L₁.val).submatrix r r)
    (hT₂ : (ScanReading.replicate (P * a.m k) (ScanReading.unit (a.T false) k)).val =
      ((Port.tinted (zp.1.1.comp i) e S zp.2).evalM L₂.val).submatrix r r)
    (w : Cols v u ⊕ Fills → ℂ) (hbell : a.W.bell k = ⟨a.W.t k, zp.1.2, .east⟩)
    (hsw : (row v u G L₁ L₂ (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k))
      (proj (Puiseux J K) (r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k ∪
        r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
      true hY (canonicalScore v u q C₁ C₂)).Scored .arch (a.W.t k) 0 w) :
    a.backward.plus q k =
      (row v u G L₁ L₂ (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k))
        (proj (Puiseux J K) (r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
        (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k ∪
          r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
        true hY (canonicalScore v u q C₁ C₂)).picture i e S w zp :=
  compiled_plus_eq_picture (flipComplex a.A) a.p (fun b => a.T (!b)) (invG a.Q) q C₁ C₂ k hθ
    hC₁ hC₂ hY (invG_mat_eq_one a.Q k hQ) i e S zp G L₁ L₂ hG hG' hL₁ hL₁' hL₂ hL₂' r hW hV hT₁
    hT₂ w hbell hsw

end Arch

end

end SectionConjecture.LogBound.ArchOutput
