import SectionConjecture.LogBound.ArchOutput.CompiledPlus
import SectionConjecture.LogBound.Reverse.Complex

/-!
# Both orders of a complex program

Lemma 22.2 (`lem:pivot`), §23.7 and trchoice.tex 413–421, at the infinite place. A complex
program at one sampled entry (`Reverse.Arch`) is read in two orders: the forward reading
`Arch.forward` of its compiled instructions, and the backward reading `Arch.backward`, which
compiles the two expressions in the other order (`Reverse.flipComplex`), interchanges the last
gates and inverts the transfer. The negative and positive prices of both readings are the
volumes of the corresponding full rows at the archimedean port
(`ArchOutput.compiled_minus_eq_test`, `ArchOutput.compiled_plus_eq_test`).

For the backward reading, the first operand is `v`, the clipping bounds are interchanged, the
first last gate is `T true` and the transfer is `invG Q`, which is the identity at a window where
`Q` is (`invG_mat_eq_one`). The leaf gates and the bank are those of the forward reading.

* `invG_mat_eq_one`: the inverse of a transfer with identity matrix at `k` has identity matrix.
* `forward_minus_eq_test`, `forward_plus_eq_test`, `backward_minus_eq_test`,
  `backward_plus_eq_test`.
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

/-- The inverse of a matrix isomorphism whose matrix at `k` is the identity has the identity
matrix at `k`. -/
theorem invG_mat_eq_one {ι : Type} {w : ThermalScale ι} {X : ThermalReg w} (Q : X ⇝ X) (k : ι)
    (hQ : Q.mat k = 1) : (invG Q).mat k = 1 := by
  rw [MatrixIso.mat_invG]
  calc Q.back k = Q.mat k * Q.back k := by rw [hQ, Matrix.one_mul]
    _ = 1 := MatrixIso.forward Q k

namespace Arch

open Reverse

variable {P : ℕ} [NeZero P] [Presentation.Sound]

attribute [local instance] Reverse.Arch.nonzero

/-- **The negative price of the forward reading** is the volume at the archimedean port of the
negative full row (`compiled_minus_eq_test`). -/
theorem forward_minus_eq_test (a : Reverse.Arch u v P) (q C₁ C₂ : ℝ) (k : a.ι)
    (hθ : a.W.t k ≠ 0) (hC₁ : a.A.r false = C₁) (hC₂ : a.A.r true = C₂)
    (hY : (a.A.bank k).sites.Nonempty) (σ : K →+* ℂ) (z : J → ℂ)
    (G : α → (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM σ z (G b).val) (hG' : ∀ b, AbsoluteM σ z (G b).inv)
    (r : (belt P a.m) k × a.X.toReg k ≃ (a.A.bank k).Leg) (hW : (a.A.bank k).W.Plain r)
    (hV : ∀ b, (a.A.V b).mat k = ((⟨σ, z⟩ : Port J K .arch).evalM (G b).val).submatrix r r)
    (L₁ L₂ : (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (qProj : Block (a.A.bank k).W.gen.portLayout J K) (w : Cols u v ⊕ Fills → ℂ)
    (Pr : Thermal (a.W.t k)) (hbell : a.W.bell k = ⟨a.W.t k, Pr, .east⟩)
    (hsw : (row u v G L₁ L₂ qProj (proj (Puiseux J K) (r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k ∪
        r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
      false hY (canonicalScore u v q C₁ C₂)).Scored .arch (a.W.t k) 0 w) :
    a.forward.minus q k =
      (row u v G L₁ L₂ qProj (proj (Puiseux J K) (r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
        (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k ∪
          r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
        false hY (canonicalScore u v q C₁ C₂)).vol (⟨σ, z⟩ : Port J K .arch) w Pr :=
  compiled_minus_eq_test a.A a.p a.T a.Q q C₁ C₂ k hθ hC₁ hC₂ hY σ z G hG hG' r hW hV L₁ L₂
    qProj w Pr hbell hsw

/-- **The positive price of the forward reading** is the volume at the archimedean port of the
positive full row, when the transfer is the identity at `k` (`compiled_plus_eq_test`). -/
theorem forward_plus_eq_test (a : Reverse.Arch u v P) (q C₁ C₂ : ℝ) (k : a.ι)
    (hθ : a.W.t k ≠ 0) (hC₁ : a.A.r false = C₁) (hC₂ : a.A.r true = C₂)
    (hY : (a.A.bank k).sites.Nonempty) (hQ : a.Q.mat k = 1) (σ : K →+* ℂ) (z : J → ℂ)
    (G : α → (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (L₁ L₂ : (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM σ z (G b).val) (hG' : ∀ b, AbsoluteM σ z (G b).inv)
    (hL₁ : AbsoluteM σ z L₁.val) (hL₁' : AbsoluteM σ z L₁.inv)
    (hL₂ : AbsoluteM σ z L₂.val) (hL₂' : AbsoluteM σ z L₂.inv)
    (r : (belt P a.m) k × a.X.toReg k ≃ (a.A.bank k).Leg) (hW : (a.A.bank k).W.Plain r)
    (hV : ∀ b, (a.A.V b).mat k = ((⟨σ, z⟩ : Port J K .arch).evalM (G b).val).submatrix r r)
    (hT₁ : (ScanReading.replicate (P * a.m k) (ScanReading.unit (a.T false) k)).val =
      ((⟨σ, z⟩ : Port J K .arch).evalM L₁.val).submatrix r r)
    (hT₂ : (ScanReading.replicate (P * a.m k) (ScanReading.unit (a.T true) k)).val =
      ((⟨σ, z⟩ : Port J K .arch).evalM L₂.val).submatrix r r)
    (w : Cols u v ⊕ Fills → ℂ) (Pr : Thermal (a.W.t k))
    (hbell : a.W.bell k = ⟨a.W.t k, Pr, .east⟩)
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
        true hY (canonicalScore u v q C₁ C₂)).vol (⟨σ, z⟩ : Port J K .arch) w Pr :=
  compiled_plus_eq_test a.A a.p a.T a.Q q C₁ C₂ k hθ hC₁ hC₂ hY hQ σ z G L₁ L₂ hG hG' hL₁ hL₁'
    hL₂ hL₂' r hW hV hT₁ hT₂ w Pr hbell hsw

/-- **The negative price of the backward reading** is the volume at the archimedean port of the
negative full row of the reversed pair `v, u`, with the clipping bounds interchanged. -/
theorem backward_minus_eq_test (a : Reverse.Arch u v P) (q C₁ C₂ : ℝ) (k : a.ι)
    (hθ : a.W.t k ≠ 0) (hC₁ : a.A.r true = C₁) (hC₂ : a.A.r false = C₂)
    (hY : (a.A.bank k).sites.Nonempty) (σ : K →+* ℂ) (z : J → ℂ)
    (G : α → (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM σ z (G b).val) (hG' : ∀ b, AbsoluteM σ z (G b).inv)
    (r : (belt P a.m) k × a.X.toReg k ≃ (a.A.bank k).Leg) (hW : (a.A.bank k).W.Plain r)
    (hV : ∀ b, (a.A.V b).mat k = ((⟨σ, z⟩ : Port J K .arch).evalM (G b).val).submatrix r r)
    (L₁ L₂ : (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (qProj : Block (a.A.bank k).W.gen.portLayout J K) (w : Cols v u ⊕ Fills → ℂ)
    (Pr : Thermal (a.W.t k)) (hbell : a.W.bell k = ⟨a.W.t k, Pr, .east⟩)
    (hsw : (row v u G L₁ L₂ qProj (proj (Puiseux J K) (r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k ∪
        r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
      false hY (canonicalScore v u q C₁ C₂)).Scored .arch (a.W.t k) 0 w) :
    a.backward.minus q k =
      (row v u G L₁ L₂ qProj (proj (Puiseux J K) (r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
        (proj (Puiseux J K) (r.symm ⁻¹' presentSet a.p a.m a.X.toReg k ∪
          r.symm ⁻¹' futureSet a.p a.m a.X.toReg k))
        false hY (canonicalScore v u q C₁ C₂)).vol (⟨σ, z⟩ : Port J K .arch) w Pr :=
  compiled_minus_eq_test (flipComplex a.A) a.p (fun b => a.T (!b)) (invG a.Q) q C₁ C₂ k hθ hC₁
    hC₂ hY σ z G hG hG' r hW hV L₁ L₂ qProj w Pr hbell hsw

/-- **The positive price of the backward reading** is the volume at the archimedean port of the
positive full row of the reversed pair `v, u`, with the clipping bounds and the last gates
interchanged, when the transfer is the identity at `k` (then so is its inverse). -/
theorem backward_plus_eq_test (a : Reverse.Arch u v P) (q C₁ C₂ : ℝ) (k : a.ι)
    (hθ : a.W.t k ≠ 0) (hC₁ : a.A.r true = C₁) (hC₂ : a.A.r false = C₂)
    (hY : (a.A.bank k).sites.Nonempty) (hQ : a.Q.mat k = 1) (σ : K →+* ℂ) (z : J → ℂ)
    (G : α → (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (L₁ L₂ : (Block (a.A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM σ z (G b).val) (hG' : ∀ b, AbsoluteM σ z (G b).inv)
    (hL₁ : AbsoluteM σ z L₁.val) (hL₁' : AbsoluteM σ z L₁.inv)
    (hL₂ : AbsoluteM σ z L₂.val) (hL₂' : AbsoluteM σ z L₂.inv)
    (r : (belt P a.m) k × a.X.toReg k ≃ (a.A.bank k).Leg) (hW : (a.A.bank k).W.Plain r)
    (hV : ∀ b, (a.A.V b).mat k = ((⟨σ, z⟩ : Port J K .arch).evalM (G b).val).submatrix r r)
    (hT₁ : (ScanReading.replicate (P * a.m k) (ScanReading.unit (a.T true) k)).val =
      ((⟨σ, z⟩ : Port J K .arch).evalM L₁.val).submatrix r r)
    (hT₂ : (ScanReading.replicate (P * a.m k) (ScanReading.unit (a.T false) k)).val =
      ((⟨σ, z⟩ : Port J K .arch).evalM L₂.val).submatrix r r)
    (w : Cols v u ⊕ Fills → ℂ) (Pr : Thermal (a.W.t k))
    (hbell : a.W.bell k = ⟨a.W.t k, Pr, .east⟩)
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
        true hY (canonicalScore v u q C₁ C₂)).vol (⟨σ, z⟩ : Port J K .arch) w Pr :=
  compiled_plus_eq_test (flipComplex a.A) a.p (fun b => a.T (!b)) (invG a.Q) q C₁ C₂ k hθ hC₁
    hC₂ hY (invG_mat_eq_one a.Q k hQ) σ z G L₁ L₂ hG hG' hL₁ hL₁' hL₂ hL₂' r hW hV hT₁ hT₂ w Pr
    hbell hsw

end Arch

end

end SectionConjecture.LogBound.ArchOutput
