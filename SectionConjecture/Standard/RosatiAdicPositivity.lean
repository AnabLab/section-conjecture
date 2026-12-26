import Mathlib.Algebra.Module.Rat
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Module.Torsion.TateModule
import SectionConjecture.Foundations.PositiveInvolution
import SectionConjecture.Standard.EndFinite.Main
import SectionConjecture.LogBound.Projection.Recovery

/-!
# The `ℓ`-adic trace on `End⁰(G)` and positivity of the Rosati involution

For an abelian variety `G` over an algebraically closed field `k`, `End(G)` is
`LogBound.Projection.ring G k`, the represented endomorphisms of `G(k)`. It acts on the Tate
module `T_ℓ G = lim G(k)[ℓⁿ]` (`endTateRep`), and `adicTrace G ℓ` is the trace of this action
extended `ℚ`-linearly to `End⁰(G) = ℚ ⊗ End(G)`, that is, the trace on `V_ℓ G = ℚ_ℓ ⊗ T_ℓ G`.
This is the trace for which the books state positivity of the Rosati involution.

* `module_finite_ring`: `End(G)` is a finitely generated abelian group.
* `exists_rosati_adicTrace_pos`: positivity of the Rosati involution for the `ℓ`-adic trace.
-/

open SAV TauCeti
open scoped TensorProduct

namespace SectionConjecture.Standard

noncomputable section

variable {k : Type} [Field k]

/-- The `ℓ`-adic representation `f ↦ T_ℓ f` of `End(G)` on the Tate module
`T_ℓ G = lim G(k)[ℓⁿ]`. -/
def endTateRep (G : AbVar k) (ℓ : ℕ) [Fact ℓ.Prime] :
    LogBound.Projection.ring G k →+* Module.End ℤ_[ℓ] (TateModule ℓ (G.Point k)) where
  toFun f := TateModule.mapLinearMap f.val
  map_one' := LinearMap.ext fun _ => TateModule.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => TateModule.ext fun _ => rfl
  map_zero' := LinearMap.ext fun _ => TateModule.ext fun _ => rfl
  map_add' _ _ := LinearMap.ext fun _ => TateModule.ext fun _ => rfl

/-- The trace on `V_ℓ G` of an element of `End⁰(G) = ℚ ⊗ End(G)`: the `ℚ`-linear extension of
`f ↦ Tr (T_ℓ f)`, with values in `ℚ_ℓ`. -/
def adicTrace (G : AbVar k) (ℓ : ℕ) [Fact ℓ.Prime] :
    ℚ ⊗[ℤ] LogBound.Projection.ring G k →ₗ[ℚ] ℚ_[ℓ] :=
  (TensorProduct.lift (LinearMap.mk₂ ℤ
    (fun (q : ℚ) f => (q : ℚ_[ℓ]) * ((LinearMap.trace ℤ_[ℓ] _ (endTateRep G ℓ f) : ℤ_[ℓ]) : ℚ_[ℓ]))
    (fun _ _ _ => by rw [Rat.cast_add, add_mul])
    (fun _ _ _ => by simp only [zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast, mul_assoc])
    (fun _ _ _ => by rw [map_add, map_add, PadicInt.coe_add, mul_add])
    (fun _ _ _ => by
      rw [map_zsmul, map_zsmul]
      simp only [zsmul_eq_mul, PadicInt.coe_mul, PadicInt.coe_intCast]
      ring))).toAddMonoidHom.toRatLinearMap

theorem adicTrace_tmul (G : AbVar k) (ℓ : ℕ) [Fact ℓ.Prime] (q : ℚ)
    (f : LogBound.Projection.ring G k) :
    adicTrace G ℓ (q ⊗ₜ f) =
      (q : ℚ_[ℓ]) * ((LinearMap.trace ℤ_[ℓ] _ (endTateRep G ℓ f) : ℤ_[ℓ]) : ℚ_[ℓ]) :=
  rfl

/-- The `ℓ`-adic trace is a trace form: `Tr (x y) = Tr (y x)`. -/
theorem adicTrace_mul_comm (G : AbVar k) (ℓ : ℕ) [Fact ℓ.Prime]
    (x y : ℚ ⊗[ℤ] LogBound.Projection.ring G k) :
    adicTrace G ℓ (x * y) = adicTrace G ℓ (y * x) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [add_mul, mul_add, map_add, map_add, hx, hx']
  | tmul q f =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => rw [add_mul, mul_add, map_add, map_add, hy, hy']
    | tmul r g =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        adicTrace_tmul, adicTrace_tmul, (endTateRep G ℓ).map_mul f g, (endTateRep G ℓ).map_mul g f,
        LinearMap.trace_mul_comm, mul_comm q]

/-- **Standard result.** The endomorphism group of an abelian variety is a free `ℤ`-module of
finite rank, at most `4 g²` for `g = dim G`. Milne, *Abelian Varieties*, Chapter I, Theorem
10.15; Edixhoven–van der Geer–Moonen, *Abelian Varieties*, Corollary (12.11); Mumford, *Abelian
Varieties*, §19, Theorem 3. Here `End(G)` is `LogBound.Projection.ring G k`, the represented
endomorphisms of the geometric points: since `k` is algebraically closed and `G` is reduced, a
morphism `G → G` is determined by its action on `G(k)`, and one that fixes `0` is a
homomorphism (Mumford, §4, Corollary 1), so this group is `End(G)`.

The proof is in `Standard/EndFinite/`: `End(G) / ℓ` acts faithfully on the finite group
`G(k)[ℓ]` for `ℓ` invertible in `k`, and degrees of line bundles on curves in `G` give
homomorphisms `End(G) → ℤ` that separate points. The bound `4 g²` is not proved. -/
theorem module_finite_ring [IsAlgClosed k] (G : AbVar k) :
    Module.Finite ℤ (LogBound.Projection.ring G k) :=
  EndFinite.finite_ring G

/-- **Standard result.** Positivity of the Rosati involution, for the `ℓ`-adic trace. Let `G`
be an abelian variety over an algebraically closed field `k` and `ℓ` a prime different from the
characteristic of `k`. Then `End⁰(G) = ℚ ⊗ End(G)` has a `ℚ`-linear anti-automorphism `σ` of
order two (the Rosati involution `f† = λ⁻¹ ∘ f^∨ ∘ λ` of a polarization `λ`) such that for
`x ≠ 0` the trace of `x σ(x)` on `V_ℓ G` is a positive rational number. Milne, *Abelian
Varieties*, Chapter I, §14 and Theorem 14.3; Edixhoven–van der Geer–Moonen, *Abelian
Varieties*, (12.23) and Theorem 12.26 (ii); Mumford, *Abelian Varieties*, §20 and §21,
Theorem 1. The books state positivity for the trace of the characteristic polynomial of
`x σ(x)`; that polynomial is the characteristic polynomial of `x σ(x)` on `V_ℓ G` (Milne,
Proposition 10.20; Edixhoven–van der Geer–Moonen, Theorem (12.18); Mumford, §19, Theorem 4),
so the two traces agree. Here `adicTrace G ℓ` is that trace on `V_ℓ G`, the `ℚ`-linear extension
of `f ↦ Tr (T_ℓ f)`, where `T_ℓ G = lim G(k)[ℓⁿ]` is free of rank `2 dim G` over `ℤ_ℓ` (Milne,
Proposition 10.5). This needs further decomposition: the proof goes through the
Riemann–Roch theorem, `Tr (x σ(x)) = 2g (D^{g-1} · x^* D) / (D^g)` for the ample divisor `D` of
the polarization (Milne, Theorem 14.3; Edixhoven–van der Geer–Moonen, (12.26) (i)).

Searched for a Lean proof in Mathlib, TauCeti, openai/math and this project: openai/math has
Rosati conditions for PEL data (`AbelianModuli.ReferenceFamily.ActionData.RosatiConjugation`),
dual abelian schemes as data and pullback along homomorphisms (`Picard/Homomorphisms/`), but no
positivity theorem for the endomorphism algebra of an abelian variety, and nothing on
`SAV.AbVar`. -/
theorem exists_rosati_adicTrace_pos [IsAlgClosed k] (G : AbVar k) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) :
    ∃ σ : ℚ ⊗[ℤ] LogBound.Projection.ring G k →ₗ[ℚ] ℚ ⊗[ℤ] LogBound.Projection.ring G k,
      (∀ x y, σ (x * y) = σ y * σ x) ∧ (∀ x, σ (σ x) = x) ∧
      ∀ x, x ≠ 0 → ∃ q : ℚ, 0 < q ∧ adicTrace G ℓ (x * σ x) = q := by
  sorry

end

end SectionConjecture.Standard
