import SectionConjecture.Standard.EndFinite.Degree
import SectionConjecture.Standard.EndFinite.Divisible
import SectionConjecture.Standard.EndFinite.Torsionless
import SectionConjecture.Standard.TorsionFiniteEtale

/-!
# The endomorphism ring of an abelian variety is a finitely generated abelian group

Let `G` be an abelian variety over an algebraically closed field of any characteristic. Take a
prime `ℓ` that is invertible in `k`.

* `End(G) / ℓ` embeds in the endomorphisms of the finite group `G(k)[ℓ]`
  (`exists_eq_nsmul_of_torsion`).
* Homomorphisms `End(G) → ℤ` separate points (`exists_addMonoidHom_ne_zero`).

An abelian group with these two properties is finitely generated (`finite_of_torsionless`).
-/

open SAV

namespace SectionConjecture.Standard.EndFinite

open AV LogBound.Projection

variable {k : Type} [Field k] [IsAlgClosed k]

/-- The endomorphism ring of an abelian variety over an algebraically closed field is a finitely
generated `ℤ`-module. Mumford, *Abelian Varieties*, §19, Theorem 3. -/
theorem finite_ring (G : AbVar k) : Module.Finite ℤ (ring G k) := by
  obtain ⟨ℓ, hℓ, hℓk⟩ : ∃ ℓ : ℕ, 1 < ℓ ∧ (ℓ : k) ≠ 0 := by
    by_contra! h
    have h2 := h 2 (by norm_num)
    have h3 := h 3 (by norm_num)
    push_cast at h2 h3
    exact one_ne_zero (α := k) (by linear_combination h3 - h2)
  have := TorsionFiniteEtale.finite_nsmul_eq_zero G k hℓk
  let ρ (φ : ring G k) (x : {x : G.Point k // ℓ • x = 0}) : {x : G.Point k // ℓ • x = 0} :=
    ⟨φ.val x.val, by rw [← map_nsmul, x.property, map_zero]⟩
  refine finite_of_torsionless hℓ ρ (fun φ ψ h => ?_) exists_addMonoidHom_ne_zero
  obtain ⟨g, hg, he⟩ := exists_eq_nsmul_of_torsion (f := (φ - ψ).val) (φ - ψ).property hℓk
    fun x hx => sub_eq_zero.mpr (congrArg Subtype.val (congrFun h ⟨x, hx⟩))
  exact ⟨⟨g, hg⟩, Subtype.ext he⟩

end SectionConjecture.Standard.EndFinite
