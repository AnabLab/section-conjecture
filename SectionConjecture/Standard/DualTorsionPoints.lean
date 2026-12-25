import SectionConjecture.Standard.TorsionPointCoordinates
import SectionConjecture.Standard.DualIsogeny

/-!
# Torsion points of the dual abelian variety

Isogenies in both directions transfer the count of points killed by `p` to the dual.
Biduality identifies the dual of this variety with the original group scheme.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj CategoryTheory.Obj
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open AbelianSchemes.Construction (AbelianScheme)
open UnbundledDualData.Construction.UnbundledPicard (DualData)
open Kernel.Construction (kernelScheme)
open OAI.AlgebraicGeometry.Picard.PoincareBundle.Field.GroupRigidity (pointed_isMonHom)

namespace SectionConjecture.Standard.MultiplicativeTorsion

attribute [local instance] GroupDescent.Construction.groupHom_pow_isMonHom

/-- If `A` has `p^f` points killed by `p`, choose a dual `B` with `Bᵗ ≅ A` as group schemes
and `B[p^n](k) ≃ (ℤ/p^n)^f`. This is the isogeny invariance used in the draft
(`intnorms.tex`, lines 113–126, and `splitlocal.tex`, lines 197–199). -/
theorem exists_dual_with_torsion {k : Type} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    (A : AbelianScheme (Spec (.of k))) (f : ℕ)
    (hf : Nat.card {x : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver // x ^ p = 1} = p ^ f) (n : ℕ) :
    ∃ (B : AbelianScheme (Spec (.of k))) (D : DualData B.toOver) (e : D.abelian ≅ A.toOver),
      IsMonHom e.hom ∧ Nonempty ((Over.mk (𝟙 (Spec (.of k))) ⟶
        kernelScheme ((𝟙 B.toOver) ^ (p ^ n))) ≃* Multiplicative (Fin f → ZMod (p ^ n))) := by
  obtain @⟨X, _, _, _, hs, hc⟩ := A
  have := AGp.isSFT_of_over_field X
  have : GeometricallyIntegral X.hom :=
    (AGp.fromCommOver X).good_iff_of_field.mp ⟨hs, hc⟩
  obtain ⟨G, hG, rfl, rfl⟩ := AGp.covered X
  obtain ⟨E, P, h⟩ := AGp.DualTheory.exists_dual hG
  have h' := AGp.DualTheory.swap h
  have : IsProper E.over.hom := h.right.proper
  have : Smooth E.over.hom := h.right.smooth
  have : GeometricallyConnected E.over.hom := h.right.geo
  obtain ⟨u, hu⟩ := AGp.DualTheory.isogenous h
  obtain ⟨v, hv⟩ := AGp.DualTheory.isogenous h'
  have : IsFinite u.asOver.left := hu.finite
  have : IsFinite v.asOver.left := hv.finite
  have hE := card_eq_of_finite_homs u.asOver v.asOver hf
  let B : AbelianScheme (Spec (.of k)) := { toOver := E.over }
  obtain ⟨D⟩ := nonempty_dualData k B
  obtain ⟨i, hi⟩ := AV.Bridge.exists_dual_iso h' D
  have : IsMonHom i.hom := pointed_isMonHom G.over D.abelian i.hom hi
  exact ⟨B, D, i.symm, inferInstanceAs (IsMonHom i.inv), nonempty_kernel_point_equiv E.over hE n⟩

end SectionConjecture.Standard.MultiplicativeTorsion
