import SectionConjecture.LogBound.Extension.Algebraic
import OAI.NumberTheory.Transcendence.MixedTate.AV.BasePeriod
import OAI.NumberTheory.Transcendence.MixedTate.AV.NFProof

/-!
# A number field for the abelian variety and its universal extension

For #2719 and #2721, trperiod 1092–1157. Keep the actual embedding of
the scalar field into ℂ. Once the lower bound on constants has been
chosen, the application may enlarge the constants for the other data.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry SAV
open OAI.NumberTheory.Transcendence AGp

namespace SectionConjecture.LogBound.AbelianPanel

open Vertical AV

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k]
    [Algebra k ℂ]

private theorem fixed_embedding :
    ∃ e : k ≃ₐ[ℚ] qbar, ∀ x, (e x : ℂ) = algebraMap k ℂ x := by
  let f := IsScalarTower.toAlgHom ℚ k ℂ
  let g : k →ₐ[ℚ] qbar := f.codRestrict qbar.toSubalgebra fun x =>
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom f)
  have hg := Algebra.IsAlgebraic.algHom_bijective₂ g (IsAlgClosed.lift : qbar →ₐ[ℚ] k)
  exact ⟨AlgEquiv.ofBijective g hg.1, fun _ => rfl⟩

omit [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] [Algebra k ℂ] in
private theorem reverse_base (e : k ≃ₐ[ℚ] qbar) (A : AGp (Sp k)) :
    Nonempty (Cart (Sp.map e.symm.toRingHom) A (A.baseChange (Sp.map e.toRingHom))) := by
  let f := Sp.map e.toRingHom
  let g := Sp.map e.symm.toRingHom
  have h : g ≫ f = 𝟙 (Sp k) := by
    change Sp.map _ ≫ Sp.map _ = _
    rw [← Sp.map_comp, show e.symm.toRingHom.comp e.toRingHom = .id k by ext; simp, Sp.map_id]
  let a := (A.baseChange f).cart g
  let i := (Cart.id A).iso ((a.comp (A.cart f)).cast h)
  exact ⟨((Cart.ofIso i).comp a).cast (Category.id_comp _)⟩

/-- The Cartesian arrows on the group and the universal extension form
one square with the two projections. -/
theorem extension_model {G : AbVar k} {n : ℕ} (V : Universal G n) :
    ∃ K₀ : IntermediateField ℚ ℂ, NumberField K₀ ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K], K₀ ≤ K →
      ∃ (u : Sp k ⟶ Sp K) (B : AGp (Sp K)) (E : B.VecExt)
        (a : Cart u (model G) B) (b : Cart u V.E.total E.total),
        u.pt (Sp.pt (algebraMap k ℂ)) = Sp.pt (algebraMap K ℂ) ∧
        B.AbVar ∧ E.Universal ∧ b.Comm a V.E.p E.p := by
  let := ExpTheory.assembled
  let := UVETheory.assembled
  let := NFTheory.assemblyStep
  obtain ⟨e, he⟩ := fixed_embedding (k := k)
  let A := model G
  let f := Sp.map e.toRingHom
  obtain ⟨a₀⟩ := reverse_base e A
  obtain ⟨K₀, hK, desc⟩ := NFTheory.desc_av ((model_abVar G).baseChange f)
  refine ⟨K₀, hK, fun K _ h => ?_⟩
  obtain ⟨B, c, hB, _⟩ := desc K h
  obtain ⟨E, hE⟩ := hB.exists_universal (Sp.pt (algebraMap K ℂ))
  let a := a₀.comp c
  obtain ⟨b, hb⟩ := hE.exists_cart V.isUniversal hB.semi a (Sp.pt (algebraMap k ℂ))
  refine ⟨_, B, E, a, b, ?_, hB, hE, hb⟩
  rw [Scheme.pt.pt_comp, Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt]
  apply congrArg Sp.pt
  ext x
  change algebraMap k ℂ (e.symm (inclQbar K x)) = x.val
  rw [← he, e.apply_symm_apply]
  rfl

end SectionConjecture.LogBound.AbelianPanel
