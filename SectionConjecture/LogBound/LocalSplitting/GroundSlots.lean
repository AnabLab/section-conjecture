import SectionConjecture.LogBound.Division.Fractions
import SectionConjecture.LogBound.InverseChart.Chart
import SectionConjecture.LogBound.InverseChart.EtaleCoordinates
import SectionConjecture.LogBound.InverseChart.Quadratic
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Ground coordinates for the independent argument

Trperiod 981–1013. Choose a chart over the ground field, centred at
the identity. The ordinary perturbation uses one argument for each
dimension of the abelian variety.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open SAV AV AlgebraicGeometry CategoryTheory InverseChart Division

/-- Shrink a chosen chart and count its centred parameters. -/
theorem ground_slots_at {F : Type} [Field F] {A : AbVar F} {g : ℕ}
    (hd : topologicalKrullDim A.sch.left = (g : WithBot ℕ∞)) (O : OriginChart A)
    {σ : Type} {u : σ → O.R} (ν : Parameters O.origin u) :
    Fintype.card ν.J = g ∧ ∃ (V : OriginChart A) (a : Fin g → V.R),
      (algebraMap F V.R).FormalChart a ∧ ∀ i, V.origin (a i) = 0 := by
  have := smooth O
  obtain ⟨f, hf, hν⟩ := exists_formalChart (z := ν.coord) ν.basis
    fun j => (ν.linear_coord j).symm
  let i := IsScalarTower.toAlgHom F O.R (Localization.Away f)
  let b := Fractions.lift f O.origin (isUnit_iff_ne_zero.mpr hf)
  have hi : IsOpenImmersion (specMap i).left := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O.R (Localization.Away f))))
    infer_instance
  let C : AV.Chart A := {
    R := Localization.Away f
    inclusion := specMap i ≫ O.inclusion
    isOpen := by
      change IsOpenImmersion ((specMap i).left ≫ O.inclusion.left)
      infer_instance }
  have hb₀ : b.comp i = O.origin := Fractions.lift_comp _ _ _
  have hb : C.point b = 0 := by
    change Additive.ofMul (specMap b ≫ specMap i ≫ O.inclusion) = _
    rw [← Category.assoc, ← specMap_comp, hb₀]
    exact O.point_origin
  let U : OriginChart A := ⟨C, b, hb⟩
  let z : ν.J → U.R := i ∘ ν.coord
  have hz : (algebraMap F U.R).FormalChart z := hν
  have := smooth U
  have : IsOpenImmersion U.inclusion.left := U.toChart.isOpen
  have : GrpObj (Over.mk A.sch.hom) := A.group
  have : Smooth A.sch.hom := smooth_of_grpObj _
  have : IrreducibleSpace A.sch.left :=
    GeometricallyIrreducible.irreducibleSpace A.sch.hom (fun _ _ => isOpen_discrete _)
  let x : Sp U.R := ⟨RingHom.ker U.origin, RingHom.ker_isPrime _⟩
  have hr := (Sp.chart_map (RingHom.finitePresentation_algebraMap.mpr inferInstance) hz x).rdim
  change (spec F U.R).hom.rdim x = Nat.card ν.J at hr
  rw [← U.inclusion.w, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add,
    Nat.card_eq_fintype_card] at hr
  have he := (A.sch.hom.smoothAt (U.inclusion.left x)).rdim_eq_of_irreducible
  rw [hr, hd] at he
  have hc : Fintype.card ν.J = g := by exact_mod_cast he
  refine ⟨hc, ?_⟩
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨U, z ∘ e, hz.reindex e, fun j => ?_⟩
  exact (DFunLike.congr_fun hb₀ (ν.coord (e j))).trans (ν.coord_zero _)

/-- Centred coordinates on an affine neighbourhood of zero, with
the number of slots prescribed by the dimension of the variety. -/
theorem exists_ground_slots {F : Type} [Field F] (A : AbVar F) {g : ℕ}
    (hd : topologicalKrullDim A.sch.left = (g : WithBot ℕ∞)) :
    ∃ (O : OriginChart A) (a : Fin g → O.R),
      (algebraMap F O.R).FormalChart a ∧ ∀ i, O.origin (a i) = 0 := by
  obtain ⟨O⟩ := originChart_nonempty A
  obtain ⟨t, ht⟩ : ∃ t : Finset O.R, Algebra.adjoin F (t : Set O.R) = ⊤ :=
    Algebra.FiniteType.out
  have hu : Algebra.adjoin F (Set.range fun j : t => j.val) = ⊤ := by simpa using ht
  obtain ⟨ν⟩ := Parameters.exists_for O.origin _ hu
  exact (ground_slots_at hd O ν).2

end SectionConjecture.LogBound.LocalSplitting.Receiver
