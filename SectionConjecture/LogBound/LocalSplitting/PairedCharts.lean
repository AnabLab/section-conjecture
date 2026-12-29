import SectionConjecture.LogBound.LocalSplitting.ChartMeet
import SectionConjecture.LogBound.LocalSplitting.RightOverlap

/-!
# The pair patch with independent right coordinates

Trperiod 981–1013. Take the designated arguments on the given chart
and the perturbation on a second chart of the identity. The patch
is open in the same product and carries both coordinate systems.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open AlgebraicGeometry CategoryTheory SAV AV Vertical.Family TorusCharts Division InverseChart

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G} {σ : Type}
  {u : σ → O.R}

attribute [local instance] PairPatch.ring PairPatch.alg

/-- The chart on the right is independent of the functions used to
separate the designated point on the left. -/
theorem exists_paired_charts (ν : Parameters O.origin u) (d : O.R) (hd : O.origin d ≠ 0)
    (W : OriginChart G) (δ : ν.J → W.R) (hδ : (algebraMap k W.R).FormalChart δ) :
    ∃ P : PairPatch O d (u ∘ ν.index) ν.coord,
      IsOpenImmersion (Pullback.pairMap O P.left P.right) ∧
      ∃ v : W.R →ₐ[k] P.A, P.atOrigin.comp v = W.origin ∧
        G.map v (chartPoint W) = G.map P.right (chartPoint O) ∧
        (MvPolynomial.aeval (R := k)
          (Sum.elim (P.left ∘ u ∘ ν.index) (v ∘ δ))).toRingHom.Etale := by
  obtain ⟨f, hf, i, hi, hb, -, he⟩ := exists_chart_meet O W
  let j := IsScalarTower.toAlgHom k O.R (Localization.Away f)
  let b := Fractions.lift f O.origin (isUnit_iff_ne_zero.mpr hf)
  have hj : IsOpenImmersion (Sp.map j.toRingHom) := by
    change IsOpenImmersion (Sp.map (algebraMap O.R (Localization.Away f)))
    unfold Sp.map
    infer_instance
  have ha : (algebraMap k (Localization.Away f)).FormalChart (i ∘ δ) := by
    convert hδ.postcomp he.formallyEtale using 1
    exact i.comp_algebraMap.symm
  obtain ⟨e, hbe, h₁, h₂⟩ := exists_right_overlap ν j hj b (Fractions.lift_comp _ _ _)
    (i ∘ δ) ha
  let m := IsScalarTower.toAlgHom k (Localization.Away f) (Localization.Away e)
  let b' := Fractions.lift e b (isUnit_iff_ne_zero.mpr hbe)
  have hm : IsOpenImmersion (Sp.map m.toRingHom) := by
    change IsOpenImmersion (Sp.map (algebraMap (Localization.Away f) (Localization.Away e)))
    unfold Sp.map
    infer_instance
  have : IsOpenImmersion (Sp.map (m.comp j).toRingHom) := by
    change IsOpenImmersion (Sp.map (m.toRingHom.comp j.toRingHom))
    rw [Sp.map_comp]
    infer_instance
  have := smooth O
  have : Algebra.FinitePresentation k (Localization.Away f) := .trans k O.R _
  have : Algebra.FinitePresentation k (Localization.Away e) := .trans k (Localization.Away f) _
  have hz : b'.comp (m.comp j) = O.origin := by
    rw [← AlgHom.comp_assoc, Fractions.lift_comp, Fractions.lift_comp]
  obtain ⟨P, ho, v, hv, hp, h⟩ :=
    exists_pairPatch_over ν d hd (m.comp j) b' hz (m ∘ i ∘ δ) h₁ h₂
  refine ⟨P, ho, v.comp (m.comp i), ?_, ?_, h⟩
  · rw [← AlgHom.comp_assoc, hp, ← AlgHom.comp_assoc, Fractions.lift_comp]
    exact hb
  · rw [← hv, G.map_comp, G.map_comp, G.map_comp, G.map_comp, hi]

/-- A specialization whose right argument is the origin of the
second chart is over the original origin as well. -/
theorem same_chart_origin {W : OriginChart G} {B : Type} [CommRing B] [Algebra k B]
    (v : W.R →ₐ[k] B) (r : O.R →ₐ[k] B)
    (h : G.map v (chartPoint W) = G.map r (chartPoint O))
    {L : Type} [Field L] (χ : k →+* L) (q : B →+* L)
    (hq : q.comp v.toRingHom = χ.comp W.origin.toRingHom) :
    q.comp r.toRingHom = χ.comp O.origin.toRingHom := by
  let := χ.toAlgebra
  let Q : B →ₐ[k] L := ⟨q, fun a => by
    have he := RingHom.congr_fun hq (algebraMap k W.R a)
    change q (v (algebraMap k W.R a)) = χ (W.origin (algebraMap k W.R a)) at he
    rw [v.commutes, W.origin.commutes, Algebra.algebraMap_self_apply] at he
    exact he⟩
  have hv : Q.comp v = W.atZero L := AlgHom.ext (RingHom.congr_fun hq)
  have hr : Q.comp r = O.atZero L := by
    apply O.toChart.point_injective
    change G.map _ (chartPoint O) = _
    rw [G.map_comp, ← h, ← G.map_comp, hv, O.point_atZero]
    exact W.point_atZero
  exact congrArg AlgHom.toRingHom hr

end SectionConjecture.LogBound.LocalSplitting.Receiver
