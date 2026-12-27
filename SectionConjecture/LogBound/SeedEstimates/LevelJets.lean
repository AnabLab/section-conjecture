import SectionConjecture.LogBound.SeedEstimates.LevelMark

/-!
# The prescribed jets on the joint ordinary desk

For #2719 and #2721. The scalar chart and the later common cover have
different fields. Their two chosen complex evaluations agree on the
scalar chart. This identifies the first fraction field as a subfield of
the second and transports all jet flags with the given variable order.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open Function MvPolynomial PeriodFlags
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems FormalFlags

variable {H : Hall} {F L : IntermediateField ℚ ℂ} {D : Desk F} {B : Desk L} {h : ℕ}

/-- Both marks read the same regular functions. Only the first pass
needs to be surjective on coordinate rings. -/
theorem level_inclusion (u : Pass D H) (hu : Surjective u.ψ)
    (frac : letI := D.val.toAlgebra; IsFractionRing D.A F)
    (p : Pass B H) (read : ∀ a, (B.val (p.ψ a)).val = (D.val (u.ψ a)).val) :
    F ≤ L := by
  let := D.val.toAlgebra
  have : IsFractionRing D.A F := frac
  have mem (b : D.A) : (D.val b).val ∈ L := by
    obtain ⟨a, rfl⟩ := hu b
    rw [← read]
    exact (B.val (p.ψ a)).property
  intro c hc
  change (⟨c, hc⟩ : F).val ∈ L
  obtain ⟨x, y, _, e⟩ := IsFractionRing.div_surjective D.A (⟨c, hc⟩ : F)
  rw [← e]
  exact L.div_mem (mem x) (mem y)

private theorem level_rigid (φ : MvPolynomial (Fin h) ℚ →+* B.A) (hφ : φ.Etale)
    (frac : letI := B.val.toAlgebra; IsFractionRing B.A L)
    (d : Derivation ℚ L L) (hd : ∀ j, d (B.val (φ (X j))) = 0) : d = 0 := by
  have hz (a : B.A) : d (B.val a) = 0 := by
    refine deriv_eq_zero_of_etale hφ B.val d (fun x => ?_) a
    induction x using MvPolynomial.induction_on with
    | C r =>
      change d (((B.val.comp φ).comp C) r) = 0
      rw [RingHom.ext_rat ((B.val.comp φ).comp C) (algebraMap ℚ L), d.map_algebraMap]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
    | mul_X x i hx =>
      rw [map_mul, map_mul, d.leibniz, hx, hd, smul_zero, smul_zero, add_zero]
  let := B.val.toAlgebra
  have : IsFractionRing B.A L := frac
  ext a : 1
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective B.A a
  change d (B.val x / B.val y) = 0
  rw [d.leibniz_div, hz, hz, smul_zero, smul_zero, sub_zero, smul_zero]

/-- On the same fraction desk as the joint tests, retain all prescribed
coordinates. The output controls every connection and jet by
`JetOver.connection` and `JetOver.jets`. -/
theorem level_jets (u : Pass D H) (hu : Surjective u.ψ)
    (frac : letI := D.val.toAlgebra; IsFractionRing D.A F)
    (p : Pass B H) (hp : p.ψ.Etale)
    (read : ∀ a, (B.val (p.ψ a)).val = (D.val (u.ψ a)).val)
    (field : letI := B.val.toAlgebra; IsFractionRing B.A L)
    {R : Type} [CommRing R] (e : H.A ≃+* R)
    (φ : MvPolynomial (Fin h) ℚ →+* R) (hφ : φ.Etale)
    (y : Fin h → H.Aˣ) (hy : ∀ j, e (y j) = φ (X j))
    (t : FlagData F h) (ht : ∀ j, t.y j = D.val (u.ψ (y j)))
    (ind : AlgebraicIndependent ℚ t.y) :
    ∃ (i : F ≤ L) (T : FlagData L h), JetOver (IntermediateField.inclusion i).toRingHom t T ∧
      ∀ j, T.y j = B.val (p.ψ (y j)) := by
  let i := level_inclusion u hu frac p read
  let f := (IntermediateField.inclusion i).toRingHom
  have coord (j) : f (t.y j) = B.val (p.ψ (y j)) := by
    rw [ht]
    exact Subtype.ext (read (y j)).symm
  have rig (d : Derivation ℚ L L) (hd : ∀ j, d (f (t.y j)) = 0) : d = 0 := by
    apply level_rigid (p.ψ.comp (e.symm.toRingHom.comp φ))
      (RingHom.Etale.stableUnderComposition _ _
        (RingHom.Etale.stableUnderComposition _ _ hφ
          (RingHom.Etale.of_bijective e.symm.bijective)) hp) field
    intro j
    change d (B.val (p.ψ (e.symm (φ (X j))))) = 0
    rw [← hy, e.symm_apply_apply, ← coord, hd]
  obtain ⟨T, hT⟩ := JetOver.ascend t f ind rig
  exact ⟨i, T, hT, fun j => (hT.coord j).symm.trans (coord j)⟩

/-- Both routes from the scalar chart to the complex point give the
same full flag. No embedding of the level field into the original
scalar field is assumed. -/
theorem level_flag {E : Type} [Field E] [CharZero E] {t : FlagData F h}
    {T : FlagData L h} {S : FlagData E h} {σ : F →+* E} {i : F ≤ L}
    (a : JetOver σ t S) (b : JetOver (IntermediateField.inclusion i).toRingHom t T)
    (τ : E →+* ℂ) (hτ : ∀ x : F, τ (σ x) = x.val) (d R : ℕ) :
    (flag T d R).vecScale L.val.toRingHom = (flag S d R).vecScale τ := by
  rw [← b.flag_scale, ← a.flag_scale]
  have comp : τ.comp σ = F.val.toRingHom := RingHom.ext hτ
  funext j
  change vecSpan _ (vecSpan _ _) = vecSpan _ (vecSpan _ _)
  rw [vecSpan_vecSpan, vecSpan_vecSpan, comp]
  rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
