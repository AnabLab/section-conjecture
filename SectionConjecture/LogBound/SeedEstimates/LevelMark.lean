import SectionConjecture.LogBound.KummerPanel.GenericPoint
import SectionConjecture.LogBound.TorusCharts.ScalarJets
import OAI.NumberTheory.Transcendence.Fields.CountableImages
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Countable
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# A generic mark on the common level cover

For #2719 and #2721, the level cover used in `SeedBridge.joint_tests`
may have a larger field of constants than the scalar chart. Choose
its generic mark above the prescribed scalar evaluation. Conjugacy
is applied to the tensor product with the enlarged constants, so the
resulting point fixes their specified embedding as well.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open Function AlgebraicGeometry OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped TensorProduct

variable {H J : Hall}

private theorem across_constants {L : IntermediateField ℚ ℂ} [FiniteDimensional ℚ L]
    (i : H.E ≤ L) (x y : H.Pt) (hx : Injective x.toRingHom) (hy : Injective y.toRingHom) :
    ∃ α : ℂ ≃+* ℂ, (∀ c : L, α c.val = c.val) ∧ ∀ a, α (x a) = y a := by
  let := (IntermediateField.inclusion i).toAlgebra
  have : IsScalarTower H.E L ℂ := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite H.E L := Module.Finite.of_restrictScalars_finite ℚ _ _
  have := H.geometric L
  have := KummerPanel.hall_smooth H
  have := MarkedCharts.countable_of_finiteType H.A
  have : Countable (H.A ⊗[H.E] L) := Finsupp.Countable.of_moduleFinite (R := H.A)
  let eval (z : H.Pt) : H.A ⊗[H.E] L →+* ℂ :=
    (Algebra.TensorProduct.lift (Sol.equivAlgHom z)
      (IsScalarTower.toAlgHom H.E L ℂ) (fun _ _ => Commute.all ..)).toRingHom
  have left (z : H.Pt) (a : H.A) : eval z (a ⊗ₜ[H.E] (1 : L)) = z a := by
    simp [eval]
  have right (z : H.Pt) (c : L) : eval z ((1 : H.A) ⊗ₜ[H.E] c) = c.val := by
    simp [eval]
  have inj (z : H.Pt) (hz : Injective z.toRingHom) : Injective (eval z) := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply Ideal.eq_bot_of_under_eq_bot (R := H.A)
    refine eq_bot_iff.mpr fun a ha => ?_
    change eval z (a ⊗ₜ[H.E] (1 : L)) = 0 at ha
    rw [left] at ha
    exact Ideal.mem_bot.mpr (hz (ha.trans (map_zero z.toRingHom).symm))
  obtain ⟨α, hα⟩ := Fields.conjugate_of_countable (eval x) (eval y) (Set.countable_range _)
    (fun z => (map_eq_zero_iff _ (inj x hx)).trans (map_eq_zero_iff _ (inj y hy)).symm)
  exact ⟨α, fun c => by simpa only [right] using hα ((1 : H.A) ⊗ₜ[H.E] c),
    fun a => by simpa only [left] using hα (a ⊗ₜ[H.E] (1 : L))⟩

/-- Lift the specified generic evaluation across the given étale pass.
The output is one actual marked point. This only specifies its projection
on regular functions, leaving all deck information in the chosen mark. -/
theorem level_mark (p : Pass J H) (hp : p.ψ.Etale)
    (y : H.Pt) (hy : Injective y.toRingHom) :
    ∃ z : J.Mark, Injective (J.loc z).toRingHom ∧ ∀ a, J.loc z (p.ψ a) = y a := by
  obtain ⟨u, hu⟩ := KummerPanel.hall_point J
  obtain ⟨α, fix, e⟩ := across_constants p.le (p.pt u) y
    (hu.comp (PeriodFlags.injective_of_etale hp)) hy
  let v : J.Pt := ⟨α.toRingHom.comp u.toRingHom, fun c => by
    change α (u (algebraMap J.E J.A c)) = _
    rw [u.commutes]
    exact fix c⟩
  obtain ⟨z, hz⟩ := J.surjective v
  exact ⟨z, hz.symm ▸ (show Injective v.toRingHom from α.injective.comp hu), fun a => by
    rw [hz]
    exact e a⟩

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
    {F : IntermediateField ℚ ℂ} {D : Desk F}

omit [CharZero K] in
/-- The actual level mark above the scalar functions of `jet_desk`,
before passing to a principal refinement. -/
theorem level_above (q : Pass J H) (hq : q.ψ.Etale) (u : Pass D H)
    (v : H.A →+* K) (σ : F →+* K) (hv : ∀ a, σ (D.val (u.ψ a)) = v a)
    (hs : ∀ a : F, algebraMap K ℂ (σ a) = a.val) (hu : Injective u.ψ) :
    ∃ z : J.Mark, Injective (J.loc z).toRingHom ∧
      ∀ a, J.loc z (q.ψ a) = algebraMap K ℂ (v a) := by
  have hy : Injective (D.loc D.zero).toRingHom := by
    change Injective (D.eval D.zero)
    rw [← D.embed_comp]
    exact (algebraMap F ℂ).injective.comp D.inj
  obtain ⟨z, hz, e⟩ := level_mark q hq (u.pt (D.loc D.zero)) (hy.comp hu)
  refine ⟨z, hz, fun a => (e a).trans ?_⟩
  change D.eval D.zero (u.ψ a) = _
  rw [← D.embed_comp, ← hv, hs]
  rfl

/-- The whole coefficient field at the later principal desk is
algebraic over the original scalar function field. Its given embedding
into the complex numbers therefore works for `DeskList.algebraic`. -/
theorem level_algebraic (p : Pass D H) (hp : p.ψ.Etale)
    (v : H.A →+* K) (hv : ∀ a, (D.val (p.ψ a)).val = algebraMap K ℂ (v a))
    (frac : letI := D.val.toAlgebra; IsFractionRing D.A F) :
    ∀ a : F, IsAlgebraic K a.val := by
  have alg (b : D.A) : IsAlgebraic K (D.val b).val := by
    apply FieldDerivation.isAlgebraic_iff_deriv_zero.mpr
    intro d
    refine PeriodFlags.deriv_eq_zero_of_etale hp (F.val.toRingHom.comp D.val)
      (d.restrictScalars ℚ) (fun a => ?_) b
    change d (D.val (p.ψ a)).val = 0
    rw [hv, d.map_algebraMap]
  let := D.val.toAlgebra
  have : IsFractionRing D.A F := frac
  intro a
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective D.A a
  change IsAlgebraic K ((D.val x).val / (D.val y).val)
  exact mem_algebraicClosure_iff.mp ((algebraicClosure K ℂ).div_mem
    (mem_algebraicClosure_iff.mpr (alg x)) (mem_algebraicClosure_iff.mpr (alg y)))

/-- Apply this after `joint_tests` at its returned desk. Only the
composite scalar pass and the specified level mark are used. -/
theorem level_after (q : Pass J H) (hq : q.ψ.Etale) (v : H.A →+* K)
    (z : J.Mark) (hz : ∀ a, J.loc z (q.ψ a) = algebraMap K ℂ (v a))
    (frac : letI := D.val.toAlgebra; IsFractionRing D.A F)
    (g : Pass D J) (hg : g.Principal)
    (read : ∀ a, (D.val (g.ψ a)).val = J.loc z a) :
    ∀ a : F, IsAlgebraic K a.val :=
  level_algebraic (q.comp g) (RingHom.Etale.stableUnderComposition _ _ hq hg.etale) v
    (fun a => (read (q.ψ a)).trans (hz a)) frac

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
