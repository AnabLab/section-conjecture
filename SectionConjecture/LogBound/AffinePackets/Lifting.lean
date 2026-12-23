import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Extending specializations outside one exceptional set

Chevalley's theorem and the Nullstellensatz allow one to lift every
specialization of the unmarked graph after imposing a single open
condition. The target may contain all conjugate markings at once.
-/

open PrimeSpectrum TensorProduct Topology

namespace SectionConjecture.LogBound.AffinePackets

noncomputable section

variable {R S F : Type} [CommRing R] [CommRing S] [Algebra R S] [Field F] [IsAlgClosed F]

private theorem rational_point (k B : Type) [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [Nontrivial B] [Algebra k F] :
    Nonempty (B →ₐ[k] F) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  exact ⟨(IsAlgClosed.lift : B ⧸ m →ₐ[k] F).comp (Ideal.Quotient.mkₐ k m)⟩

/-- Any field-valued point in the image on prime spectra lifts if
the target field is algebraically closed. -/
theorem lift_of_image [Algebra.FiniteType R S] (f : R →+* F)
    (h : (⟨RingHom.ker f, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
      Set.range (comap (algebraMap R S))) :
    ∃ g : S →+* F, g.comp (algebraMap R S) = f := by
  let I := RingHom.ker f
  have : I.IsPrime := RingHom.ker_isPrime _
  have hu : I.primeCompl ≤ (IsUnit.submonoid F).comap f := by
    intro r hr
    exact isUnit_iff_ne_zero.mpr hr
  let e := Ideal.ResidueField.lift I f le_rfl hu
  let : Algebra I.ResidueField F := e.toAlgebra
  have : Nontrivial (I.ResidueField ⊗[R] S) :=
    (nontrivial_iff_mem_rangeComap ⟨I, inferInstance⟩).mpr h
  obtain ⟨b⟩ := rational_point (F := F) I.ResidueField (I.ResidueField ⊗[R] S)
  refine ⟨b.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom, ?_⟩
  rw [RingHom.comp_assoc, ← Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap]
  ext r
  exact (b.commutes _).trans (Ideal.ResidueField.lift_algebraMap I f le_rfl hu r)

variable [IsDomain R]

private def origin (R : Type) [CommRing R] [IsDomain R] : PrimeSpectrum R :=
  ⟨⊥, inferInstance⟩

private theorem basic {U : Set (PrimeSpectrum R)} (hU : IsConstructible U)
    (hm : origin R ∈ U) : ∃ a : R, a ≠ 0 ∧ ↑(basicOpen a) ⊆ U := by
  induction U, hU using IsConstructible.induction_of_isTopologicalBasis
      (fun a : R => (basicOpen a : Set (PrimeSpectrum R))) isTopologicalBasis_basic_opens
      isCompact_basicOpen with
  | sdiff a s _ =>
    refine ⟨a, ?_, fun q hq => ⟨hq, ?_⟩⟩
    · exact fun ha => hm.1 (show a ∈ (origin R).asIdeal from Ideal.mem_bot.mpr ha)
    · intro hu
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hu
      obtain ⟨hb', hq'⟩ := Set.mem_iUnion.mp hb
      exact hm.2 (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb', fun hzero =>
        hq' (show b ∈ q.asIdeal from (bot_le : (⊥ : Ideal R) ≤ q.asIdeal) hzero)⟩⟩)
  | union s _ t _ ih jh =>
    rcases hm with hs | ht
    · obtain ⟨a, ha, h⟩ := ih hs
      exact ⟨a, ha, h.trans Set.subset_union_left⟩
    · obtain ⟨a, ha, h⟩ := jh ht
      exact ⟨a, ha, h.trans Set.subset_union_right⟩

/-- Lift simultaneously over a principal open. The exceptional
element is independent of the algebraically closed target. -/
theorem extend_open [IsNoetherianRing R] [IsDomain S] [Algebra.FiniteType R S]
    (hinj : Function.Injective (algebraMap R S)) :
    ∃ a : R, a ≠ 0 ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (f : R →+* K),
      f a ≠ 0 → ∃ g : S →+* K, g.comp (algebraMap R S) = f := by
  have hfp : (algebraMap R S).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp
      inferInstance)
  have hm : origin R ∈ Set.range (comap (algebraMap R S)) := by
    refine ⟨origin S, PrimeSpectrum.ext ?_⟩
    exact (RingHom.injective_iff_ker_eq_bot (algebraMap R S)).mp hinj
  obtain ⟨a, ha, hu⟩ := basic (isConstructible_range_comap hfp) hm
  exact ⟨a, ha, fun _ _ _ f hf => lift_of_image f (hu hf)⟩

end
end SectionConjecture.LogBound.AffinePackets
