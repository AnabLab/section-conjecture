import OAI.NumberTheory.Transcendence.Exponential.Probe.Primes
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import OAI.NumberTheory.Transcendence.Shared.PadicSpread
import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Weights
import SectionConjecture.Standard.CommutantBaseChange

/-!
# Restricting local Frobenius elements to the absolute Galois group
-/

namespace SectionConjecture.Standard

open Filter OAI.NumberTheory.Transcendence
open LogBound.FixedField Arith.Local PeriodRelations.EffectivePlaces
open TauCeti

/-- Arbitrarily large rational primes where the chosen number field embeds into ℚ_p. -/
theorem frequently_padic_embed (F : Type) [Field F] [NumberField F] :
    ∃ᶠ p : Nat.Primes in cofinite, Nonempty (F →+* ℚ_[p]) := by
  let j : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have : NumberField j.fieldRange :=
    NumberField.of_ringEquiv _ _ j.equivFieldRange.toRingEquiv
  have hw := Exponential.Probe.Windows.assemblyStep j.fieldRange 0
  apply frequently_cofinite_iff_infinite.mpr
  intro hfin
  obtain ⟨b, hb⟩ := (hfin.image fun p : Nat.Primes ↦ Real.log p.val).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt b
  obtain ⟨s, ⟨S, hS, good⟩, hs⟩ := (hw.and_eventually (eventually_ge_atTop n)).exists
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by simpa using hS)
  obtain ⟨f⟩ := (good p hp).2
  exact hn.not_ge ((Nat.cast_le.mpr hs).trans
    ((good p hp).1.1.trans (hb ⟨p, ⟨f.comp j.equivFieldRange.toRingEquiv.toRingHom⟩, rfl⟩)))

variable {F : Type} [Field F] [NumberField F] (A : SAV.AbVar F)
    (ℓ : ℕ) [Fact ℓ.Prime]

/-- Purity of an element of the Galois action on a rational Tate module. -/
def TatePure (K : Type) [Field K] [Algebra F K] [IsAlgClosed K] (p : ℕ) (g : Gal(K/F)) : Prop :=
  ∀ [Module.Finite ℚ_[ℓ] (V A K ℓ)], PurePoly p (-1) (linear A K ℓ (A.map g.toAlgHom)).charpoly

/-- Purity descends along an equivariant embedding of algebraically closed fields. -/
theorem tatePure_of_emb {K : Type} [Field K] [Algebra F K] [IsAlgClosed K]
    (j : AlgebraicClosure F →ₐ[F] K) (σ : Gal(AlgebraicClosure F / F)) (g : Gal(K/F))
    (h : ∀ x, j (σ x) = g (j x)) {p : ℕ} (hg : TatePure A ℓ K p g) :
    TatePure A ℓ (AlgebraicClosure F) p σ := by
  intro _
  obtain ⟨d,hd⟩ := AV.tate_card A K ℓ
  have := TateModule.finite_of_natCard hd
  have he := tateEquiv_conj A ℓ j (A.map σ.toAlgHom) (A.map g.toAlgHom) (by
    intro x
    change A.map j (A.map σ.toAlgHom x) = A.map g.toAlgHom (A.map j x)
    rw [← A.map_comp, ← A.map_comp]
    exact congrArg (fun t => A.map t x) (AlgHom.ext h))
  unfold TatePure at hg
  have hpoly := @hg inferInstance
  rw [← he] at hpoly
  exact (LinearEquiv.charpoly_conj (tateEquivOfAlgClosed A ℓ j) _ ) ▸ hpoly

/-- Restrict an action over an algebraically closed overfield, keeping track of
the finite subfield that forces membership of the restriction in the chosen subgroup. -/
theorem exists_tatePure_in_subgroup {K : Type} [Field K] [Algebra F K] [IsAlgClosed K]
    (H : OpenSubgroup (Gal(AlgebraicClosure F / F)))
    [Algebra (IntermediateField.fixedField H.toSubgroup) K]
    [IsScalarTower F (IntermediateField.fixedField H.toSubgroup) K]
    {p : ℕ} (g : Gal(K/F))
    (h : ∀ x, g (algebraMap (IntermediateField.fixedField H.toSubgroup) K x) =
      algebraMap (IntermediateField.fixedField H.toSubgroup) K x)
    (hg : TatePure A ℓ K p g) :
    ∃ γ : H, TatePure A ℓ (AlgebraicClosure F) p γ.val := by
  let E := IntermediateField.fixedField H.toSubgroup
  let L := AlgebraicClosure F
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.tower_top (K := F) _
  let j : L →ₐ[E] K := IsAlgClosed.lift
  let i := j.restrictScalars F
  let : Algebra L K := i.toAlgebra
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  let σ : Gal(L/F) := AlgEquiv.restrictNormalHom L g
  have hs (x) : i (σ x) = g (i x) := AlgEquiv.restrictNormal_commutes g L x
  have hσ : σ ∈ H.toSubgroup := by
    rw [← show E.fixingSubgroup = H.toSubgroup from
      InfiniteGalois.fixingSubgroup_fixedField ⟨H.toSubgroup, H.isClosed⟩]
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply i.injective
    change i (σ x) = i x
    rw [hs]
    change g (j (algebraMap E L (⟨x,hx⟩ : E))) = j (algebraMap E L (⟨x,hx⟩ : E))
    rw [j.commutes, h]
  exact ⟨⟨σ,hσ⟩, tatePure_of_emb A ℓ i σ g hs hg⟩


/-- Work at places of residue degree one that split the auxiliary field. -/
def LocalTatePure (p : ℕ) [Fact p.Prime] (u : F →+* ℚ_[p]) : Prop :=
  let K := Qpbar p
  letI : Algebra F K := ((algebraMap ℚ_[p] K).comp u).toAlgebra
  ∃ g : Gal(K/F), (∀ x, g (algebraMap ℚ_[p] K x) = algebraMap ℚ_[p] K x) ∧ TatePure A ℓ K p g

/-- Every open subgroup contains elements acting with weight minus one at infinitely many primes. -/
theorem frequently_tatePure_in_subgroup (H : OpenSubgroup (Gal(AlgebraicClosure F / F)))
    (h : ∀ᶠ p : Nat.Primes in cofinite, ∀ u : F →+* ℚ_[p], LocalTatePure A ℓ p u) :
    ∃ᶠ p : Nat.Primes in cofinite, ∃ γ : H, TatePure A ℓ (AlgebraicClosure F) p γ.val := by
  let E := IntermediateField.fixedField H.toSubgroup
  have hE : E.fixingSubgroup = H.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H.toSubgroup, H.isClosed⟩
  have : FiniteDimensional F E := (InfiniteGalois.isOpen_iff_finite E).mp (by
    rw [hE]
    exact H.isOpen)
  have : NumberField E := NumberField.of_module_finite F E
  refine ((frequently_padic_embed E).and_eventually h).mono ?_
  rintro p ⟨⟨j⟩,hp⟩
  let K := Qpbar p.val
  let u := j.comp (algebraMap F E)
  let : Algebra F K := ((algebraMap ℚ_[p.val] K).comp u).toAlgebra
  let : Algebra E K := ((algebraMap ℚ_[p.val] K).comp j).toAlgebra
  have : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨g, hg, hpure⟩ := hp u
  exact exists_tatePure_in_subgroup A ℓ H g (fun x => hg (j x)) hpure

end SectionConjecture.Standard
