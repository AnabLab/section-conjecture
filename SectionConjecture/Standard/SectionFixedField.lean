import SectionConjecture.PartI.PointSection

/-!
# Absolute Galois restriction for the fixed field of a birational section
-/

namespace SectionConjecture.Standard

open IntermediateField

variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]

/-- Restriction to the constants identifies the absolute Galois group of the fixed
field of a continuous birational section with the absolute Galois group of `k`.
This is the fixed-field construction in Koenigsmann, arXiv:math/0305226v1,
Fact 2.2 and Proposition 2.4(2). -/
theorem birationalSection_restrict_bijective
    (t : GK k F →ₜ* Gal(Ω F / F)) (ht : ∀ g, res k F (t g) = g)
    (E : IntermediateField F (Ω F)) (hE : E = fixedField t.toMonoidHom.range) :
    Function.Bijective ((res k F).comp
      (AlgEquiv.restrictScalarsHom F : Gal(Ω F / E) →* Gal(Ω F / F))) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let : T2Space Gal(Ω F / F) := krullTopology_t2
  have hclosed : IsClosed (t.toMonoidHom.range : Set Gal(Ω F / F)) :=
    (isCompact_range t.continuous).isClosed
  have hfix : E.fixingSubgroup = t.toMonoidHom.range := by
    rw [hE]
    exact InfiniteGalois.fixingSubgroup_fixedField ⟨_, hclosed⟩
  have hinj : Function.Injective t := Function.LeftInverse.injective ht
  let e : GK k F ≃* Gal(Ω F / E) :=
    (MonoidHom.ofInjective (f := t.toMonoidHom) hinj).trans
      ((MulEquiv.subgroupCongr hfix.symm).trans E.fixingSubgroupEquiv)
  let r := (res k F).comp (AlgEquiv.restrictScalarsHom F : Gal(Ω F / E) →* Gal(Ω F / F))
  have he (g : GK k F) : r (e g) = g := ht g
  have hr : (r : Gal(Ω F / E) → GK k F) = e.symm := by
    funext σ
    simpa only [e.apply_symm_apply] using he (e.symm σ)
  change Function.Bijective r
  rw [hr]
  exact e.symm.bijective

/-- Adjoining the geometric constants to the fixed field of a continuous birational
section generates the chosen algebraic closure. This is the compositum property
used with Koenigsmann, arXiv:math/0305226v1, Fact 2.2. -/
theorem birationalSection_adjoin_constants
    (t : GK k F →ₜ* Gal(Ω F / F)) (ht : ∀ g, res k F (t g) = g)
    (E : IntermediateField F (Ω F)) (hE : E = fixedField t.toMonoidHom.range) :
    IntermediateField.adjoin E (Kbar k F : Set (Ω F)) = ⊤ := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let C := IntermediateField.adjoin E (Kbar k F : Set (Ω F))
  have hfix : C.fixingSubgroup = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro σ hσ
    rw [Subgroup.mem_bot]
    apply (birationalSection_restrict_bijective t ht E hE).injective
    rw [map_one]
    apply AlgEquiv.ext
    intro c
    apply Subtype.ext
    exact (res_apply_coe k F (σ.restrictScalars F) c).trans
      ((mem_fixingSubgroup_iff C σ).mp hσ c
        (subset_adjoin E (Kbar k F : Set (Ω F)) c.property))
  have hC : C = ⊤ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup C, hfix, fixedField_bot]
  exact hC

end SectionConjecture.Standard
