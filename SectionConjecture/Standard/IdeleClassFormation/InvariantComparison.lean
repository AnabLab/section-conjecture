import SectionConjecture.Standard.IdeleClassFormation.GroupEquivalence
import SectionConjecture.Standard.IdeleClassFormation.ClosureComparison
import SectionConjecture.Standard.IdeleClassFormation.SourceFormation

/-!
# Transporting the S-idèle class invariant to an algebraic closure

First restrict along the Galois group isomorphism, then change coefficients
by the comparison of idèle classes. The resulting invariant has the same
value on an idèle as the original invariant on its image.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory Abelian Limits PartI DiscreteMod

section Transport

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B C D : DiscreteMod G}

private theorem postcomp_inv (i : A ≅ B) (n : ℕ) (x : Ext (trivialZ G) A n) :
    (x.comp (Ext.mk₀ i.hom) (add_zero n)).comp (Ext.mk₀ i.inv) (add_zero n) = x := by
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, i.hom_inv_id, Ext.comp_mk₀_id]

private theorem bijective_cohSubMap_inv (i : A ≅ B) (U : Subgroup G) (n : ℕ) :
    Function.Bijective (cohSubMap U i.inv n) := by
  let j := (DiscreteMod.res (subgroupIncl U)).mapIso i
  exact ⟨(show Function.LeftInverse (cohSubMap U i.hom n) (cohSubMap U i.inv n) from
    postcomp_inv j.symm n).injective,
    (show Function.RightInverse (cohSubMap U i.hom n) (cohSubMap U i.inv n) from
      postcomp_inv j n).surjective⟩

private theorem invTop_square (f : A ⟶ B) (g : C ⟶ D) (i : A ≅ C) (j : B ≅ D)
    (h : f ≫ j.hom = i.hom ≫ g)
    (inv : ∀ U : Subgroup G, cohSub U D 2 →+ AddCircle (1 : ℚ))
    (x : Ext (trivialZ G) A 2) :
    invTop (transportInvariant j.inv inv) (x.comp (Ext.mk₀ f) (add_zero 2)) =
      invTop inv ((x.comp (Ext.mk₀ i.hom) (add_zero 2)).comp (Ext.mk₀ g) (add_zero 2)) := by
  have he : f = (i.hom ≫ g) ≫ j.inv := by rw [← h, Category.assoc, j.hom_inv_id, Category.comp_id]
  rw [he, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    invTop_transportInvariant j.inv inv (bijective_cohSubMap_inv j ⊤ 2),
    ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero]

end Transport

variable {K B : Type} [Field K] [NumberField K] [Field B] [CharZero B] [Algebra K B]
  [IsAlgClosure K B] (e : SeparableClosure K ≃ₐ[K] B) (S : Finset ℕ)

local notation "G" => GalS K B S
local notation "H" => GalS K (SeparableClosure K) S
local notation "φ" => (galSEquiv e S : H →ₜ* G)
local notation "C" => ideleClassesS K B S
local notation "J" => idelesS K B S
local notation "J₀" => idelesS K (SeparableClosure K) S

/-- The S-idèle class invariant transported to the chosen closure. -/
def closureInvariant (U : Subgroup G) : cohSub U C 2 →+ AddCircle (1 : ℚ) :=
  changeGroupInvariant (galSEquiv e S) C
    (transportInvariant (ideleClassesSChangeIso e S).inv (ideleClassesSInvariant K S)) U

/-- This is a p-class formation for every prime of S. -/
theorem isPClassFormation_closureInvariant {p : ℕ} (hpS : p ∈ S) (hp : p.Prime) :
    IsPClassFormation p C (closureInvariant e S) :=
  isPClassFormation_changeGroup (galSEquiv e S) C _
    (isPClassFormation_transport (ideleClassesSChangeIso e S).inv _
      (isPClassFormation_ideleClassesS K S hpS hp)
      (fun U _ ↦ bijective_cohSubMap_inv _ U 1) (fun U _ ↦ bijective_cohSubMap_inv _ U 2))

/-- Restrict and change the coefficients on idèle cohomology. -/
def idelesExtChange : Ext (trivialZ G) J 2 →+ Ext (trivialZ H) J₀ 2 :=
  ((Ext.mk₀ (idelesSChangeIso e S).hom).postcomp (trivialZ H) (add_zero 2)).comp
    (resExt φ J 2)

/-- On the image of the idèles, the transported invariant has the original value. -/
theorem invTop_closureInvariant (t : Ext (trivialZ G) J 2) :
    invTop (closureInvariant e S)
      (t.comp (Ext.mk₀ (cokernel.π (unitsToIdelesS K B S))) (add_zero 2)) =
      invTop (ideleClassesSInvariant K S) ((idelesExtChange e S t).comp
        (Ext.mk₀ (cokernel.π (unitsToIdelesS K (SeparableClosure K) S))) (add_zero 2)) := by
  let u := transportInvariant (ideleClassesSChangeIso e S).inv (ideleClassesSInvariant K S)
  refine (invTop_changeGroupInvariant (galSEquiv e S) C u _).trans ?_
  refine (congrArg (invTop u)
    (resExt_comp_mk₀ φ (cokernel.π (unitsToIdelesS K B S)) 2 t)).trans ?_
  exact invTop_square _ _ _ _ (ideleClassesSChangeIso_mk e S) (ideleClassesSInvariant K S)
    (resExt φ J 2 t)

end SectionConjecture.Standard
