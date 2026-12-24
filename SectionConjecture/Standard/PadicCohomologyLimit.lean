import SectionConjecture.Standard.CochainLimits
import SectionConjecture.Standard.PadicReduction
import SectionConjecture.Standard.PrimePowerTransitions

/-!
# Integral degree-two cohomology from finite coefficients

For the trace and the action in draft §5, `splitglobal.tex` lines 124–159, the orders of
the finite degree-two groups ensure surjectivity of the degree-one transitions. This lets
us use compatible primitives to detect vanishing of an integral class.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory ContRepresentation TauCeti.ContCohomology
open TauCeti.ContinuousCohomology (coeffMap coeffMap_comp)

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- Joint detection and lifting of compatible systems at the finite coefficient levels. -/
structure IsCohomologyLimit {X : TopRep.{0} ℤ_[p] G} {Y : ℕ → TopRep.{0} ℤ G}
    (π : ∀ n, TopRep.restrictScalarsInt.obj X ⟶ Y n) (t : ∀ n, Y (n + 1) ⟶ Y n) : Prop where
  compatible : ∀ n (x : continuousCohomology 2 X),
    coeffMap (t n) 2 (reduceCohomology (π (n + 1)) 2 x) = reduceCohomology (π n) 2 x
  joint : Function.Injective (fun x : continuousCohomology 2 X ↦
    fun n ↦ reduceCohomology (π n) 2 x)
  lift : ∀ y : ∀ n, continuousCohomology 2 (Y n),
    (∀ n, coeffMap (t n) 2 (y (n + 1)) = y n) →
      ∃ x : continuousCohomology 2 X, ∀ n, reduceCohomology (π n) 2 x = y n

private theorem isCohomologyLimit_of_surjective {X : TopRep.{0} ℤ_[p] G} {Y : ℕ → TopRep.{0} ℤ G}
    [∀ n, DiscreteTopology (Y n).V]
    (π : ∀ n, TopRep.restrictScalarsInt.obj X ⟶ Y n) (t : ∀ n, Y (n + 1) ⟶ Y n)
    (hπ : ∀ n, π (n + 1) ≫ t n = π n)
    (hinj : Function.Injective (fun x : X.V ↦ fun n ↦ (π n).hom x))
    (hcont : ∀ {T : Type} [TopologicalSpace T] (f : T → X.V),
      (∀ n, Continuous (fun x ↦ (π n).hom (f x))) → Continuous f)
    (hlift : ∀ y : ∀ n, (Y n).V, (∀ n, (t n).hom (y (n + 1)) = y n) →
      ∃ a : X.V, ∀ n, (π n).hom a = y n)
    (hact : ∀ n, Continuous (fun z : G × (Y n).V ↦ (Y n).ρ z.1 z.2))
    (ht : ∀ n, Function.Surjective (t n).hom)
    (hH1 : ∀ n, Function.Surjective (coeffMap (t n) 1)) :
    IsCohomologyLimit π t := by
  obtain ⟨hi, hs⟩ := continuousCohomology_two_of_coefficient_tower π t hπ hinj
    hcont hlift hact ht hH1
  constructor
  · intro n x
    have h : coeffMap (π (n + 1)) 2 ≫ coeffMap (t n) 2 = coeffMap (π n) 2 := by
      rw [← coeffMap_comp, hπ]
    exact ConcreteCategory.congr_hom h ((restrictScalarsIntEquiv X 2).symm x)
  · exact hi.comp (restrictScalarsIntEquiv X 2).symm.injective
  · intro y hy
    obtain ⟨z, hz⟩ := hs y hy
    refine ⟨restrictScalarsIntEquiv X 2 z, fun n ↦ ?_⟩
    change coeffMap (π n) 2 ((restrictScalarsIntEquiv X 2).symm
      (restrictScalarsIntEquiv X 2 z)) = y n
    rw [AddEquiv.symm_apply_apply]
    exact hz n

/-- The order formula for trivial coefficients identifies degree two with its finite levels. -/
theorem isCohomologyLimit_trivial
    (hcard : ∀ n : ℕ, Nat.card (continuousCohomology 2 (trivialRep ℤ (ZMod (p ^ n)) G)) =
      p ^ n) :
    IsCohomologyLimit (trivialReduction G p) (zmodTrivialTransition G p) := by
  refine isCohomologyLimit_of_surjective _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    exact Shapiro.hom_ext' fun x ↦ PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n) x
  · intro a b h
    exact PadicInt.ext_of_toZModPow.mp (fun n ↦ congrFun h n)
  · intro T _ f hf
    exact continuous_padicInt_of_residues f hf
  · intro y hy
    exact exists_padicInt_of_cast_succ y hy
  · intro n
    exact continuous_snd
  · intro n
    exact ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ n))
  · intro n
    exact (zmodTrivialTransition_surjective_one_two p (Fact.out : p.Prime).ne_zero hcard n).1

/-- The same criterion for permutation coefficients on the finite coset space. -/
theorem isCohomologyLimit_perm [T2Space G] [TotallyDisconnectedSpace G] (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (hcard : ∀ n : ℕ, Nat.card (continuousCohomology 2 (permRep ℤ (ZMod (p ^ n)) U)) =
      p ^ n) :
    IsCohomologyLimit (permReduction U p) (zmodPermTransition U p) := by
  let _ := Fintype.ofFinite (G ⧸ U)
  have : ∀ n : ℕ, DiscreteTopology (permRep ℤ (ZMod (p ^ n)) U).V := fun n ↦
    inferInstanceAs (DiscreteTopology (G ⧸ U → ZMod (p ^ n)))
  refine isCohomologyLimit_of_surjective _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    exact Shapiro.hom_ext' fun x ↦ funext fun i ↦
      PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n) (x i)
  · intro a b h
    exact funext fun i ↦ PadicInt.ext_of_toZModPow.mp (fun n ↦ congrFun (congrFun h n) i)
  · intro T _ f hf
    exact continuous_pi fun i ↦ continuous_padicInt_of_residues (fun x ↦ f x i)
      (fun n ↦ (continuous_apply i).comp (hf n))
  · intro y hy
    choose x hx using fun i : G ⧸ U ↦ exists_padicInt_of_cast_succ
      (fun n ↦ y n i) (fun n ↦ congrFun (hy n) i)
    exact ⟨x, fun n ↦ funext fun i ↦ hx i n⟩
  · exact continuous_zmodPerm_action U hU p
  · exact surjective_zmodPermTransition U p
  · exact fun n ↦
      (zmodPermTransition_surjective_one_two U hU p (Fact.out : p.Prime).ne_zero hcard n).1

end SectionConjecture.Standard

namespace SectionConjecture.Standard

open CategoryTheory ContRepresentation
open TauCeti.ContinuousCohomology (coeffMap coeffMap_comp)

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
private theorem zmodPermTransition_sum (U : Subgroup G) [U.FiniteIndex] (p n : ℕ) :
    zmodPermTransition U p n ≫ permRep.sum U =
      permRep.sum U ≫ zmodTrivialTransition G p n := by
  let _ := Fintype.ofFinite (G ⧸ U)
  ext a
  change G ⧸ U → ZMod (p ^ (n + 1)) at a
  change (∑ x : G ⧸ U, ContinuousLinearMap.proj x : (G ⧸ U → ZMod (p ^ n)) →L[ℤ]
      ZMod (p ^ n)) (fun x ↦ ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) _ (a x)) =
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) _ ((∑ x : G ⧸ U, ContinuousLinearMap.proj x :
      (G ⧸ U → ZMod (p ^ (n + 1))) →L[ℤ] ZMod (p ^ (n + 1))) a)
  simp only [sum_apply, ContinuousLinearMap.proj_apply, map_sum]

/-- If the finite traces are bijections and the top cohomology with coefficients
`ℤ/p^n` has order `p^n`, the trace with `ℤ_p` coefficients is a bijection. -/
theorem bijective_sum_two_of_finite (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (hcard : ∀ n : ℕ, Nat.card (continuousCohomology 2 (trivialRep ℤ (ZMod (p ^ n)) G)) =
      p ^ n)
    (ht : ∀ n : ℕ, Function.Bijective
      (coeffMap (permRep.sum (R := ℤ) (A := ZMod (p ^ n)) U) 2)) :
    Function.Bijective (coeffMap (permRep.sum (R := ℤ_[p]) (A := ℤ_[p]) U) 2) := by
  have ha := isCohomologyLimit_trivial hcard
  have hb := isCohomologyLimit_perm (p := p) U hU fun n ↦
    (Nat.card_congr (Equiv.ofBijective _ (ht n))).trans (hcard n)
  constructor
  · intro x y h
    apply hb.joint
    funext n
    apply (ht n).injective
    exact (reduceCohomology_sum U p n 2 x).trans
      ((congrArg (reduceCohomology (trivialReduction G p n) 2) h).trans
        (reduceCohomology_sum U p n 2 y).symm)
  · intro y
    choose z hz using fun n ↦ (ht n).surjective
      (reduceCohomology (trivialReduction G p n) 2 y)
    have hcompat (n : ℕ) : coeffMap (zmodPermTransition U p n) 2 (z (n + 1)) = z n := by
      apply (ht n).injective
      have h := congrArg (fun f ↦ coeffMap f 2) (zmodPermTransition_sum U p n)
      simp only [coeffMap_comp] at h
      have h' := ConcreteCategory.congr_hom h (z (n + 1))
      simp only [CategoryTheory.comp_apply] at h'
      exact h'.trans ((congrArg (coeffMap (zmodTrivialTransition G p n) 2) (hz (n + 1))).trans
        ((ha.compatible n y).trans (hz n).symm))
    obtain ⟨x, hx⟩ := hb.lift z hcompat
    refine ⟨x, ha.joint ?_⟩
    funext n
    exact (reduceCohomology_sum U p n 2 x).symm.trans
      ((congrArg (coeffMap (permRep.sum (R := ℤ) (A := ZMod (p ^ n)) U) 2) (hx n)).trans (hz n))

end SectionConjecture.Standard

end
