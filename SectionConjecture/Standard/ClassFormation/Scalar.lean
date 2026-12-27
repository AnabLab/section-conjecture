import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Graded
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Product

/-!
# Scalar cup products and inflation
-/

namespace SectionConjecture.Standard

open TauCeti

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [Group G]

/-- Scalar multiplication as a pairing from the trivial representation. -/
noncomputable def scalarPairing (Y : TopRep.{u} k G) :
    TopPairing (TopRep.of (ContRepresentation.trivial k G k)) Y Y where
  bil := LinearMap.lsmul k Y.V
  cont := by
    change Continuous (fun x : k × Y.V ↦ x.1 • x.2)
    fun_prop
  equivariant g x y := (map_smul (Y.ρ g) x y).symm

end SectionConjecture.Standard

namespace SectionConjecture.Standard

open CategoryTheory TauCeti

universe u

variable {k G H : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- A class which is a cup product with a fundamental class becomes zero on
inflation if it is killed by `p` and the second cohomology upstairs is `p`-divisible. -/
theorem map_eq_zero_of_scalarCup {X : TopRep.{u} k G} {Y : TopRep.{u} k H}
    (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)
    (m p : ℕ) (b : continuousCohomology 2 X)
    (hb : Function.Bijective (fun a ↦ (scalarPairing X).cup m 2 a b))
    (hdiv : Function.Surjective (fun c : continuousCohomology 2 Y ↦ p • c))
    (x : continuousCohomology (m + 2) X) (hx : p • x = 0) :
    (_root_.ContinuousCohomology.map φ f (m + 2)).hom x = 0 := by
  obtain ⟨a, rfl⟩ := hb.2 x
  have ha : p • a = 0 := by
    apply hb.1
    change (scalarPairing X).cup m 2 (p • a) b = (scalarPairing X).cup m 2 0 b
    rw [map_nsmul, map_zero, LinearMap.smul_apply, LinearMap.zero_apply]
    exact hx
  let h : TopRep.res (φ : H →* G) (TopRep.of (ContRepresentation.trivial k G k)) ⟶
      TopRep.of (ContRepresentation.trivial k H k) := 𝟙 _
  have hf (z : k) (v : X.V) :
      f ((scalarPairing X).bil z v) = (scalarPairing Y).bil (h z) (f v) :=
    map_smul f.hom z v
  change _root_.ContinuousCohomology.map φ f (m + 2) ((scalarPairing X).cup m 2 a b) = 0
  rw [(scalarPairing X).cup_map (scalarPairing Y) φ h f f hf]
  obtain ⟨c, hc⟩ := hdiv (_root_.ContinuousCohomology.map φ f 2 b)
  change p • c = _ at hc
  rw [← hc, map_nsmul]
  let a' := _root_.ContinuousCohomology.map φ h m a
  have ha' : p • a' = 0 := by
    change p • (_root_.ContinuousCohomology.map φ h m).hom a = 0
    rw [← map_nsmul, ha, map_zero]
  have hz := DFunLike.congr_fun (map_nsmul ((scalarPairing Y).cup m 2) p a') c
  rw [ha', map_zero, LinearMap.zero_apply, LinearMap.smul_apply] at hz
  exact hz.symm

end SectionConjecture.Standard

namespace SectionConjecture.Standard

open CategoryTheory MonoidalCategory Rep TauCeti.TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

private theorem map_leftUnitor_bijective (B : Rep k G) (m : ℤ) :
    Function.Bijective ((tateCohomologyFunctor m).map (λ_ B).hom) :=
  ConcreteCategory.bijective_of_isIso ((tateCohomologyFunctor m).mapIso (λ_ B)).hom

set_option maxHeartbeats 400000 in
/-- In Tate's dimension shifting argument (Milne, *Arithmetic Duality Theorems*, I,
Theorem 0.2), cup product with a degree-two class factors through the coefficient map
from the trivial module to the twice-shifted module. A representative invariant of the
shifted class determines this map, and bijectivity of cup product implies bijectivity
of the map on Tate cohomology. -/
theorem exists_invariant_shift_map_bijective (A : Rep k G) (m : ℤ)
    (t : tateCohomology A 2)
    (hTate : Function.Bijective (fun x : tateCohomology (Rep.trivial k G k) m ↦
      cup (Rep.trivial k G k) A m 2 (m + 2) rfl x t)) :
    ∃ (a : (Rep.dimensionShiftUp (Rep.dimensionShiftUp A)).ρ.invariants)
      (f : Rep.trivial k G k ⟶ Rep.dimensionShiftUp (Rep.dimensionShiftUp A)),
      (∀ r : k, f.hom r = r • a.val) ∧ Function.Bijective ((tateCohomologyFunctor m).map f) := by
  let B := Rep.dimensionShiftUp (Rep.dimensionShiftUp A)
  let T := Rep.trivial k G k
  obtain ⟨a, ha⟩ := H0_induction_on
    (C := fun z ↦ ∃ a : B.ρ.invariants, H0π B a = z)
    ((dimensionShiftUpTwoIso A).inv t) fun y ↦ ⟨y, rfl⟩
  have ht : t = (dimensionShiftUpTwoIso A).hom (H0π B a) := by
    rw [ha, Iso.inv_hom_id_apply]
  let g := Rep.tensorInvariant T a
  let d₁ := (tensorDimensionShiftUpIso (Rep.dimensionShiftUp A) T m (m + 1) rfl).hom
  let d₂ := (tensorDimensionShiftUpIso A T (m + 1) (m + 2) (by omega)).hom
  have hcup : (fun x : tateCohomology T m ↦ cup T A m 2 (m + 2) rfl x t) =
      ⇑d₂ ∘ ⇑d₁ ∘ ⇑((tateCohomologyFunctor m).map g) := by
    funext x
    rw [ht, cup_dimensionShiftUpTwoIso_hom, cupH0_H0π]
    rfl
  change Function.Bijective (fun x : tateCohomology T m ↦ cup T A m 2 (m + 2) rfl x t) at hTate
  rw [hcup] at hTate
  have hd₁ : Function.Injective d₁ := (ConcreteCategory.bijective_of_isIso d₁).injective
  have hd₂ : Function.Injective d₂ := (ConcreteCategory.bijective_of_isIso d₂).injective
  have hg : Function.Bijective ((tateCohomologyFunctor m).map g) :=
    (hTate.of_comp_left hd₂).of_comp_left hd₁
  refine ⟨a, g ≫ (λ_ B).hom, fun r ↦ ?_, ?_⟩
  · rfl
  · rw [Functor.map_comp]
    change Function.Bijective (⇑((tateCohomologyFunctor m).map (λ_ B).hom) ∘
      ⇑((tateCohomologyFunctor m).map g))
    exact (map_leftUnitor_bijective B m).comp hg

end SectionConjecture.Standard
