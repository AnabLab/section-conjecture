import Mathlib.Topology.Algebra.OpenSubgroup
import SectionConjecture.Standard.CoinducedCoordinates
import SectionConjecture.Standard.CoinducedRetract
import SectionConjecture.Standard.PermutationModule

/-!
# Shapiro's lemma for coinduced representations of an open subgroup

Let `U` be an open subgroup of a profinite group `G` and `W` a topological representation of
`U`. The coinduced representation `Coind_U^G W` is the module of continuous maps `f : G → W`
with `f (u g) = u • f g`, with `G` acting by right translation. A representation `Y` of `G`
with a `U`-map `π : Y → W` is coinduced from `W` when `y ↦ (g ↦ π (g • y))` is an isomorphism
`Y ≅ Coind_U^G W`. Since `U` is open, evaluation at representatives `t j` of the right cosets
`U t j` identifies `Coind_U^G W` with `∏_j W`. So `Y` is coinduced exactly when
`y ↦ (π (t j • y))_j` is an isomorphism of topological modules.

Shapiro's lemma says that restriction to `U` followed by `π` is then an isomorphism
`Hⁿ(G, Y) ≅ Hⁿ(U, W)`. We state it for a finite direct sum of such representations, which is
the form used for the orbit decomposition in draft §5, Lemma 5.2 (`lem:approx`,
splitglobal.tex l.209–216).
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory

open OrbitShapiro (onH onH_apply onH_comp onH_id) in
open TauCeti.ContinuousCohomology (coeffMap_id continuousCohomologyFunctor map_comp_coeffMap) in
/-- **Standard result.** Shapiro's lemma for a finite sum of coinduced representations of an
open subgroup. Let `U` be an open subgroup of a profinite group `G`, with representatives `t j`
of its right cosets. Let `π k : Y → W k` be maps of `U`-representations such that
`y ↦ (π k (t j • y))_{k,j}` is an isomorphism of topological modules, so that `Y` is the
direct sum of the coinduced representations `Coind_U^G (W k)`. Then restriction to `U`
followed by the maps `π k` is an isomorphism `Hⁿ(G, Y) ≅ ∏_k Hⁿ(U, W k)` of continuous
cohomology.

This is Shapiro's lemma, J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*,
2nd ed., Springer, 2008, Proposition 1.6.4, together with the additivity of cohomology in finite
direct sums. For continuous cochains with topological coefficients see J. Tate, *Relations
between K₂ and Galois cohomology*, Invent. Math. 36 (1976), §2: the Frobenius reciprocity
isomorphism of cochains holds for any topological module, and since `G/U` is finite and
discrete, restriction to `U` followed by `π` is a quasi-isomorphism of continuous cochains.

For the orbit decomposition in draft Lemma 5.2 (`lem:approx`, splitglobal.tex lines 209–216),
the coset projections exhibit `Y` as a retract of the functions on `G ⧸ U` with values in `Y`.
By `OrbitShapiro.sh_surjective_and_proj`, evaluation at the identity coset gives a Shapiro
isomorphism for these functions. Naturality identifies the retract on the subgroup side
with the sum of the fibres split off by the maps `π k`. -/
theorem bijective_map_pi_of_coinduced {R : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (U : Subgroup G) (hU : IsOpen (U : Set G)) {κ ι : Type} [Finite κ] [Finite ι]
    (t : ι → G) (ht : ∀ g : G, ∃! j, g * (t j)⁻¹ ∈ U)
    (Y : TopRep.{0} R G) (W : κ → TopRep.{0} R U)
    (π : ∀ k, TopRep.res (permRep.subtypeHom U : U →* G) Y ⟶ W k)
    (e : Y.V ≃L[R] ((k : κ) → ι → (W k).V))
    (he : ∀ y k j, e y k j = (π k).hom (Y.ρ (t j) y)) (n : ℕ) :
    Function.Bijective fun x : continuousCohomology n Y ↦
      fun k ↦ ContinuousCohomology.map (permRep.subtypeHom U) (π k) n x := by
  classical
  let := Fintype.ofFinite κ
  have : Finite (G ⧸ U) := U.quotient_finite_of_isOpen hU
  let := Fintype.ofFinite (G ⧸ U)
  obtain ⟨P, s, hP, hdiag, hoff, ho, hπP, hsum⟩ :=
    Coinduced.exists_projections U hU t ht Y W π e he
  obtain ⟨Z, q, p, v, hqp, hvq, hp, hbij⟩ :=
    Coinduced.exists_retract U hU Y P hP hsum n
  let r := permRep.subtypeHom U
  constructor
  · refine (injective_iff_map_eq_zero (LinearMap.pi fun k ↦
      (ContinuousCohomology.map r (π k) n).hom.toLinearMap)).mpr fun x hx ↦ ?_
    let res := ContinuousCohomology.map (X := Y) r (𝟙 _) n
    have hπ (k : κ) : onH (π k) n (res x) = 0 := by
      have h := map_comp_coeffMap r (𝟙 _) (π k) (𝟙 Y) (π k) rfl n
      rw [coeffMap_id, Category.id_comp] at h
      exact (ConcreteCategory.congr_hom h x).trans (congrFun hx k)
    -- Evaluation after inclusion retains just the fibres over the identity coset.
    have hqv : (TopRep.resFunctor r.toMonoidHom).map q ≫ v = 𝟙 _ ≫ (∑ k, π k ≫ s k) := by
      rw [Category.id_comp]
      exact Shapiro.hom_ext' fun y ↦ (hvq y).trans (ho y)
    have hqx : onH q n x = 0 := by
      apply hbij.1
      rw [map_zero]
      calc
        _ = onH (∑ k, π k ≫ s k) n (res x) :=
          (ConcreteCategory.congr_hom (map_comp_coeffMap r (𝟙 _) v q _ hqv n) x).symm
        _ = 0 := by
          rw [onH_apply, ContinuousCohomology.coeffMap_finset_sum_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [← onH_apply, onH_comp, hπ, map_zero]
    rw [← onH_id n x, ← hqp, onH_comp, hqx, map_zero]
  · intro a
    -- Lift the sum of the sections by Shapiro, then retract to Y.
    obtain ⟨z, hz⟩ := hbij.2 (∑ l, onH (s l) n (a l))
    refine ⟨onH p n z, funext fun k ↦ ?_⟩
    have hpπ : (TopRep.resFunctor r.toMonoidHom).map p ≫ π k = v ≫ π k :=
      Shapiro.hom_ext' (hp (W k) (π k) (hπP k))
    calc
      _ = onH (π k) n (ContinuousCohomology.map r v n z) :=
        (ConcreteCategory.congr_hom (map_comp_coeffMap r v (π k) p (π k) hpπ n) z).symm
      _ = a k := by
        rw [hz, map_sum, Finset.sum_eq_single k]
        · rw [← onH_comp, hdiag, onH_id]
        · intro l _ hl
          rw [← onH_comp, hoff l k hl]
          change (continuousCohomologyFunctor R U n).map (0 : W l ⟶ W k) (a l) = 0
          rw [Functor.map_zero]
          rfl
        · simp

end SectionConjecture.Standard
