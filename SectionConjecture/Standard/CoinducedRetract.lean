import SectionConjecture.Standard.OrbitShapiro

/-!
# A retract of the representation on coset functions

For the orbit decomposition in draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex
lines 209–216), embed the coefficients `Y` into functions on `G ⧸ U` with values in
`Y`. The fibre of this larger representation carries an action of all of `G`, so
the Shapiro map for it is given by `OrbitShapiro`.
-/

noncomputable section

open CategoryTheory
open scoped Classical

namespace SectionConjecture.Standard.Coinduced

variable {R : Type} [CommRing R] [TopologicalSpace R] {G : Type} [Group G]

/-- The diagonal action on coset functions for draft Lemma 5.2 (`lem:approx`). -/
private def cosetAction (U : Subgroup G) (Y : TopRep.{0} R G) :
    G →* ((G ⧸ U → Y.V) →L[R] (G ⧸ U → Y.V)) where
  toFun g := ContinuousLinearMap.pi fun c ↦ (Y.ρ g).comp (.proj (g⁻¹ • c))
  map_one' := by
    ext z c
    simp
  map_mul' g h := by
    ext z c
    simp [mul_smul]

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

open OrbitShapiro in
/-- On a single orbit in draft Lemma 5.2 (`lem:approx`), evaluation at the marked
point induces an isomorphism on cohomology of its open stabilizer. -/
private theorem exists_eval {I : Type} [MulAction G I] [MulAction.IsPretransitive G I]
    [Finite I] {Y Z : TopRep.{0} R G} (d : Coordinates G I Y Z) (i : I)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) (hi : MulAction.stabilizer G i = H) (n : ℕ) :
    ∃ v : TopRep.res (permRep.subtypeHom H : H →* G) Z ⟶
        TopRep.res (permRep.subtypeHom H : H →* G) Y,
      (∀ z, v.hom z = d.e z i) ∧
      Function.Bijective (ContinuousCohomology.map (permRep.subtypeHom H) v n) := by
  subst H
  have hp : proj d i = 𝟙 Z := by
    refine Shapiro.hom_ext' fun z ↦ d.e.injective ?_
    funext j
    change d.e ((proj d i).hom z) j = d.e z j
    simp [MulAction.orbit_eq_univ]
  obtain ⟨hsurj, hker⟩ := sh_surjective_and_proj d i hH n
  refine ⟨eval d i, fun _ ↦ rfl, ?_, hsurj⟩
  refine (injective_iff_map_eq_zero (sh d i n).hom.toLinearMap).mpr fun x hx ↦ ?_
  have h := hker x hx
  rwa [hp, onH_id] at h

/-- The coefficient retract for draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex
lines 209–216). Evaluation after inclusion gives the projection at the identity
coset. After any map supported there, retraction agrees with evaluation. -/
theorem exists_retract [IsTopologicalRing R]
    (U : Subgroup G) (hU : IsOpen (U : Set G)) [Fintype (G ⧸ U)]
    (Y : TopRep.{0} R G) (P : (G ⧸ U) → Y.V →L[R] Y.V)
    (hP : ∀ (g : G) c y, P (g • c) (Y.ρ g y) = Y.ρ g (P c y))
    (hsum : ∀ y, ∑ c, P c (P c y) = y) (n : ℕ) :
    ∃ (Z : TopRep.{0} R G) (q : Y ⟶ Z) (p : Z ⟶ Y)
      (v : TopRep.res (permRep.subtypeHom U : U →* G) Z ⟶
        TopRep.res (permRep.subtypeHom U : U →* G) Y),
      q ≫ p = 𝟙 _ ∧
      (∀ y, v.hom (q.hom y) = P ((1 : G) : G ⧸ U) y) ∧
      (∀ (W : TopRep.{0} R U) (π : TopRep.res (permRep.subtypeHom U : U →* G) Y ⟶ W),
        (∀ c y, π.hom (P c y) = if c = ((1 : G) : G ⧸ U) then π.hom y else 0) →
        ∀ z, π.hom (p.hom z) = π.hom (v.hom z)) ∧
      Function.Bijective (ContinuousCohomology.map (permRep.subtypeHom U) v n) := by
  let Z := TopRep.of (ContRepresentation.ofMonoidHom (cosetAction U Y))
  let d : OrbitShapiro.Coordinates G (G ⧸ U) Y Z :=
    { e := ContinuousLinearEquiv.refl R _
      comm := fun g c z ↦ by
        change Y.ρ g (z (g⁻¹ • g • c)) = Y.ρ g (z c)
        rw [inv_smul_smul] }
  obtain ⟨v, hv, hbij⟩ := exists_eval d ((1 : G) : G ⧸ U) U hU
    (MulAction.stabilizer_quotient U) n
  let q : Y ⟶ Z := TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi P
      isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun y ↦ funext fun c ↦ by
        change P c (Y.ρ g y) = Y.ρ g (P (g⁻¹ • c) y)
        simpa only [smul_inv_smul] using hP g (g⁻¹ • c) y }
  let L : (G ⧸ U → Y.V) →L[R] Y.V := ∑ c, (P c).comp (.proj c)
  have hL (z : G ⧸ U → Y.V) : L z = ∑ c, P c (z c) := by
    simp only [L, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  let p : Z ⟶ Y := TopRep.ofHom
    { toContinuousLinearMap := L
      isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun z ↦ by
        change L (Z.ρ g z) = Y.ρ g (L z)
        rw [hL, hL, map_sum]
        symm
        refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun c ↦ ?_
        change Y.ρ g (P c (z c)) = P (g • c) (Y.ρ g (z (g⁻¹ • g • c)))
        rw [inv_smul_smul, hP] }
  refine ⟨Z, q, p, v, ?_, ?_, ?_, hbij⟩
  · refine Shapiro.hom_ext' fun y ↦ ?_
    change L (fun c ↦ P c y) = y
    rw [hL]
    exact hsum y
  · intro y
    rw [hv]
    rfl
  · intro W π hπ z
    rw [hv]
    change π.hom (L z) = π.hom (z ((1 : G) : G ⧸ U))
    rw [hL, map_sum]
    simp [hπ]

end SectionConjecture.Standard.Coinduced
