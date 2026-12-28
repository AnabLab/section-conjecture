import SectionConjecture.Phase2.AllHigh.LinearAlgebra
import SectionConjecture.Phase2.HighProjection.Fiber
import SectionConjecture.Standard.GeodesicOptimal
import SectionConjecture.Standard.RationalEndomorphisms

/-!
# Finite directions in fixed parents

`lem:finite-directions` of §3 of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`03-tangent.tex`, lines 317–386). A product direction for which the local fibers of subvarieties
of fixed parents are large may be replaced by one from a finite set which depends only on the
parents. The finite set comes from the theorem of Habegger and Pila on geodesic-optimal
subvarieties (`Standard.finite_geodesicOptimal_directions`).
-/

open SAV CategoryTheory AlgebraicGeometry TopologicalSpace
open SectionConjecture.Standard (IsGeodesicClosure IsGeodesicOptimal)
open SectionConjecture.Phase2.HighProjection (dimN dimN_eq dimN_mono dimN_singleton)

namespace SectionConjecture.Phase2.AllHigh

open AV

variable {k : Type} [Field k] {G : AbVar k}

/-- An abelian subvariety is determined by its underlying set. -/
theorem subvariety_ext {H H' : Subvariety G} (h : H.carrier = H'.carrier) : H = H' := by
  cases H
  cases H'
  cases h
  rfl

open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.SubsetDimensionDrop in
/-- A proper closed subset of an irreducible subset has smaller dimension. -/
theorem dimN_lt_of_subset_ne {S T : Set G.sch.left} (hS : IsClosed S) (hSi : IsIrreducible S)
    (hT : IsIrreducible T) (h : S ⊆ T) (hne : S ≠ T) : dimN S < dimN T := by
  have : IrreducibleSpace T := isIrreducible_iff_irreducibleSpace.mp hT
  have hlt := properClosed_topologicalKrullDim_lt (X := T) (Subtype.val ⁻¹' S)
    (hS.preimage continuous_subtype_val) (fun he => hne (h.antisymm fun x hx =>
      (he.symm ▸ Set.mem_univ (⟨x, hx⟩ : T) : (⟨x, hx⟩ : T) ∈ Subtype.val ⁻¹' S)))
    (dimN T) (dimN_eq hT).ge
  let f : S → (Subtype.val ⁻¹' S : Set T) := fun x => ⟨⟨x.1, h x.2⟩, x.2⟩
  have hf : Topology.IsInducing f :=
    Topology.IsInducing.of_comp (f := f) (g := fun x => (x.1.1 : G.sch.left)) (by fun_prop)
      (by fun_prop) Topology.IsInducing.subtypeVal
  have h1 := hf.topologicalKrullDim_le.trans_lt hlt
  rw [← dimN_eq hSi] at h1
  exact_mod_cast h1

variable [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- The points of a coset. -/
theorem mem_coset_iff (H : Subvariety G) (z p : G.Point k) :
    image p ∈ (shift z).left ⁻¹' H.carrier ↔ p - z ∈ H.points := by
  rw [Set.mem_preimage, shift_image, Subvariety.mem_points]

/-- Every irreducible subset of an abelian variety with a rational point has a geodesic closure:
take a minimal coset which contains it. If two cosets contain it, so does the translate of the
identity component of the intersection of their directions. -/
theorem exists_isGeodesicClosure {Z : Set G.sch.left} (hZ : IsIrreducible Z) {z : G.Point k}
    (hz : image z ∈ Z) : ∃ H : Subvariety G, IsGeodesicClosure Z z H := by
  have : CompactSpace G.sch.left := QuasiCompact.compactSpace_of_compactSpace G.sch.hom
  have : IsNoetherian G.sch.left := { __ := LocallyOfFiniteType.isLocallyNoetherian G.sch.hom }
  let S : Set (Closeds G.sch.left) :=
    {D | ∃ H : Subvariety G, Z ⊆ (shift z).left ⁻¹' H.carrier ∧ D = ⟨H.carrier, H.closed⟩}
  have hS : S.Nonempty := ⟨_, Subvariety.whole G, Set.subset_univ _, rfl⟩
  have hwf : WellFounded ((· < ·) : Closeds G.sch.left → _ → Prop) :=
    (inferInstance : WellFoundedLT (Closeds G.sch.left))
  obtain ⟨H, hZH, hH⟩ := hwf.min_mem S hS
  refine ⟨H, hz, hZH, fun H' hZH' => ?_⟩
  let W := H.carrier ∩ H'.carrier
  have hW : IsClosed W := H.closed.inter H'.closed
  have h₀ : image (0 : G.Point k) ∈ W := ⟨H.zero, H'.zero⟩
  have hsub (a b : G.Point k) (ha : image a ∈ W) (hb : image b ∈ W) : image (a - b) ∈ W :=
    ⟨H.sub a b ha.1 hb.1, H'.sub a b ha.2 hb.2⟩
  let I := identityComponent W hW h₀ hsub
  have hIW : I.carrier ⊆ W := connectedComponentIn_subset _ _
  have hZI : Z ⊆ (shift z).left ⁻¹' I.carrier := by
    rw [← Set.image_subset_iff]
    refine (hZ.isPreirreducible.image _
      (shift z).left.continuous.continuousOn).isPreconnected.subset_connectedComponentIn
        ⟨_, hz, by rw [shift_image, sub_self]⟩ ?_
    rw [Set.image_subset_iff]
    exact fun p hp => ⟨hZH hp, hZH' hp⟩
  have hnot := hwf.not_lt_min S (x := ⟨I.carrier, I.closed⟩) ⟨I, hZI, rfl⟩
  rw [hH] at hnot
  have hHI : H.carrier ⊆ I.carrier := by
    by_contra hne
    exact hnot (lt_of_le_not_ge (fun p hp => (hIW hp).1) hne)
  exact hHI.trans fun p hp => (hIW hp).2

/-- The geodesic closure does not depend on the base point. -/
theorem isGeodesicClosure_rebase {Z : Set G.sch.left} (hZ : IsClosed Z) {z x : G.Point k}
    {H : Subvariety G} (h : IsGeodesicClosure Z z H) (hx : image x ∈ Z) :
    IsGeodesicClosure Z x H := by
  have key {z x : G.Point k} {H : Subvariety G} (hxH : image x ∈ (shift z).left ⁻¹' H.carrier)
      (hsub : Z ⊆ (shift z).left ⁻¹' H.carrier) : Z ⊆ (shift x).left ⁻¹' H.carrier := by
    refine closed_subset_of_points hZ (H.closed.preimage (shift x).left.continuous) fun p hp => ?_
    rw [mem_coset_iff] at hxH ⊢
    have h1 := H.points.sub_mem ((mem_coset_iff H z p).mp (hsub hp)) hxH
    rwa [sub_sub_sub_cancel_right] at h1
  exact ⟨hx, key (h.subset hx) h.subset, fun H' hH' => h.le H' (key (hH' h.mem) hH')⟩

/-- **Enlargement to a geodesic-optimal subvariety**, in the proof of `lem:finite-directions`
(`03-tangent.tex`, lines 349–366). A closed irreducible `K ⊆ Y` through `x` with geodesic closure
`x + B` lies in a geodesic-optimal `E ⊆ Y` with geodesic closure `x + H` and
`dim H - dim B ≤ dim E - dim K`. Take `E` of maximal dimension among the irreducible closed
subsets of `Y` which contain `K` and have at most its defect. -/
theorem exists_geodesicOptimal {Y K : Set G.sch.left} (hK : IsClosed K) (hKi : IsIrreducible K)
    (hKY : K ⊆ Y) {x : G.Point k} {B : Subvariety G} (hB : IsGeodesicClosure K x B) :
    ∃ (E : Set G.sch.left) (H : Subvariety G), IsGeodesicOptimal Y E ∧ IsGeodesicClosure E x H ∧
      K ⊆ E ∧ dimN H.carrier + dimN K ≤ dimN B.carrier + dimN E := by
  have hirr : IrreducibleSpace G.sch.left :=
    inferInstanceAs (IrreducibleSpace G.toTC.toScheme)
  let S : Set (Set G.sch.left) := {E | IsClosed E ∧ IsIrreducible E ∧ K ⊆ E ∧ E ⊆ Y ∧
    ∃ H : Subvariety G, IsGeodesicClosure E x H ∧
      dimN H.carrier + dimN K ≤ dimN B.carrier + dimN E}
  have hbdd : ∃ N, ∀ n ∈ dimN '' S, n ≤ N := by
    refine ⟨dimN (Set.univ : Set G.sch.left), ?_⟩
    rintro _ ⟨E, hE, rfl⟩
    exact dimN_mono hE.2.1 (IrreducibleSpace.isIrreducible_univ _) (Set.subset_univ _)
  have hne : (dimN '' S).Nonempty := ⟨_, K, ⟨hK, hKi, subset_rfl, hKY, B, hB, le_rfl⟩, rfl⟩
  obtain ⟨E, hE, hmax⟩ := Nat.sSup_mem hne hbdd
  obtain ⟨hEc, hEi, hKE, hEY, H, hH, hle⟩ := hE
  refine ⟨E, H, ⟨hEc, hEi, hEY, fun Z' hZc hZi hEZ hZY hEne z z' H₁ H' h₁ h' => ?_⟩, hH, hKE, hle⟩
  have h₁x := isGeodesicClosure_rebase hEc h₁ hH.mem
  have h'x := isGeodesicClosure_rebase hZc h' (hEZ hH.mem)
  have hHH : H₁ = H := subvariety_ext ((h₁x.le H hH.subset).antisymm (hH.le H₁ h₁x.subset))
  subst hHH
  have hdim (C : Subvariety G) : C.dim = dimN C.carrier := (dimN_eq C.irreducible).symm
  rw [hdim, hdim, ← dimN_eq hEi, ← dimN_eq hZi]
  have hlt := dimN_lt_of_subset_ne hEc hEi hZi hEZ hEne
  by_contra hnot
  have hnot' : dimN H'.carrier + dimN E ≤ dimN H₁.carrier + dimN Z' := by
    exact_mod_cast not_lt.mp hnot
  have hmem : dimN Z' ∈ dimN '' S :=
    ⟨Z', ⟨hZc, hZi, hKE.trans hEZ, hZY, H', h'x, by omega⟩, rfl⟩
  have := le_csSup hbdd hmem
  omega

section Endomorphisms

variable [CharZero k]

/-- An abelian subvariety is the image of an endomorphism, by complete reducibility
(`03-tangent.tex`, lines 391–395). -/
theorem exists_endomorphism_range (H : Subvariety G) :
    ∃ B : G.Point k →+ G.Point k, Represented B ∧ ∀ p, p ∈ H.points ↔ ∃ t, B t = p := by
  obtain ⟨ρ, n, hn, hρ, hρn⟩ := Standard.exists_retraction H
  have hE : Represented (H.embed (K := k)) := ⟨H.varietyInclusion, fun _ => rfl⟩
  refine ⟨H.embed.comp ρ, hE.comp hρ, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := (H.range_embed p).mpr hp
    obtain ⟨z', rfl⟩ := PowAPI.surj H.variety k hn z
    exact ⟨H.embed z', by rw [AddMonoidHom.comp_apply, hρn]⟩
  · rintro ⟨t, rfl⟩
    exact (H.range_embed _).mp ⟨ρ t, rfl⟩

variable [Algebra k ℂ]

/-- The Lie algebra of the image of an endomorphism has the dimension of the image. -/
theorem finrank_range_eq_dimN {H : Subvariety G} {B : G.Point k →+ G.Point k}
    (hB : Represented B) (h : ∀ p, p ∈ H.points ↔ ∃ t, B t = p) :
    Module.finrank ℂ (LinearMap.range (lieMap hB)) = dimN H.carrier := by
  have h1 := finrank_range_lieMap (fun _ hf => Standard.exists_regular hf) hB h
  have h2 : H.dim = dimN H.carrier := (dimN_eq H.irreducible).symm
  exact_mod_cast h1.trans h2

/-- The Lie algebra of the image is monotone in the image. -/
theorem range_lieMap_mono {H H' : Subvariety G} (hle : H.carrier ⊆ H'.carrier)
    {B B' : G.Point k →+ G.Point k} (hB : Represented B) (hB' : Represented B')
    (h : ∀ p, p ∈ H.points ↔ ∃ t, B t = p) (h' : ∀ p, p ∈ H'.points ↔ ∃ t, B' t = p) :
    LinearMap.range (lieMap hB) ≤ LinearMap.range (lieMap hB') := by
  obtain ⟨g, hg, N, hN, hgN⟩ := Standard.exists_regular hB'
  have hcomp : B'.comp (g.comp B) = N • B := by
    ext t
    obtain ⟨t', ht'⟩ := (h' (B t)).mp (hle ((h _).mpr ⟨t, rfl⟩))
    change B' (g (B t)) = N • B t
    rw [← ht', hgN]
  rintro _ ⟨v, rfl⟩
  refine ⟨(N : ℂ)⁻¹ • lieMap (hg.comp hB) v, ?_⟩
  rw [map_smul, lieMap_lieMap (hg.comp hB) hB' (hB.nsmul N) hcomp, lieMap_nsmul hB,
    LinearMap.smul_apply, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hN.ne')]

variable [Algebra.IsAlgebraic ℚ k]

/-- **Finite directions for local rank inequalities**, §3, `lem:finite-directions`
(`03-tangent.tex`, lines 326–386), for `ε = 1`. Each parent `Y l` has a finite set of abelian
subvarieties with the following property. If subsets `K l ⊆ Y l` through `y l` lie in cosets of
abelian subvarieties, the images of `B l`, and their dimensions add up to more than the rank of `g`
on the product direction, then the same holds for subsets `E l ⊆ Y l` and directions from the
finite sets. -/
theorem exists_finite_directions {s : ℕ} (Y : Fin s → Set G.sch.left)
    (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l)) :
    ∃ D : Fin s → Set (Subvariety G), (∀ l, (D l).Finite) ∧
      ∀ {E : Type*} [AddCommGroup E] [Module ℂ E] (g : (Fin s → LieC G) →ₗ[ℂ] E)
        (y : Fin s → G.Point k) (C : Fin s → Subvariety G)
        (B : Fin s → (G.Point k →+ G.Point k)) (hB : ∀ l, Represented (B l))
        (_ : ∀ l p, p ∈ (C l).points ↔ ∃ t, B l t = p) (K : Fin s → Set G.sch.left)
        (_ : ∀ l, IsClosed (K l) ∧ IsIrreducible (K l) ∧ image (y l) ∈ K l ∧
          K l ⊆ Y l ∩ (shift (y l)).left ⁻¹' (C l).carrier)
        (_ : Module.finrank ℂ ((Submodule.pi Set.univ fun l =>
          LinearMap.range (lieMap (hB l))).map g) < ∑ l, dimN (K l)),
        ∃ H : Fin s → Subvariety G, (∀ l, H l ∈ D l) ∧ ∃ K' : Fin s → Set G.sch.left,
          (∀ l, IsClosed (K' l) ∧ IsIrreducible (K' l) ∧ image (y l) ∈ K' l ∧
            K' l ⊆ Y l ∩ (shift (y l)).left ⁻¹' (H l).carrier) ∧
          ∀ (B' : Fin s → (G.Point k →+ G.Point k)) (hB' : ∀ l, Represented (B' l)),
            (∀ l p, p ∈ (H l).points ↔ ∃ t, B' l t = p) →
            Module.finrank ℂ ((Submodule.pi Set.univ fun l =>
              LinearMap.range (lieMap (hB' l))).map g) < ∑ l, dimN (K' l) := by
  let 𝓓 (l : Fin s) : Set (Set G.sch.left) :=
    {C | ∃ (Z : Set G.sch.left) (z : G.Point k) (H : Subvariety G),
      IsGeodesicOptimal (Y l) Z ∧ IsGeodesicClosure Z z H ∧ H.carrier = C}
  have h𝓓 (l : Fin s) : (𝓓 l).Finite :=
    Standard.finite_geodesicOptimal_directions (Y l) (hYc l) (hYi l)
  refine ⟨fun l => Subvariety.carrier ⁻¹' 𝓓 l,
    fun l => (h𝓓 l).preimage fun _ _ _ _ h => subvariety_ext h, ?_⟩
  intro E _ _ g y C B hB hC K hK hlt
  choose A hA using fun l => exists_isGeodesicClosure (hK l).2.1 (hK l).2.2.1
  choose K' H hopt hcl hKK hdim using fun l =>
    exists_geodesicOptimal (hK l).1 (hK l).2.1 (fun _ hp => ((hK l).2.2.2 hp).1) (hA l)
  refine ⟨H, fun l => ⟨K' l, y l, H l, hopt l, hcl l, rfl⟩, K', fun l =>
    ⟨(hopt l).closed, (hopt l).irreducible, (hcl l).mem,
      Set.subset_inter (hopt l).subset (hcl l).subset⟩, fun B' hB' hH => ?_⟩
  choose b hb hbA using fun l => exists_endomorphism_range (A l)
  let P (f : Fin s → (G.Point k →+ G.Point k)) (hf : ∀ l, Represented (f l)) :
      Submodule ℂ (Fin s → LieC G) :=
    Submodule.pi Set.univ fun l => LinearMap.range (lieMap (hf l))
  have hAC : P b hb ≤ P B hB := Submodule.pi_mono fun l _ =>
    range_lieMap_mono ((hA l).le (C l) fun _ hp => ((hK l).2.2.2 hp).2) _ _ (hbA l) (hC l)
  have hAH : P b hb ≤ P B' hB' := Submodule.pi_mono fun l _ =>
    range_lieMap_mono ((hA l).le (H l) ((hKK l).trans (hcl l).subset)) _ _ (hbA l) (hH l)
  have h1 := finrank_map_add_le g hAH
  have h2 := Submodule.finrank_mono (Submodule.map_mono (f := g) hAC)
  have h3 : Module.finrank ℂ (P b hb) = ∑ l, dimN (A l).carrier := by
    rw [finrank_submodule_pi]
    exact Finset.sum_congr rfl fun l _ => finrank_range_eq_dimN _ (hbA l)
  have h4 : Module.finrank ℂ (P B' hB') = ∑ l, dimN (H l).carrier := by
    rw [finrank_submodule_pi]
    exact Finset.sum_congr rfl fun l _ => finrank_range_eq_dimN _ (hH l)
  have h5 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hdim l
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h5
  change Module.finrank ℂ ((P B' hB').map g) < _
  change Module.finrank ℂ ((P B hB).map g) < _ at hlt
  omega

end Endomorphisms

end SectionConjecture.Phase2.AllHigh
