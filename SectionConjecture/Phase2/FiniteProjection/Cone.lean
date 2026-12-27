import Mathlib.RingTheory.GradedAlgebra.Radical
import SectionConjecture.AbelianVarieties.RationalPoints
import SectionConjecture.AbelianVarieties.Subvariety.Component
import SectionConjecture.Phase2.FiniteProjection.Dimension
import SectionConjecture.Standard.WeilHeight

/-!
# The cone of a closed subset of an abelian variety

Let sections `ξ` of a line bundle embed the abelian variety `G` in projective space over an
algebraically closed field. The cone of a closed subset `Z` of `G` is the set of multiples of the
homogeneous coordinates of its points. If `Z` is irreducible, the ideal of the cone is prime
(`isPrime_vanishingIdeal_cone`), and if `Z` has dimension `d`, the cone has dimension at least
`d + 1` (`height_cone_add_le`). This translates the factors of the auxiliary products of §5 and §8
of *The Abelian Zilber–Pink Conjecture* (24 September 2026) to ideals of polynomials.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence MvPolynomial

namespace SectionConjecture.Phase2.FiniteProjection

open Scheme LineBundle PSpace Standard AV

section Chart

variable {X : Scheme.{0}} {R : Type} [CommRing R] {σ : Type} {L : X.Line} {w : σ → X.Raw}

/-- On the chart `D(w i)` of a closed subscheme of projective space, a regular function is a
polynomial in the homogeneous coordinates `w`, up to a power of `w i`. -/
theorem exists_polyRaw_eq (hw : L.Generates w) (f : X ⟶ Sp R)
    [IsClosedImmersion (prod.lift f hw.hom)] (i : σ) (a : Γ(X, X.unitOpen (w i))) :
    ∃ (n : ℕ) (q : MvPolynomial σ R), q.IsHomogeneous n ∧
      ∀ x ∈ X.unitOpen (w i), f.polyRaw w q x = w i x ^ n * X.rawOf _ a x := by
  set g := prod.lift f hw.hom
  have hU : g ⁻¹ᵁ relChart (Sp R) i = X.unitOpen (w i) := hw.preimage_relChart f i
  have hr : X.RegOn (g ⁻¹ᵁ relChart (Sp R) i) (X.rawOf _ a) := by
    rw [hU]
    exact X.regOn_rawOf _ a
  obtain ⟨c, hc⟩ := g.app_surjective _ (isAffineOpen_relChart (Sp R) i) hr.sectionOf
  obtain ⟨n, q, hq, rfl⟩ := exists_chartPoly i c
  refine ⟨n, q, hq, fun x hx => ?_⟩
  have hx' : x ∈ g ⁻¹ᵁ relChart (Sp R) i := hU ▸ hx
  rw [hw.hasCoords.polyRaw_eq f hq, Pi.mul_apply, Hom.rawMap_apply,
    poly_eq i hq _ (show g x ∈ relChart (Sp R) i from hx'), map_mul, map_pow,
    Hom.mapOs_germOs, hc, RegOn.germOs_sectionOf, ← Hom.rawMap_apply, prod_lift_rawMap_relX,
    Pi.pow_apply, ← mul_assoc, ← mul_pow, ← Pi.mul_apply, hw.hasCoords.unit_mul i]

end Chart

variable {k : Type} [Field k] {G : AbVar k} {σ : Type} {L : G.sch.left.Line}
  {ξ : σ → G.sch.left.Raw}

/-- Homogeneous coordinates of a rational point for the morphism to projective space given by
the sections `ξ`, up to a common factor. -/
noncomputable def _root_.SectionConjecture.Phase2.projCoords (ξ : σ → G.sch.left.Raw)
    (p : G.Point k) (j : σ) : k :=
  (schemePt p).eval (ξ j)

/-- The value of a function at a point is zero if and only if its germ is not a unit. -/
theorem eval_eq_zero_iff (p : G.Point k) (s : G.sch.left.Raw) :
    (schemePt p).eval s = 0 ↔ ¬ IsUnit (s (image p)) := by
  rw [Scheme.pt.eval_def]
  exact ⟨fun h hu => (hu.map (schemePt p).evalOs).ne_zero h, fun h => by
    by_contra h0
    exact h (isUnit_of_map_unit (schemePt p).evalOs _ (isUnit_iff_ne_zero.mpr h0))⟩

/-- Some homogeneous coordinate of a point is not zero. -/
theorem projCoords_ne_zero (hξ : L.Generates ξ) (p : G.Point k) : projCoords ξ p ≠ 0 := by
  obtain ⟨i, hi⟩ := hξ.exists_isUnit (image p)
  exact fun h => (eval_eq_zero_iff p (ξ i)).mp (congrFun h i) hi

/-- The value of a form in the sections `ξ` at a point is its value at the coordinates. -/
theorem eval_polyRaw_point (P : MvPolynomial σ k) (p : G.Point k) :
    (schemePt p).eval (G.sch.hom.polyRaw ξ P) = eval (projCoords ξ p) P := by
  have : G.sch.hom.pt (schemePt p) = Sp.pt (algebraMap k k) :=
    Scheme.pt.ext (Over.w (Additive.toMul p))
  rw [Scheme.pt.eval_polyRaw, this, Sp.toRingHom_pt]
  rfl

/-- The points where a form vanishes are those of a closed subset. -/
theorem exists_isClosed_form (hξ : L.Generates ξ) {P : MvPolynomial σ k} {n : ℕ}
    (hP : P.IsHomogeneous n) : ∃ C : Set G.sch.left, IsClosed C ∧
      ∀ p : G.Point k, image p ∈ C ↔ eval (projCoords ξ p) P = 0 := by
  refine ⟨(G.sch.left.unitOpen (G.sch.hom.polyRaw ξ P) : Set G.sch.left)ᶜ,
    (G.sch.left.unitOpen _).isOpen.isClosed_compl, fun p => ?_⟩
  rw [← eval_polyRaw_point, eval_eq_zero_iff, Set.mem_compl_iff, SetLike.mem_coe,
    (G.sch.hom.reg_polyRaw hP hξ.reg _).mem_unitOpen]

/-- Forms separate the closed subsets of `G` from the other points. -/
theorem exists_form_separating (hξ : L.Generates ξ)
    [IsClosedImmersion (prod.lift G.sch.hom hξ.hom)] {S : Set G.sch.left} (hS : IsClosed S)
    {p : G.Point k} (hp : image p ∉ S) : ∃ (n : ℕ) (P : MvPolynomial σ k), P.IsHomogeneous n ∧
      eval (projCoords ξ p) P ≠ 0 ∧
        ∀ p' : G.Point k, image p' ∈ S → eval (projCoords ξ p') P = 0 := by
  obtain ⟨i, hi⟩ := hξ.exists_isUnit (image p)
  have hiU : image p ∈ G.sch.left.unitOpen (ξ i) := ((hξ.reg i) _).mem_unitOpen.mpr hi
  have haff : IsAffineOpen (G.sch.left.unitOpen (ξ i)) := by
    rw [← hξ.preimage_relChart G.sch.hom i]
    exact (isAffineOpen_relChart (Sp k) i).preimage _
  obtain ⟨a, haS, hpa⟩ := haff.exists_basicOpen_le (V := ⟨Sᶜ, hS.isOpen_compl⟩)
    ⟨image p, hp⟩ hiU
  obtain ⟨n, q, hq, he⟩ := exists_polyRaw_eq hξ G.sch.hom i a
  have hunit (p' : G.Point k) (h : image p' ∈ G.sch.left.unitOpen (ξ i)) :
      IsUnit (G.sch.hom.polyRaw ξ q (image p')) ↔ image p' ∈ G.sch.left.basicOpen a := by
    rw [he _ h, IsUnit.mul_iff, and_iff_right ((isUnit_of_mem_unitOpen h).pow n),
      Scheme.rawOf_apply _ _ h]
    exact (G.sch.left.mem_basicOpen a _ h).symm
  refine ⟨1 + n, MvPolynomial.X i * q, (isHomogeneous_X k i).mul hq, ?_, fun p' hp' => ?_⟩
  · rw [map_mul, eval_X, ← eval_polyRaw_point]
    refine mul_ne_zero (fun h => (eval_eq_zero_iff p (ξ i)).mp h hi) fun h => ?_
    exact (eval_eq_zero_iff p _).mp h ((hunit p hiU).mpr hpa)
  · rw [map_mul, eval_X, ← eval_polyRaw_point]
    by_cases h : image p' ∈ G.sch.left.unitOpen (ξ i)
    · rw [(eval_eq_zero_iff p' _).mpr fun hu => haS ((hunit p' h).mp hu) hp', mul_zero]
    · have : projCoords ξ p' i = 0 :=
        (eval_eq_zero_iff p' _).mpr fun hu => h (((hξ.reg i) _).mem_unitOpen.mpr hu)
      rw [this, zero_mul]

/-- The cone of the homogeneous coordinates of the points of a subset of `G`. -/
def cone (ξ : σ → G.sch.left.Raw) (S : Set G.sch.left) : Set (σ → k) :=
  {w | ∃ p : G.Point k, image p ∈ S ∧ ∃ c : k, w = c • projCoords ξ p}

/-- The cone of a subset is closed under multiplication by scalars. -/
theorem isCone_cone (S : Set G.sch.left) : IsCone (cone ξ S) := by
  rintro _ ⟨p, hp, c, rfl⟩ c'
  exact ⟨p, hp, c' * c, smul_smul _ _ _⟩

/-- A form vanishes on the cone if and only if it vanishes at the points of the subset. -/
theorem mem_vanishingIdeal_cone_of_isHomogeneous {S : Set G.sch.left} {P : MvPolynomial σ k}
    {n : ℕ} (hP : P.IsHomogeneous n) :
    P ∈ vanishingIdeal k (cone ξ S) ↔
      ∀ p : G.Point k, image p ∈ S → eval (projCoords ξ p) P = 0 := by
  rw [mem_vanishingIdeal_iff]
  refine ⟨fun h p hp => h _ ⟨p, hp, 1, (one_smul _ _).symm⟩, ?_⟩
  rintro h _ ⟨p, hp, c, rfl⟩
  rw [aeval_smul_of_isHomogeneous hP]
  exact mul_eq_zero_of_right _ (h p hp)

variable [IsAlgClosed k]

/-- The ideal of the cone of an irreducible closed subset is prime, since homogeneous zero loci
detect irreducibility. This expresses the irreducible factors in the projection step of §8
(`08-cut.tex`, lines 50–62) in terms of affine coordinate rings. -/
theorem isPrime_vanishingIdeal_cone (hξ : L.Generates ξ) {S : Set G.sch.left}
    (hS : IsClosed S) (hSi : IsIrreducible S) : (vanishingIdeal k (cone ξ S)).IsPrime := by
  have hI (P : MvPolynomial σ k) (hP : P ∈ vanishingIdeal k (cone ξ S)) (n : ℕ) :=
    homogeneousComponent_mem (isCone_cone S) hP n
  let _ := gradedAlgebra (σ := σ) (R := k)
  refine Ideal.IsHomogeneous.isPrime_of_homogeneous_mem_or_mem
    (𝒜 := homogeneousSubmodule σ k) ?_ ?_ ?_
  · intro n P hP
    have h := decomposition.decompose'_apply P n
    exact (congrArg (· ∈ vanishingIdeal k (cone ξ S)) h).mpr (hI P hP n)
  · obtain ⟨p, hp⟩ : ∃ p : G.Point k, image p ∈ S := by
      by_contra! h
      obtain ⟨x, hx⟩ := hSi.nonempty
      exact closed_subset_of_points hS isClosed_empty (fun p hp => (h p hp).elim) hx
    rw [Ideal.ne_top_iff_one, mem_vanishingIdeal_cone_of_isHomogeneous (isHomogeneous_one σ k)]
    exact fun h => one_ne_zero ((map_one _).symm.trans (h p hp))
  · rintro P Q ⟨n, hP⟩ ⟨m, hQ⟩ hPQ
    obtain ⟨C, hC, hCp⟩ := exists_isClosed_form hξ hP
    obtain ⟨C', hC', hCp'⟩ := exists_isClosed_form hξ hQ
    have hsub : S ⊆ C ∪ C' := closed_subset_of_points hS (hC.union hC') fun p hp => by
      have := (mem_vanishingIdeal_cone_of_isHomogeneous (hP.mul hQ)).mp hPQ p hp
      rw [map_mul] at this
      exact (mul_eq_zero.mp this).imp (hCp p).mpr (hCp' p).mpr
    refine (isPreirreducible_iff_isClosed_union_isClosed.mp hSi.2 C C' hC hC' hsub).imp
      (fun h => ?_) fun h => ?_
    · exact (mem_vanishingIdeal_cone_of_isHomogeneous hP).mpr fun p hp => (hCp p).mp (h hp)
    · exact (mem_vanishingIdeal_cone_of_isHomogeneous hQ).mpr fun p hp => (hCp' p).mp (h hp)

omit [IsAlgClosed k] in
/-- The ideal of the cone is antitone in the subset. -/
theorem vanishingIdeal_cone_anti {S S' : Set G.sch.left} (h : S ⊆ S') :
    vanishingIdeal k (cone ξ S') ≤ vanishingIdeal k (cone ξ S) :=
  vanishingIdeal_anti_mono fun _ ⟨p, hp, c, hw⟩ => ⟨p, h hp, c, hw⟩

/-- Larger closed subsets have smaller ideals. -/
theorem vanishingIdeal_cone_lt (hξ : L.Generates ξ)
    [IsClosedImmersion (prod.lift G.sch.hom hξ.hom)] {S S' : Set G.sch.left} (hS : IsClosed S)
    (hS' : IsClosed S') (h : S ⊂ S') :
    vanishingIdeal k (cone ξ S') < vanishingIdeal k (cone ξ S) := by
  refine lt_of_le_of_ne (vanishingIdeal_cone_anti h.1) fun he => h.2 ?_
  refine closed_subset_of_points hS' hS fun p hp => ?_
  by_contra hpS
  obtain ⟨n, P, hP, hPp, hPS⟩ := exists_form_separating hξ hS hpS
  have h1 := (mem_vanishingIdeal_cone_of_isHomogeneous hP).mpr hPS
  rw [← he] at h1
  exact hPp ((mem_vanishingIdeal_cone_of_isHomogeneous hP).mp h1 p hp)

/-- The cone of a closed subset of dimension at least `d` has dimension at least `d + 1`: a chain
of irreducible closed subsets gives a chain of prime ideals, below the ideal of the origin. -/
theorem height_cone_add_le [Fintype σ] (hξ : L.Generates ξ)
    [IsClosedImmersion (prod.lift G.sch.hom hξ.hom)] {S : Set G.sch.left} (hS : IsClosed S)
    {d : ℕ} (hd : (d : WithBot ℕ∞) ≤ topologicalKrullDim S) :
    (vanishingIdeal k (cone ξ S)).height + (d + 1 : ℕ) ≤ Fintype.card σ := by
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨s, hs⟩ := Order.le_krullDim_iff.mp hd
  let Z (i : Fin (s.length + 1)) : Set G.sch.left := (↑) '' (s i).carrier
  have hZc (i) : IsClosed (Z i) := hS.isClosedEmbedding_subtypeVal.isClosedMap _ (s i).isClosed
  have hZi (i) : IsIrreducible (Z i) :=
    (s i).isIrreducible.image _ continuous_subtype_val.continuousOn
  let I (i : Fin (s.length + 1)) := vanishingIdeal k (cone ξ (Z i))
  have hI (i) : (I i).IsPrime := isPrime_vanishingIdeal_cone hξ (hZc i) (hZi i)
  have hlt (i : Fin s.length) : I i.succ < I i.castSucc := by
    refine vanishingIdeal_cone_lt hξ (hZc _) (hZc _) ?_
    exact Subtype.val_injective.image_strictMono (s.step i)
  have hh (i : ℕ) (hi : i < s.length + 1) : (I ⟨i, hi⟩).height + i ≤ (I 0).height := by
    induction i with
    | zero => simp
    | succ i ih =>
      refine le_trans ?_ (ih (by omega))
      rw [Nat.cast_succ, add_comm (i : ℕ∞), ← add_assoc]
      gcongr
      exact Ideal.height_add_one_le_of_lt_of_isPrime (hlt ⟨i, by omega⟩)
  have h1 : (vanishingIdeal k (cone ξ S)).height + d ≤ (I 0).height := by
    refine le_trans ?_ (hh s.length (by omega))
    rw [← hs]
    gcongr
    refine vanishingIdeal_cone_anti ?_
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  -- the ideal of the origin
  have h2 : I 0 < vanishingIdeal k {(0 : σ → k)} := by
    obtain ⟨p, hp⟩ := exists_point_of_nonempty (hZi 0).nonempty (hZc 0).isLocallyClosed
    refine lt_of_le_of_ne (vanishingIdeal_anti_mono ?_) fun he => projCoords_ne_zero hξ p ?_
    · rintro _ rfl
      exact ⟨p, hp, 0, (zero_smul _ _).symm⟩
    · funext j
      have h3 : (MvPolynomial.X j : MvPolynomial σ k) ∈ vanishingIdeal k {(0 : σ → k)} := by simp
      rw [← he] at h3
      simpa using (mem_vanishingIdeal_cone_of_isHomogeneous (isHomogeneous_X k j)).mp h3 p hp
  have h3 : (vanishingIdeal k {(0 : σ → k)}).height ≤ Fintype.card σ := by
    have hm : (vanishingIdeal k {(0 : σ → k)}).IsMaximal :=
      isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨0, rfl⟩
    have := Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add,
      Nat.card_eq_fintype_card] at this
    exact_mod_cast this
  refine le_trans ?_ ((Ideal.height_add_one_le_of_lt_of_isPrime h2).trans h3)
  rw [Nat.cast_succ, ← add_assoc]
  gcongr

end SectionConjecture.Phase2.FiniteProjection
