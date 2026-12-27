import OAI.NumberTheory.Transcendence.Geo.Proj.Equations
import SectionConjecture.AbelianVarieties.NeronTate
import SectionConjecture.Phase2.FiniteProjection.Cone
import SectionConjecture.Phase2.MinimalProducts.Small

/-!
# Factors from homogeneous prime ideals

Let sections `ξ` of a line bundle embed the abelian variety `G` in projective space over an
algebraically closed field. A homogeneous prime ideal `p` which contains the ideal of the cone of
a closed subset `Y` and has a nonzero zero is the ideal of the cone of the closed subset
`zeroSet ξ p` of `Y`, which is irreducible, of dimension `card σ - 1 - height p`, and in which the
points whose coordinates are small points of `p` are dense. This translates the admissible
products of §5 of *The Abelian Zilber–Pink Conjecture* (24 September 2026, `05-minimal.tex`) from
homogeneous coordinates to closed subsets of `G`.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence MvPolynomial

namespace SectionConjecture.Phase2.MinimalProducts

open Scheme LineBundle FiniteProjection AV

variable {k : Type} [Field k] {G : AbVar k} {σ : Type} {L : G.sch.left.Line}
  {ξ : σ → G.sch.left.Raw}

/-- The common zeros in `G` of the forms of a homogeneous ideal. -/
def zeroSet (ξ : σ → G.sch.left.Raw) (p : Ideal (MvPolynomial σ k)) : Set G.sch.left :=
  ⋂ P : {P : MvPolynomial σ k // P ∈ p ∧ ∃ n, P.IsHomogeneous n},
    ((G.sch.left.unitOpen (G.sch.hom.polyRaw ξ P.1) : Set G.sch.left))ᶜ

theorem isClosed_zeroSet (p : Ideal (MvPolynomial σ k)) : IsClosed (zeroSet ξ p) :=
  isClosed_iInter fun _ => (G.sch.left.unitOpen _).isOpen.isClosed_compl

theorem mem_zeroSet (hξ : L.Generates ξ) {p : Ideal (MvPolynomial σ k)} (hh : IsHom p)
    (x : G.Point k) : image x ∈ zeroSet ξ p ↔ projCoords ξ x ∈ zeroLocus k p := by
  have h1 (P : MvPolynomial σ k) (n : ℕ) (hP : P.IsHomogeneous n) :
      image x ∈ ((G.sch.left.unitOpen (G.sch.hom.polyRaw ξ P) : Set G.sch.left))ᶜ ↔
        eval (projCoords ξ x) P = 0 := by
    rw [← eval_polyRaw_point, eval_eq_zero_iff, Set.mem_compl_iff, SetLike.mem_coe,
      (G.sch.hom.reg_polyRaw hP hξ.reg _).mem_unitOpen]
  rw [zeroSet, Set.mem_iInter]
  constructor
  · intro h P hP
    rw [← sum_homogeneousComponent P, map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    exact (h1 _ n (homogeneousComponent_isHomogeneous n P)).mp
      (h ⟨_, hh P hP n, n, homogeneousComponent_isHomogeneous n P⟩)
  · rintro h ⟨P, hP, n, hn⟩
    exact (h1 P n hn).mpr (h P hP)

variable [Fintype σ] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- **The cone over a closed subset is closed.** A nonzero common zero of the forms which vanish
on the cone of the closed subset `Y` is a multiple of the coordinates of a point of `Y`. A point
of projective space lifts through a closed immersion if it satisfies its homogeneous equations
(`PSpace.Rep.exists_lift_iff` of openai/math), which gives a point of `G`; it lies in `Y` because
a form separates a point outside `Y` from `Y`. -/
theorem exists_eq_smul_projCoords (hξ : L.Generates ξ)
    (hi : IsImmersion (prod.lift G.sch.hom hξ.hom))
    {Y : Set G.sch.left} (hY : IsClosed Y) {v : σ → k}
    (hv : v ∈ zeroLocus k (vanishingIdeal k (cone ξ Y))) (hv0 : v ≠ 0) :
    ∃ x : G.Point k, image x ∈ Y ∧ ∃ c : k, v = c • projCoords ξ x := by
  have := Standard.isClosedImmersion_of_isImmersion G.sch.hom hξ.hom
  obtain ⟨i, hi'⟩ := Function.ne_iff.mp hv0
  have hu : PSpace.Unimod v := PSpace.unimod_of_isUnit (isUnit_iff_ne_zero.mpr hi')
  obtain ⟨z, hz, hzy⟩ := (PSpace.Rep.exists_lift_iff G.sch.hom hξ.hom
    (Sp.pt (algebraMap k k)) (PSpace.rep_ofVec _ hu)).mpr fun q hq => by
      obtain ⟨⟨n, hn⟩, hq0⟩ := (hξ.hasCoords.mem_polys_iff G.sch.hom).mp hq
      rw [Sp.toRingHom_pt]
      refine hv q ((mem_vanishingIdeal_cone_of_isHomogeneous hn).mpr fun p _ => ?_)
      rw [← eval_polyRaw_point, hq0, map_zero]
  let x : G.Point k := Additive.ofMul (Over.homMk z.hom (congrArg Scheme.pt.hom hz) :
    spec k k ⟶ G.sch)
  have hz' := hξ.hasCoords.rep z
  rw [hzy] at hz'
  obtain ⟨u, hu'⟩ := hz'.exists_unit_smul (PSpace.rep_ofVec _ hu)
  have hvx : v = (u : k) • projCoords ξ x := hu'.symm
  refine ⟨x, ?_, u, hvx⟩
  by_contra hxY
  obtain ⟨n, P, hP, hPx, hPY⟩ := exists_form_separating hξ hY hxY
  have h1 := hv P ((mem_vanishingIdeal_cone_of_isHomogeneous hP).mpr hPY)
  rw [hvx, aeval_smul_of_isHomogeneous hP] at h1
  exact hPx ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ u.ne_zero))

omit [IsAlgClosed k] in
/-- The forms of a homogeneous prime ideal containing the ideal of the cone of a closed subset `Y`
vanish only at multiples of the coordinates of points of `zeroSet ξ p`. -/
theorem exists_mem_zeroSet (hξ : L.Generates ξ) (hi : IsImmersion (prod.lift G.sch.hom hξ.hom))
    {Y : Set G.sch.left} (hY : IsClosed Y) {p : Ideal (MvPolynomial σ k)} (hh : IsHom p)
    (hle : vanishingIdeal k (cone ξ Y) ≤ p) {v : σ → k} (hv : v ∈ zeroLocus k p) (hv0 : v ≠ 0) :
    ∃ x : G.Point k, image x ∈ zeroSet ξ p ∧ ∃ c : k, c ≠ 0 ∧ v = c • projCoords ξ x := by
  obtain ⟨x, -, c, rfl⟩ := exists_eq_smul_projCoords hξ hi hY (zeroLocus_anti_mono hle hv) hv0
  have hc : c ≠ 0 := by
    rintro rfl
    exact hv0 (zero_smul _ _)
  refine ⟨x, (mem_zeroSet hξ hh x).mpr ?_, c, hc, rfl⟩
  have := hh.isCone _ hv c⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- The zero set lies in `Y`. -/
theorem zeroSet_subset (hξ : L.Generates ξ) (hi : IsImmersion (prod.lift G.sch.hom hξ.hom))
    {Y : Set G.sch.left} (hY : IsClosed Y) {p : Ideal (MvPolynomial σ k)} (hh : IsHom p)
    (hle : vanishingIdeal k (cone ξ Y) ≤ p) : zeroSet ξ p ⊆ Y := by
  have := Standard.isClosedImmersion_of_isImmersion G.sch.hom hξ.hom
  refine closed_subset_of_points (isClosed_zeroSet p) hY fun x hx => ?_
  by_contra hxY
  obtain ⟨n, P, hP, hPx, hPY⟩ := exists_form_separating hξ hY hxY
  exact hPx ((mem_zeroSet hξ hh x).mp hx P
    (hle ((mem_vanishingIdeal_cone_of_isHomogeneous hP).mpr hPY)))

/-- The ideal of the cone of the zero set. -/
theorem vanishingIdeal_cone_zeroSet (hξ : L.Generates ξ)
    (hi : IsImmersion (prod.lift G.sch.hom hξ.hom)) {Y : Set G.sch.left} (hY : IsClosed Y)
    {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime] (hh : IsHom p)
    (hle : vanishingIdeal k (cone ξ Y) ≤ p) (hne : ∃ v ∈ zeroLocus k p, v ≠ 0) :
    vanishingIdeal k (cone ξ (zeroSet ξ p)) = p := by
  refine le_antisymm ?_ fun P hP => ?_
  · intro P hP
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) p]
    intro v hv
    obtain ⟨w, hw, hw0⟩ := hne
    obtain ⟨x₀, hx₀, -⟩ := exists_mem_zeroSet hξ hi hY hh hle hw hw0
    by_cases hv0 : v = 0
    · exact hP v ⟨x₀, hx₀, 0, by rw [hv0, zero_smul]⟩
    · obtain ⟨x, hx, c, -, rfl⟩ := exists_mem_zeroSet hξ hi hY hh hle hv hv0
      exact hP _ ⟨x, hx, c, rfl⟩
  · rintro _ ⟨x, hx, c, rfl⟩
    exact hh.isCone _ ((mem_zeroSet hξ hh x).mp hx) c P hP

/-- The zero set is irreducible. -/
theorem isIrreducible_zeroSet (hξ : L.Generates ξ)
    (hi : IsImmersion (prod.lift G.sch.hom hξ.hom))
    {Y : Set G.sch.left} (hY : IsClosed Y) {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime]
    (hh : IsHom p) (hle : vanishingIdeal k (cone ξ Y) ≤ p) (hne : ∃ v ∈ zeroLocus k p, v ≠ 0) :
    IsIrreducible (zeroSet ξ p) := by
  have := Standard.isClosedImmersion_of_isImmersion G.sch.hom hξ.hom
  obtain ⟨w, hw, hw0⟩ := hne
  obtain ⟨x₀, hx₀, -⟩ := exists_mem_zeroSet hξ hi hY hh hle hw hw0
  refine ⟨⟨_, hx₀⟩, isPreirreducible_iff_isClosed_union_isClosed.mpr fun C C' hC hC' hsub => ?_⟩
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, hx⟩ := exists_point_of_nonempty (G := G) (Set.not_subset.mp h1)
    ((isClosed_zeroSet p).isLocallyClosed.inter hC.isOpen_compl.isLocallyClosed)
  obtain ⟨x', hx'⟩ := exists_point_of_nonempty (G := G) (Set.not_subset.mp h2)
    ((isClosed_zeroSet p).isLocallyClosed.inter hC'.isOpen_compl.isLocallyClosed)
  obtain ⟨n, P, hP, hPx, hPC⟩ := exists_form_separating hξ hC hx.2
  obtain ⟨n', P', hP', hPx', hPC'⟩ := exists_form_separating hξ hC' hx'.2
  have hPP : P * P' ∈ p := by
    rw [← vanishingIdeal_cone_zeroSet hξ hi hY hh hle ⟨w, hw, hw0⟩,
      mem_vanishingIdeal_cone_of_isHomogeneous (hP.mul hP')]
    intro z hz
    rw [map_mul]
    rcases hsub hz with h | h
    · rw [hPC z h, zero_mul]
    · rw [hPC' z h, mul_zero]
  rcases hp.mem_or_mem hPP with h | h
  · exact hPx ((mem_zeroSet hξ hh x).mp hx.1 P h)
  · exact hPx' ((mem_zeroSet hξ hh x').mp hx'.1 P' h)

/-- **A hypersurface section of a cone.** A homogeneous prime ideal `p` whose zero locus has
dimension at least two lies in a homogeneous prime ideal `q` whose height is larger by one and
which has a nonzero zero: `q` is a minimal prime over `p` and a coordinate outside `p`. -/
theorem exists_isHom_lt_of_height_add {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime]
    (hh : IsHom p)
    {d : ℕ} (hd : p.height + (d + 1 : ℕ) + 1 = Fintype.card σ) :
    ∃ q : Ideal (MvPolynomial σ k), q.IsPrime ∧ IsHom q ∧ p < q ∧
      q.height + d + 1 = Fintype.card σ ∧ ∃ v ∈ zeroLocus k q, v ≠ 0 := by
  have hm : (vanishingIdeal k {(0 : σ → k)}).IsMaximal :=
    isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨0, rfl⟩
  have hpt : p.height ≠ ⊤ := fun h => by simp [h] at hd
  -- the ideal of the origin has full height
  have hfull (q : Ideal (MvPolynomial σ k)) [q.IsPrime] (hhq : IsHom q)
      (hq : ¬ ∃ v ∈ zeroLocus k q, v ≠ 0) : (Fintype.card σ : ℕ∞) ≤ q.height := by
    push Not at hq
    have h := card_le_height_add (v := (0 : σ → k)) (q := q) (D := 0) ?_ (fun i => 0) ?_ (by simp)
    · simpa using h
    · rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) q]
      refine vanishingIdeal_anti_mono ?_
      rintro _ rfl
      have : (zeroLocus k q).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        have h2 := IsPrime.vanishingIdeal_zeroLocus (K := k) q
        rw [h] at h2
        exact (inferInstance : q.IsPrime).ne_top (by
          rw [← h2, eq_top_iff]
          intro P _
          rw [mem_vanishingIdeal_iff]
          exact fun v hv => hv.elim)
      obtain ⟨v, hv⟩ := this
      rwa [← hq v hv]
    · refine le_trans ?_ (le_sup_left.trans le_sup_left)
      rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) q]
      exact vanishingIdeal_anti_mono hq
  -- a coordinate outside p
  obtain ⟨j, hj⟩ : ∃ j, (X j : MvPolynomial σ k) ∉ p := by
    by_contra! h
    have h1 := hfull p hh (by
      rintro ⟨v, hv, hv0⟩
      exact hv0 (funext fun j => by simpa using hv _ (h j)))
    rw [← hd, ← ENat.natCast_toNat hpt] at h1
    norm_cast at h1
    omega
  have hJ : p ⊔ Ideal.span {X j} ≠ ⊤ := by
    intro h
    have h0 : p ⊔ Ideal.span {X j} ≤ vanishingIdeal k {(0 : σ → k)} := by
      refine sup_le ?_ ?_
      · intro P hP
        rw [mem_vanishingIdeal_singleton_iff, ← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun n _ => ?_
        have hc := hh P hP n
        rcases n with _ | n
        · rw [homogeneousComponent_zero] at hc ⊢
          by_cases h0 : coeff 0 P = 0
          · simp [h0]
          · exact absurd (p.eq_top_of_isUnit_mem hc ((isUnit_iff_ne_zero.mpr h0).map C)) hp.ne_top
        · have := aeval_smul_of_isHomogeneous
            (homogeneousComponent_isHomogeneous (n + 1) P) (0 : k) (0 : σ → k)
          simpa using this
      · rw [Ideal.span_singleton_le_iff_mem]
        simp
    exact hm.ne_top (top_le_iff.mp (h ▸ h0))
  obtain ⟨q, hq⟩ := Ideal.nonempty_minimalPrimes hJ
  have hqp : q.IsPrime := hq.1.1
  have hhq := (hh.sup_span (isHomogeneous_X k j)).of_mem_minimalPrimes hq
  have hht := height_of_mem_minimalPrimes hj hq
  have hd' : q.height + d + 1 = Fintype.card σ := by
    rw [hht, ← hd]; push_cast; ring
  refine ⟨q, hqp, hhq, lt_of_le_of_ne (le_sup_left.trans hq.1.2) ?_, hd', ?_⟩
  · rintro rfl
    exact hj (hq.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  · by_contra hne
    have h1 := hfull q hhq hne
    rw [← hd', hht, ← ENat.natCast_toNat hpt] at h1
    norm_cast at h1
    omega

/-- **Dimension of the zero set**, lower bound: the projective variety of a homogeneous prime
ideal `p` with a nonzero zero has dimension at least `card σ - height p - 1` (R. Hartshorne,
*Algebraic Geometry*, Exercise I.2.6). Hypersurface sections by coordinates give a chain of
homogeneous primes above `p` whose heights grow by one (`exists_isHom_lt_of_height_add`), and
their zero sets are a strictly decreasing chain of irreducible closed subsets. -/
theorem le_topologicalKrullDim_zeroSet (hξ : L.Generates ξ)
    (hi : IsImmersion (prod.lift G.sch.hom hξ.hom)) {Y : Set G.sch.left} (hY : IsClosed Y)
    {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime] (hh : IsHom p)
    (hle : vanishingIdeal k (cone ξ Y) ≤ p) (hne : ∃ v ∈ zeroLocus k p, v ≠ 0) {d : ℕ}
    (hd : p.height + d + 1 = Fintype.card σ) :
    (d : WithBot ℕ∞) ≤ topologicalKrullDim (zeroSet ξ p) := by
  suffices H : ∀ (d : ℕ) (p : Ideal (MvPolynomial σ k)) [p.IsPrime], IsHom p →
      vanishingIdeal k (cone ξ Y) ≤ p → (∃ v ∈ zeroLocus k p, v ≠ 0) →
      p.height + d + 1 = Fintype.card σ →
      ∃ s : LTSeries {Z : Set G.sch.left // IsClosed Z ∧ IsIrreducible Z}, s.length = d ∧
        s.last.1 = zeroSet ξ p by
    obtain ⟨s, hs, hsl⟩ := H d p hh hle hne hd
    have hsub (i) : (s i).1 ⊆ zeroSet ξ p := hsl ▸ s.monotone (Fin.le_last i)
    have hE := (isClosed_zeroSet (ξ := ξ) p).isClosedEmbedding_subtypeVal
    refine Order.le_krullDim_iff.mpr ⟨⟨s.length, fun i =>
      ⟨Subtype.val ⁻¹' (s i).1, ?_, (s i).2.1.preimage continuous_subtype_val⟩, fun i => ?_⟩, hs⟩
    · have : (Subtype.val '' (Subtype.val ⁻¹' (s i).1 : Set (zeroSet ξ p))) = (s i).1 := by
        rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr (hsub i)]
      have hA : IsIrreducible (Subtype.val '' (Subtype.val ⁻¹' (s i).1 : Set (zeroSet ξ p))) := by
        rw [this]; exact (s i).2.2
      refine ⟨Set.image_nonempty.mp hA.1,
        isPreirreducible_iff_isClosed_union_isClosed.mpr fun C C' hC hC' hs => ?_⟩
      have := isPreirreducible_iff_isClosed_union_isClosed.mp hA.2 _ _ (hE.isClosedMap _ hC)
        (hE.isClosedMap _ hC') (by rw [← Set.image_union]; exact Set.image_mono hs)
      exact this.imp (Set.image_subset_image_iff Subtype.val_injective).mp
        (Set.image_subset_image_iff Subtype.val_injective).mp
    · have h := s.step i
      constructor
      · exact fun x hx => h.1 hx
      · intro h'
        refine h.2 fun x hx => ?_
        exact h' (show (⟨x, hsub _ hx⟩ : zeroSet ξ p) ∈ _ from hx)
  intro d
  induction d with
  | zero =>
    intro p _ hh hle hne _
    exact ⟨RelSeries.singleton _ ⟨_, isClosed_zeroSet p, isIrreducible_zeroSet hξ hi hY hh hle hne⟩,
      rfl, rfl⟩
  | succ d ih =>
    intro p _ hh hle hne hd
    obtain ⟨q, hq, hhq, hpq, hdq, hneq⟩ := exists_isHom_lt_of_height_add hh hd
    have hleq := hle.trans hpq.le
    obtain ⟨s, hs, hsl⟩ := ih q hhq hleq hneq hdq
    have hlt : s.last < (⟨zeroSet ξ p, isClosed_zeroSet p,
        isIrreducible_zeroSet hξ hi hY hh hle hne⟩ :
        {Z : Set G.sch.left // IsClosed Z ∧ IsIrreducible Z}) := by
      change s.last.1 < zeroSet ξ p
      rw [hsl]
      refine lt_of_le_of_ne (Set.iInter_mono' fun P => ⟨⟨P.1, hpq.le P.2.1, P.2.2⟩, le_rfl⟩)
        fun h => ?_
      have h1 := vanishingIdeal_cone_zeroSet hξ hi hY hh hle hne
      have h2 := vanishingIdeal_cone_zeroSet hξ hi hY hhq hleq hneq
      rw [h, h1] at h2
      exact hpq.ne h2
    refine ⟨s.snoc _ hlt, ?_, ?_⟩
    · rw [RelSeries.snoc_length, hs]
    · rw [RelSeries.last_snoc]

/-- **Dimension of the zero set.** -/
theorem topologicalKrullDim_zeroSet (hξ : L.Generates ξ)
    (hi : IsImmersion (prod.lift G.sch.hom hξ.hom)) {Y : Set G.sch.left} (hY : IsClosed Y)
    {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime] (hh : IsHom p)
    (hle : vanishingIdeal k (cone ξ Y) ≤ p) (hne : ∃ v ∈ zeroLocus k p, v ≠ 0) {d : ℕ}
    (hd : p.height + d + 1 = Fintype.card σ) :
    topologicalKrullDim (zeroSet ξ p) = d := by
  have := Standard.isClosedImmersion_of_isImmersion G.sch.hom hξ.hom
  refine le_antisymm ?_ (le_topologicalKrullDim_zeroSet hξ hi hY hh hle hne hd)
  by_contra hlt
  have h1 : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (zeroSet ξ p) := by
    have h2 := lt_of_not_ge hlt
    rcases h3 : topologicalKrullDim (zeroSet ξ p) with _ | e
    · rw [h3] at h2; exact absurd h2 (not_lt_bot)
    · rw [h3] at h2
      have h4 : (d : ℕ∞) < e := WithBot.coe_lt_coe.mp h2
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast Order.add_one_le_of_lt h4)
  have h5 := height_cone_add_le hξ (isClosed_zeroSet p) h1
  rw [vanishingIdeal_cone_zeroSet hξ hi hY hh hle hne, ← hd] at h5
  have h6 : p.height ≠ ⊤ := fun h => by simp [h] at hd
  rw [← ENat.natCast_toNat h6] at h5
  norm_cast at h5
  omega

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- **Small points are dense** in the zero set of a homogeneous prime ideal in which they are
dense in homogeneous coordinates. -/
theorem zeroSet_subset_closure (hξ : L.Generates ξ)
    (hi : IsImmersion (prod.lift G.sch.hom hξ.hom)) {Y : Set G.sch.left} (hY : IsClosed Y)
    {p : Ideal (MvPolynomial σ k)} (hh : IsHom p) (hle : vanishingIdeal k (cone ξ Y) ≤ p)
    {T : ℝ} (hs : Small p T) :
    zeroSet ξ p ⊆ closure (image '' {x : G.Point k | image x ∈ zeroSet ξ p ∧
      weilHeight ξ x ≤ T}) := by
  have := Standard.isClosedImmersion_of_isImmersion G.sch.hom hξ.hom
  refine closed_subset_of_points (isClosed_zeroSet p) isClosed_closure fun x hx => ?_
  by_contra hxc
  obtain ⟨n, P, hP, hPx, hPS⟩ := exists_form_separating hξ isClosed_closure hxc
  have hPp : P ∉ p := fun h => hPx ((mem_zeroSet hξ hh x).mp hx P h)
  obtain ⟨v, hv, hv0, hPv, hvT⟩ := hs n P hP hPp
  obtain ⟨x', hx', c, hc, rfl⟩ := exists_mem_zeroSet hξ hi hY hh hle hv hv0
  have hS : image x' ∈ closure (image '' {x : G.Point k | image x ∈ zeroSet ξ p ∧
      weilHeight ξ x ≤ T}) := by
    refine subset_closure ⟨x', ⟨hx', ?_⟩, rfl⟩
    refine le_trans (le_of_eq ?_) hvT
    exact (Arith.projectiveHeight_mul (Set.finite_range _) hc).symm
  refine hPv ?_
  change aeval (c • projCoords ξ x') P = 0
  rw [aeval_smul_of_isHomogeneous hP]
  exact mul_eq_zero_of_right _ (hPS x' hS)

end SectionConjecture.Phase2.MinimalProducts
