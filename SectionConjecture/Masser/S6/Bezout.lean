import SectionConjecture.Masser.S6.Bezout.DimThm

/-!
# S6b. Degrees of components of intersections with hypersurfaces

* `Masser.PS.sum_deg_components_le` (Masser, Lemma 3; Masser–Wüstholz 1983, Ch. 2, Thm II;
  Heintz 1983, Thm 1; Fulton, Ex. 8.4.6): for `S` irreducible closed and forms `f` of degree
  `≤ D`, the `e`-dimensional components of `S ∩ Z(f)` have total degree `≤ deg S · D^(dim S - e)`;
* `Masser.PS.sum_deg_components_le_deg`, `Masser.PS.card_le_deg`: the components of top
  dimension of a closed set have total degree (and number) at most its degree.

## Proofs

*Additivity* (`Masser.S6b.sum_deg_le_deg_sUnion`). If `Y` is irreducible, `U` closed,
`Y ⊄ U` and the form `g` of degree `n` vanishes on `U` but not on `Y`, then
`H(U ∪ Y, ν) ≥ H(U, ν) + H(Y, ν - n)`: the forms vanishing on `U ∪ Y` are those vanishing on
both, and the multiples of `g` give `H(Y, ν - n)` independent classes modulo `I(Y)` which lie
in `I(U)`. For distinct irreducible closed sets of one dimension `d` this gives
`∑ deg Yᵢ ≤ deg ⋃ Yᵢ`.

*One hypersurface* (`Masser.S6b.sum_deg_le_mul_deg`). If `S` is irreducible of dimension
`r ≥ 1` and `p` is a form of degree `n ≥ 1` not vanishing on `S`, every component of `S ∩ Z(p)`
has dimension `r - 1` (`dim_sub_one_le_dim_of_isComponentOf`), and
`H(S ∩ Z(p), ν) ≤ H(S, ν) - H(S, ν - n)`, whose leading term is `n deg S ν^(r-1)/(r-1)!`.
With additivity, the components have total degree `≤ n deg S`.

*Induction* on `dim S`. If some `p ∈ f` does not vanish on `S`, each `e`-dimensional component
`Y` of `S ∩ Z(f)` lies in a component `W` of `S ∩ Z(p)`, of dimension `dim S - 1`, and is a
component of `W ∩ Z(f)`.
-/

open scoped SectionConjecture.Masser.Hilbert

open MvPolynomial SectionConjecture.Masser.Hilbert Filter Topology TopologicalSpace

noncomputable section

namespace SectionConjecture.Masser.S6b

open PS

variable {σ : Type} [Fintype σ]

/-! ## Hilbert functions: monotonicity and unions -/

theorem hilbertFn_mono {S T : Set (PS σ)} (h : S ⊆ T) (ν : ℕ) :
    hilbertFn S ν ≤ hilbertFn T ν :=
  LinearMap.finrank_le_finrank_of_surjective (f := Submodule.factor (vanishing_anti h ν))
    (Submodule.factor_surjective _)

theorem hilbertFn_empty (ν : ℕ) : hilbertFn (∅ : Set (PS σ)) ν = 0 := by
  have h : vanishing (∅ : Set (PS σ)) ν = ⊤ :=
    eq_top_iff.mpr fun _ _ => mem_vanishing.mpr fun _ hx => hx.elim
  have hsum := Submodule.finrank_quotient_add_finrank (vanishing (∅ : Set (PS σ)) ν)
  rw [h, finrank_top] at hsum
  change Module.finrank ℂ (_ ⧸ vanishing (∅ : Set (PS σ)) ν) = 0
  rw [h]
  omega

theorem vanishing_union (U Y : Set (PS σ)) (ν : ℕ) :
    vanishing (U ∪ Y) ν = vanishing U ν ⊓ vanishing Y ν := by
  refine le_antisymm (le_inf (vanishing_anti Set.subset_union_left ν)
    (vanishing_anti Set.subset_union_right ν)) fun w hw => mem_vanishing.mpr fun x hx => ?_
  rcases hx with hx | hx
  · exact mem_vanishing.mp (Submodule.mem_inf.mp hw).1 x hx
  · exact mem_vanishing.mp (Submodule.mem_inf.mp hw).2 x hx

theorem finrank_quotient_inf_add {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A B : Submodule ℂ V) :
    Module.finrank ℂ (V ⧸ A ⊓ B) + Module.finrank ℂ (V ⧸ A ⊔ B) =
      Module.finrank ℂ (V ⧸ A) + Module.finrank ℂ (V ⧸ B) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h2 := Submodule.finrank_quotient_add_finrank A
  have h3 := Submodule.finrank_quotient_add_finrank B
  have h4 := Submodule.finrank_quotient_add_finrank (A ⊓ B)
  have h5 := Submodule.finrank_quotient_add_finrank (A ⊔ B)
  omega

theorem hilbertFn_union_le (U Y : Set (PS σ)) (ν : ℕ) :
    hilbertFn (U ∪ Y) ν ≤ hilbertFn U ν + hilbertFn Y ν := by
  have := finrank_quotient_inf_add (vanishing U ν) (vanishing Y ν)
  rw [hilbertFn, vanishing_union]
  change _ ≤ Module.finrank ℂ (_ ⧸ vanishing U ν) + Module.finrank ℂ (_ ⧸ vanishing Y ν)
  omega

theorem hilbertFn_sUnion_le (T : Finset (Set (PS σ))) (ν : ℕ) :
    hilbertFn (⋃₀ (T : Set (Set (PS σ)))) ν ≤ ∑ Y ∈ T, hilbertFn Y ν := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [hilbertFn_empty]
  | insert Y T hY ih =>
    rw [Finset.coe_insert, Set.sUnion_insert, Finset.sum_insert hY, Set.union_comm]
    exact (hilbertFn_union_le _ _ ν).trans (by omega)

/-- Adding an irreducible set to a set on which a form `g` vanishes, but not on it. -/
theorem hilbertFn_union_add_le {U Y : Set (PS σ)} (hY : IsPreirreducible Y)
    {g : MvPolynomial σ ℂ} {n : ℕ} (hg : g.IsHomogeneous n) (hgU : ∀ x ∈ U, eval x.rep g = 0)
    (hne : ¬Y ⊆ zeroLocus {g}) {ν : ℕ} (hν : n ≤ ν) :
    hilbertFn U ν + hilbertFn Y (ν - n) ≤ hilbertFn (U ∪ Y) ν := by
  set A := vanishing U ν
  set B := vanishing Y ν
  have hdim := finrank_quotient_inf_add A B
  let μ : homogeneousSubmodule σ ℂ (ν - n) →ₗ[ℂ] homogeneousSubmodule σ ℂ ν :=
    LinearMap.codRestrict _ ((LinearMap.mulLeft ℂ g).comp (homogeneousSubmodule σ ℂ _).subtype)
      fun w => by
        have := hg.mul w.2
        rw [show n + (ν - n) = ν by omega] at this
        exact this
  let φ := B.mkQ ∘ₗ μ
  let π := B.factor (le_sup_right : B ≤ A ⊔ B)
  have hker : LinearMap.ker φ = vanishing Y (ν - n) := by
    ext w
    simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, B, mem_vanishing]
    constructor
    · intro h
      exact eval_eq_zero_of_mul hY hg w.2 hne h
    · intro h x hx
      change eval x.rep (g * w) = 0
      rw [map_mul, h x hx, mul_zero]
  have hrange : LinearMap.range φ ≤ LinearMap.ker π := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    change Submodule.factor _ (B.mkQ (μ w)) = 0
    rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine Submodule.mem_sup_left (mem_vanishing.mpr fun x hx => ?_)
    change eval x.rep (g * w) = 0
    rw [map_mul, hgU x hx, zero_mul]
  have h1 := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.mpr (Submodule.factor_surjective _), finrank_top] at h1
  have h2 : Module.finrank ℂ (LinearMap.range φ) = hilbertFn Y (ν - n) := by
    rw [← (LinearMap.quotKerEquivRange φ).finrank_eq, hilbertFn, hker]
  have h3 := Submodule.finrank_mono hrange
  have h4 : hilbertFn (U ∪ Y) ν = Module.finrank ℂ (homogeneousSubmodule σ ℂ ν ⧸ A ⊓ B) := by
    rw [hilbertFn, vanishing_union]
  rw [h4]
  change Module.finrank ℂ (homogeneousSubmodule σ ℂ ν ⧸ A) + _ ≤ _
  omega

theorem hilbertFn_monotone {S : Set (PS σ)} (hS : IsIrreducible S) : Monotone (hilbertFn S) := by
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨i, hi⟩ := exists_rep_ne_zero x
  refine monotone_nat_of_le_succ fun ν => ?_
  have hne : ¬S ⊆ zeroLocus {X i} := fun h => hi (by
    simpa using mem_zeroLocus_singleton.mp (h hx))
  have := hilbertFn_inter_add_le hS.isPreirreducible (isHomogeneous_X ℂ i) hne
    (ν := ν + 1) (by omega)
  rw [Nat.add_sub_cancel] at this
  omega

/-! ## Dimension and degree -/

omit [Fintype σ] in
theorem dim_le_of_le {S : Set (PS σ)} {f : ℕ → ℕ} {Q : Polynomial ℚ} {N e : ℕ}
    (he : Q.natDegree ≤ e) (hQ : ∀ ν ≥ N, (f ν : ℚ) = Q.eval (ν : ℚ))
    (h : ∀ ν ≥ N, hilbertFn S ν ≤ f ν) : dim S ≤ e := by
  show growth (hilbertFn S) ≤ e
  exact growth_le_of_eventually_le (Q := Q.map (algebraMap ℚ ℝ))
    ((Polynomial.natDegree_map _).le.trans he) fun ν hν =>
      (Nat.cast_le.mpr (h ν hν)).trans (eval_map_real hQ hν).le

theorem dim_mono {S T : Set (PS σ)} (h : S ⊆ T) : dim S ≤ dim T := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [Set.subset_empty_iff.mp h]
  obtain ⟨P, N, hP⟩ := exists_hilbertPoly' T
  rw [dim_eq_natDegree hT hP]
  exact dim_le_of_le le_rfl hP fun ν _ => hilbertFn_mono h ν

theorem deg_empty : deg (∅ : Set (PS σ)) = 0 := by
  simp [deg, hilbertFn_empty]

theorem deg_nonneg (S : Set (PS σ)) : 0 ≤ deg S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [deg_empty]
  obtain ⟨n, -, h⟩ := exists_deg_eq S hS
  rw [h]
  positivity

theorem one_le_deg {S : Set (PS σ)} (hS : S.Nonempty) : 1 ≤ deg S := by
  obtain ⟨n, hn, h⟩ := exists_deg_eq S hS
  rw [h]
  exact_mod_cast hn

/-- The normalised Hilbert function, shifted by `c`, tends to the degree. -/
theorem tendsto_deg_shift {S : Set (PS σ)} (hS : S.Nonempty) (c : ℕ) :
    Tendsto (fun ν : ℕ => ((dim S).factorial : ℝ) * hilbertFn S (ν - c) / (ν : ℝ) ^ dim S)
      atTop (𝓝 (deg S)) := by
  obtain ⟨P, N, hP⟩ := exists_hilbertPoly' S
  set P' := P.comp (Polynomial.X - Polynomial.C (c : ℚ))
  have hlin : (Polynomial.X - Polynomial.C (c : ℚ)).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C _
  have hdeg : P'.natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hlin, mul_one]
  have hlc : P'.leadingCoeff = P.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by omega), Polynomial.leadingCoeff_X_sub_C, one_pow,
      mul_one]
  have hP' : ∀ ν ≥ N + c, ((fun ν => hilbertFn S (ν - c)) ν : ℚ) = P'.eval (ν : ℚ) := by
    intro ν hν
    simp only [P', Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [hP (ν - c) (by omega), Nat.cast_sub (by omega)]
  have ht := (tendsto_div_pow (f := fun ν => hilbertFn S (ν - c)) hP').const_mul
    (P.natDegree.factorial : ℝ)
  rw [hdeg, hlc, ← deg_eq_leadingCoeff hS hP] at ht
  rw [dim_eq_natDegree hS hP]
  exact ht.congr fun ν => (mul_div_assoc _ _ _).symm

theorem tendsto_deg {S : Set (PS σ)} (hS : S.Nonempty) :
    Tendsto (fun ν : ℕ => ((dim S).factorial : ℝ) * hilbertFn S ν / (ν : ℝ) ^ dim S)
      atTop (𝓝 (deg S)) := by
  simpa using tendsto_deg_shift hS 0

theorem deg_le_deg_of_subset {A B : Set (PS σ)} (hA : A.Nonempty) (h : A ⊆ B)
    (hd : dim A = dim B) : deg A ≤ deg B := by
  have hB := tendsto_deg (hA.mono h)
  rw [← hd] at hB
  refine le_of_tendsto_of_tendsto' (tendsto_deg hA) hB fun ν => ?_
  gcongr
  exact_mod_cast hilbertFn_mono h ν

/-- A proper closed irreducible subset of an irreducible closed set has smaller dimension. -/
theorem dim_lt_of_ssubset {S Y : Set (PS σ)} (hS : IsClosed S) (hi : IsIrreducible S)
    (hYc : IsClosed Y) (hYi : IsIrreducible Y) (hYS : Y ⊆ S) (hne : Y ≠ S) : dim Y < dim S := by
  obtain ⟨s, hsS, hsY⟩ : ∃ s ∈ S, s ∉ Y := by
    by_contra! h
    exact hne (subset_antisymm hYS h)
  obtain ⟨S', hS', rfl⟩ := isClosed_iff.mp hYc
  obtain ⟨g, hg, hgs⟩ : ∃ g ∈ S', eval s.rep g ≠ 0 := by
    by_contra! h
    exact hsY h
  obtain ⟨m, hm⟩ := hS' g hg
  have hne' : ¬S ⊆ zeroLocus {g} := fun h => hgs (mem_zeroLocus_singleton.mp (h hsS))
  have hsub : zeroLocus S' ⊆ S ∩ zeroLocus {g} := fun x hx =>
    ⟨hYS hx, mem_zeroLocus_singleton.mpr (hx g hg)⟩
  rcases Nat.eq_zero_or_pos (dim S) with h0 | h0
  · exfalso
    obtain ⟨P, N, hP⟩ := exists_hilbertPoly' S
    have hP0 : P.natDegree = 0 := by rw [← dim_eq_natDegree hi.nonempty hP, h0]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hP0] at hP
    have h1 := hilbertFn_inter_add_le hi.isPreirreducible hm hne' (ν := N + m) (by omega)
    have e1 := hP (N + m) (by omega)
    have e2 := hP (N + m - m) (by omega)
    simp only [Polynomial.eval_C] at e1 e2
    have e3 : hilbertFn S (N + m) = hilbertFn S (N + m - m) := by exact_mod_cast e1.trans e2.symm
    have h2 := one_le_hilbertFn (hYi.nonempty.mono hsub) (N + m)
    omega
  · exact (dim_mono hsub).trans_lt (dim_inter_lt S hS hi g m hm hne' h0)

/-! ## Components -/

instance instNoetherianSpace : NoetherianSpace (PS σ) := by
  apply ((noetherianSpace_TFAE (PS σ)).out 1 2).mpr
  have hf : ∀ Z₁ Z₂ : Closeds (PS σ), Z₁ < Z₂ →
      vanishingIdeal (Z₂ : Set (PS σ)) < vanishingIdeal (Z₁ : Set (PS σ)) := by
    intro Z₁ Z₂ h
    refine lt_of_le_of_ne (vanishingIdeal_anti h.le) fun heq => h.ne (Closeds.ext ?_)
    rw [← zeroLocus_vanishingIdeal Z₁.isClosed, ← zeroLocus_vanishingIdeal Z₂.isClosed, heq]
  exact Subrelation.wf (fun {a b} h => hf a b h)
    (InvImage.wf (fun Z : Closeds (PS σ) => vanishingIdeal (Z : Set (PS σ))) wellFounded_gt)

theorem exists_isComponentOf_superset {K W : Set (PS σ)} (hW : IsClosed W) (hK : IsIrreducible K)
    (hKW : K ⊆ W) : ∃ K', K ⊆ K' ∧ IsComponentOf K' W := by
  obtain ⟨S, hSf, hSc, hSi, hWS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hW
  have hS : ∀ L, IsIrreducible L → L ⊆ W → ∃ t ∈ S, L ⊆ t := fun L hL hLW => by
    obtain ⟨z, hz, hLz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hL) hSf.toFinset
      (fun z hz => hSc z (hSf.mem_toFinset.mp hz)) (by rw [hSf.coe_toFinset, ← hWS]; exact hLW)
    exact ⟨z, hSf.mem_toFinset.mp hz, hLz⟩
  have hne : {t ∈ S | K ⊆ t}.Nonempty := by
    obtain ⟨t, ht, hKt⟩ := hS K hK hKW
    exact ⟨t, ht, hKt⟩
  obtain ⟨t, ht⟩ := (hSf.subset (Set.sep_subset _ _)).exists_maximal hne
  refine ⟨t, ht.1.2, fun x hx => hWS ▸ Set.mem_sUnion_of_mem hx ht.1.1, hSi t ht.1.1,
    hSc t ht.1.1, ?_⟩
  intro K' htK' hK'W hK'i
  obtain ⟨t', ht', hK't'⟩ := hS K' hK'i hK'W
  have : t' ⊆ t := ht.2 ⟨ht', ht.1.2.trans (htK'.trans hK't')⟩ (htK'.trans hK't')
  exact subset_antisymm (hK't'.trans this) htK'

omit [Fintype σ] in
theorem eq_of_isComponentOf_subset {Y Y' Z : Set (PS σ)} (hY : IsComponentOf Y Z)
    (hY' : IsComponentOf Y' Z) (h : Y ⊆ Y') : Y = Y' :=
  (hY.2.2.2 Y' h hY'.1 hY'.2.1).symm

/-! ## Additivity -/

/-- For pairwise non-nested irreducible closed sets, the Hilbert functions add up (up to a
shift) to at most the Hilbert function of the union. -/
theorem exists_sum_hilbertFn_le (T : Finset (Set (PS σ)))
    (hT : ∀ Y ∈ T, IsIrreducible Y ∧ IsClosed Y)
    (hnest : ∀ Y ∈ T, ∀ Y' ∈ T, Y ⊆ Y' → Y = Y') :
    ∃ c, ∀ ν ≥ c, ∑ Y ∈ T, hilbertFn Y (ν - c) ≤
      hilbertFn (⋃₀ (T : Set (Set (PS σ)))) ν := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, fun ν _ => by simp⟩
  | insert Y T hY ih =>
    obtain ⟨c, hc⟩ := ih (fun Z hZ => hT Z (Finset.mem_insert_of_mem hZ))
      (fun Z hZ Z' hZ' => hnest Z (Finset.mem_insert_of_mem hZ) Z' (Finset.mem_insert_of_mem hZ'))
    obtain ⟨hYi, -⟩ := hT Y (Finset.mem_insert_self Y T)
    set U := ⋃₀ (T : Set (Set (PS σ)))
    have hUc : IsClosed U :=
      T.finite_toSet.isClosed_sUnion fun Z hZ => (hT Z (Finset.mem_insert_of_mem hZ)).2
    have hYU : ¬Y ⊆ U := by
      intro h
      obtain ⟨Z, hZ, hYZ⟩ := (isIrreducible_iff_sUnion_isClosed.mp hYi) T
        (fun Z hZ => (hT Z (Finset.mem_insert_of_mem hZ)).2) h
      have := hnest Y (Finset.mem_insert_self Y T) Z (Finset.mem_insert_of_mem hZ) hYZ
      exact hY (this ▸ hZ)
    obtain ⟨y, hyY, hyU⟩ := Set.not_subset.mp hYU
    obtain ⟨S', hS', hUS'⟩ := isClosed_iff.mp hUc
    rw [hUS'] at hyU
    obtain ⟨g, hg, hgy⟩ : ∃ g ∈ S', eval y.rep g ≠ 0 := by
      by_contra! h
      exact hyU h
    obtain ⟨n, hn⟩ := hS' g hg
    have hgU : ∀ x ∈ U, eval x.rep g = 0 := fun x hx => (hUS' ▸ hx : x ∈ zeroLocus S') g hg
    have hne : ¬Y ⊆ zeroLocus {g} := fun h => hgy (mem_zeroLocus_singleton.mp (h hyY))
    refine ⟨max c n, fun ν hν => ?_⟩
    rw [Finset.sum_insert hY, Finset.coe_insert, Set.sUnion_insert, Set.union_comm]
    have h1 : hilbertFn Y (ν - max c n) ≤ hilbertFn Y (ν - n) :=
      hilbertFn_monotone hYi (by omega)
    have h2 : ∑ Z ∈ T, hilbertFn Z (ν - max c n) ≤ ∑ Z ∈ T, hilbertFn Z (ν - c) :=
      Finset.sum_le_sum fun Z hZ =>
        hilbertFn_monotone (hT Z (Finset.mem_insert_of_mem hZ)).1 (by omega)
    have h3 := hc ν (by omega)
    have h4 := hilbertFn_union_add_le hYi.isPreirreducible hn hgU hne (ν := ν) (by omega)
    change _ ≤ hilbertFn (U ∪ Y) ν
    omega

/-- **Additivity of degrees** (Hartshorne I.7.6(b)): for distinct irreducible closed sets of
dimension `d` (none containing another), the union has dimension `d` and degree at least the
sum of the degrees. -/
theorem sum_deg_le_deg_sUnion (T : Finset (Set (PS σ)))
    (hT : ∀ Y ∈ T, IsIrreducible Y ∧ IsClosed Y)
    (hnest : ∀ Y ∈ T, ∀ Y' ∈ T, Y ⊆ Y' → Y = Y') {d : ℕ} (hd : ∀ Y ∈ T, dim Y = d)
    (hne : T.Nonempty) :
    dim (⋃₀ (T : Set (Set (PS σ)))) = d ∧
      ∑ Y ∈ T, deg Y ≤ deg (⋃₀ (T : Set (Set (PS σ)))) := by
  classical
  set D := ⋃₀ (T : Set (Set (PS σ)))
  obtain ⟨Y₀, hY₀⟩ := hne
  have hDne : D.Nonempty := (hT Y₀ hY₀).1.nonempty.mono (Set.subset_sUnion_of_mem hY₀)
  have hdim : dim D = d := by
    refine le_antisymm ?_ (hd Y₀ hY₀ ▸ dim_mono (Set.subset_sUnion_of_mem hY₀))
    have hpoly := fun Y : Set (PS σ) => exists_hilbertPoly' Y
    choose P N hP using hpoly
    refine dim_le_of_le (f := fun ν => ∑ Y ∈ T, hilbertFn Y ν) (Q := ∑ Y ∈ T, P Y)
      (N := T.sup N) ?_ ?_ fun ν _ => hilbertFn_sUnion_le T ν
    · refine Polynomial.natDegree_sum_le_of_forall_le T P fun Y hY => ?_
      rw [← dim_eq_natDegree (hT Y hY).1.nonempty (hP Y), hd Y hY]
    · intro ν hν
      push_cast
      rw [Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun Y hY => hP Y ν ((Finset.le_sup hY).trans hν)
  refine ⟨hdim, ?_⟩
  obtain ⟨c, hc⟩ := exists_sum_hilbertFn_le T hT hnest
  have hY : ∀ Y ∈ T, Tendsto (fun ν : ℕ => (d.factorial : ℝ) * hilbertFn Y (ν - c) / (ν : ℝ) ^ d)
      atTop (𝓝 (deg Y)) := fun Y hY => by
    have := tendsto_deg_shift (hT Y hY).1.nonempty c
    rwa [hd Y hY] at this
  have hsum := tendsto_finsetSum T hY
  have hD := tendsto_deg hDne
  rw [hdim] at hD
  refine le_of_tendsto_of_tendsto hsum hD (eventually_atTop.mpr ⟨c, fun ν hν => ?_⟩)
  simp only
  rw [← Finset.sum_div, ← Finset.mul_sum]
  gcongr
  exact_mod_cast hc ν hν

/-! ## One hypersurface -/

/-- `P(X) - P(X - c)` has degree `deg P - 1` and leading coefficient `c · deg P · lc P`. -/
theorem sub_comp_X_sub_C {P : Polynomial ℚ} {c : ℚ} (hc : c ≠ 0) (hP : 1 ≤ P.natDegree) :
    (P - P.comp (Polynomial.X - Polynomial.C c)).natDegree = P.natDegree - 1 ∧
      (P - P.comp (Polynomial.X - Polynomial.C c)).leadingCoeff =
        c * P.natDegree * P.leadingCoeff := by
  obtain ⟨t, ht⟩ : ∃ t, P.natDegree = t + 1 := ⟨P.natDegree - 1, by omega⟩
  set Q := P - P.comp (Polynomial.X - Polynomial.C c)
  have hcomp : (P.comp (Polynomial.X - Polynomial.C c)).coeff t =
      P.coeff t - c * (t + 1) * P.coeff (t + 1) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, ht]
    rw [← Polynomial.coe_compRingHom_apply, map_sum]
    simp only [Polynomial.coe_compRingHom_apply, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.coeff_X_add_C_pow,
        Polynomial.coeff_X_add_C_pow]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
        show t + 1 - t = 1 by omega, pow_one, Nat.choose_succ_self_right]
      push_cast
      ring
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.coeff_X_add_C_pow,
        Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, mul_zero, mul_zero]
  have hQt : Q.coeff t = c * (t + 1) * P.leadingCoeff := by
    rw [Polynomial.coeff_sub, hcomp, Polynomial.leadingCoeff, ht]
    ring
  have hlc0 : P.leadingCoeff ≠ 0 := by
    intro h
    rw [Polynomial.leadingCoeff_eq_zero] at h
    rw [h, Polynomial.natDegree_zero] at ht
    omega
  have hQt0 : Q.coeff t ≠ 0 := by
    rw [hQt]
    exact mul_ne_zero (mul_ne_zero hc (by positivity)) hlc0
  have hQ0 : Q ≠ 0 := fun h => hQt0 (by rw [h, Polynomial.coeff_zero])
  have hP0 : P ≠ 0 := fun h => hlc0 (by rw [h, Polynomial.leadingCoeff_zero])
  have hlin : (Polynomial.X - Polynomial.C c).natDegree = 1 := Polynomial.natDegree_X_sub_C _
  have hcd : (P.comp (Polynomial.X - Polynomial.C c)).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hlin, mul_one]
  have hlt : Q.natDegree < P.natDegree := by
    refine Polynomial.natDegree_lt_natDegree hQ0 (Polynomial.degree_sub_lt_left ?_ hP0 ?_)
    · rw [Polynomial.degree_eq_natDegree hP0, Polynomial.degree_eq_natDegree, hcd]
      intro h
      rw [h, Polynomial.natDegree_zero] at hcd
      omega
    · rw [Polynomial.leadingCoeff_comp (by omega), Polynomial.leadingCoeff_X_sub_C, one_pow,
        mul_one]
  have hQdeg : Q.natDegree = t :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by omega) hQt0
  refine ⟨by omega, ?_⟩
  rw [Polynomial.leadingCoeff, hQdeg, hQt, ht]
  push_cast
  ring

/-- **Bézout for one hypersurface**: the components of `S ∩ Z(p)` have total degree at most
`deg p · deg S`. -/
theorem sum_deg_le_mul_deg {S : Set (PS σ)} (hS : IsClosed S) (hi : IsIrreducible S)
    {p : MvPolynomial σ ℂ} {n : ℕ} (hp : p.IsHomogeneous n) (hn : 1 ≤ n)
    (hne : ¬S ⊆ zeroLocus {p}) (hdim : 0 < dim S) (𝒲 : Finset (Set (PS σ)))
    (h𝒲 : ∀ W ∈ 𝒲, IsComponentOf W (S ∩ zeroLocus {p})) :
    ∑ W ∈ 𝒲, deg W ≤ n * deg S := by
  rcases 𝒲.eq_empty_or_nonempty with rfl | h𝒲ne
  · simpa using mul_nonneg (Nat.cast_nonneg n) (deg_nonneg S)
  have hlt := dim_inter_lt S hS hi p n hp hne hdim
  have hWd : ∀ W ∈ 𝒲, dim W = dim S - 1 := fun W hW =>
    le_antisymm (by have := dim_mono (h𝒲 W hW).1; omega)
      (dim_sub_one_le_dim_of_isComponentOf hS hi hp (h𝒲 W hW))
  obtain ⟨hDdim, hsum⟩ := sum_deg_le_deg_sUnion 𝒲
    (fun W hW => ⟨(h𝒲 W hW).2.1, (h𝒲 W hW).2.2.1⟩)
    (fun W hW W' hW' h => eq_of_isComponentOf_subset (h𝒲 W hW) (h𝒲 W' hW') h) hWd h𝒲ne
  set D := ⋃₀ (𝒲 : Set (Set (PS σ)))
  have hDsub : D ⊆ S ∩ zeroLocus {p} := Set.sUnion_subset fun W hW => (h𝒲 W hW).1
  obtain ⟨W₀, hW₀⟩ := h𝒲ne
  have hDne : D.Nonempty := (h𝒲 W₀ hW₀).2.1.nonempty.mono (Set.subset_sUnion_of_mem hW₀)
  refine hsum.trans ?_
  -- the Hilbert polynomial of `S`
  obtain ⟨P, N, hP⟩ := exists_hilbertPoly' S
  have hr := dim_eq_natDegree hi.nonempty hP
  have hdegS := deg_eq_leadingCoeff hi.nonempty hP
  obtain ⟨hQd, hQl⟩ := sub_comp_X_sub_C (P := P) (c := (n : ℚ)) (by positivity) (by omega)
  set Q := P - P.comp (Polynomial.X - Polynomial.C (n : ℚ))
  have hmono := hilbertFn_monotone hi
  have hQ : ∀ ν ≥ N + n, ((fun ν => hilbertFn S ν - hilbertFn S (ν - n)) ν : ℚ) =
      Q.eval (ν : ℚ) := by
    intro ν hν
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [Nat.cast_sub (hmono (by omega)), hP ν (by omega), hP (ν - n) (by omega),
      Nat.cast_sub (by omega)]
  have ht := (tendsto_div_pow (f := fun ν => hilbertFn S ν - hilbertFn S (ν - n)) hQ).const_mul
    ((dim S - 1).factorial : ℝ)
  rw [hQd, hQl, ← hr] at ht
  have hD := tendsto_deg hDne
  rw [hDdim] at hD
  have hlim : ((dim S - 1).factorial : ℝ) * ((n : ℚ) * (dim S : ℚ) * P.leadingCoeff : ℚ) =
      n * deg S := by
    rw [hdegS, ← hr]
    obtain ⟨r, hr'⟩ : ∃ r, dim S = r + 1 := ⟨dim S - 1, by omega⟩
    rw [hr', Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    ring
  rw [hlim] at ht
  refine le_of_tendsto_of_tendsto hD ht (eventually_atTop.mpr ⟨n, fun ν hν => ?_⟩)
  simp only
  rw [← mul_div_assoc]
  gcongr
  have h1 := hilbertFn_inter_add_le hi.isPreirreducible hp hne hν
  have h2 := hilbertFn_mono hDsub ν
  have h3 := hmono (show ν - n ≤ ν by omega)
  exact_mod_cast (show hilbertFn D ν ≤ hilbertFn S ν - hilbertFn S (ν - n) by omega)

end SectionConjecture.Masser.S6b

namespace SectionConjecture.Masser.PS

open S6b

variable {σ : Type} [Fintype σ]

/-- The induction behind `sum_deg_components_le`, on `r = dim S`. -/
theorem sum_deg_components_le_aux (D : ℕ) (hD : 1 ≤ D) (f : Finset (MvPolynomial σ ℂ))
    (hf : ∀ p ∈ f, ∃ n ≤ D, p.IsHomogeneous n) (e : ℕ) :
    ∀ r, ∀ S : Set (PS σ), dim S = r → IsClosed S → IsIrreducible S →
      ∀ T : Finset (Set (PS σ)), (∀ Z ∈ T, IsComponentOf Z (S ∩ zeroLocus f) ∧ dim Z = e) →
        ∑ Z ∈ T, deg Z ≤ deg S * (D : ℝ) ^ (r - e) := by
  classical
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro S hr hS hi T hT
  rcases T.eq_empty_or_nonempty with rfl | ⟨Y₀, hY₀⟩
  · simpa using mul_nonneg (deg_nonneg S) (pow_nonneg (Nat.cast_nonneg D) _)
  have hYS : ∀ Y ∈ T, Y ⊆ S := fun Y hY x hx => ((hT Y hY).1.1 hx).1
  by_cases hre : r ≤ e
  · have hsub : T ⊆ {S} := by
      intro Y hY
      rw [Finset.mem_singleton]
      by_contra hne
      have := dim_lt_of_ssubset hS hi (hT Y hY).1.2.2.1 (hT Y hY).1.2.1 (hYS Y hY) hne
      have := (hT Y hY).2
      omega
    calc ∑ Z ∈ T, deg Z ≤ ∑ Z ∈ {S}, deg Z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => deg_nonneg _
      _ = deg S * (D : ℝ) ^ (r - e) := by
          rw [Finset.sum_singleton, show r - e = 0 by omega, pow_zero, mul_one]
  replace hre := lt_of_not_ge hre
  obtain ⟨⟨hY₀sub, hY₀i, -, hY₀max⟩, hY₀e⟩ := hT Y₀ hY₀
  -- some equation does not vanish on `S`
  obtain ⟨p, hpf, hpS⟩ : ∃ p ∈ f, ¬S ⊆ zeroLocus {p} := by
    by_contra! h
    have hSf : S ⊆ S ∩ zeroLocus (f : Set (MvPolynomial σ ℂ)) := fun x hx =>
      ⟨hx, fun q hq => mem_zeroLocus_singleton.mp (h q hq hx)⟩
    have := hY₀max S (hYS Y₀ hY₀) hSf hi
    rw [← this] at hY₀e
    omega
  obtain ⟨n, hnD, hp⟩ := hf p hpf
  have hYp : ∀ Y ∈ T, Y ⊆ S ∩ zeroLocus {p} := fun Y hY x hx =>
    ⟨hYS Y hY hx, mem_zeroLocus_singleton.mpr (((hT Y hY).1.1 hx).2 p hpf)⟩
  have hn : 1 ≤ n := by
    by_contra hn0
    have hn0 : n = 0 := by omega
    subst hn0
    obtain ⟨y, hy⟩ := hY₀i.nonempty
    apply hpS
    intro x _
    have h1 := eval_smul_of_isHomogeneous hp (0 : ℂ) x.rep
    have h2 := eval_smul_of_isHomogeneous hp (0 : ℂ) y.rep
    rw [zero_smul, pow_zero, one_mul] at h1 h2
    rw [mem_zeroLocus_singleton, ← h1, h2]
    exact mem_zeroLocus_singleton.mp (hYp Y₀ hY₀ hy).2
  have hSp : IsClosed (S ∩ zeroLocus {p}) := hS.inter (isClosed_zeroLocus_singleton hp)
  -- a component of `S ∩ Z(p)` through each `Y`
  have hW : ∀ Y ∈ T, ∃ W, Y ⊆ W ∧ IsComponentOf W (S ∩ zeroLocus {p}) := fun Y hY =>
    exists_isComponentOf_superset hSp (hT Y hY).1.2.1 (hYp Y hY)
  choose! W' hYW hW' using hW
  set 𝒲 := T.image W'
  have h𝒲 : ∀ W ∈ 𝒲, IsComponentOf W (S ∩ zeroLocus {p}) := fun W hW => by
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hW
    exact hW' Y hY
  have hlt := dim_inter_lt S hS hi p n hp hpS (by omega)
  have hWd : ∀ W ∈ 𝒲, dim W = r - 1 := fun W hW => by
    have h1 := dim_mono (h𝒲 W hW).1
    have h2 := dim_sub_one_le_dim_of_isComponentOf hS hi hp (h𝒲 W hW)
    omega
  have hfib : ∀ W ∈ 𝒲, ∑ Y ∈ T with W' Y = W, deg Y ≤ deg W * (D : ℝ) ^ (r - 1 - e) := by
    intro W hW
    obtain ⟨-, hWi, hWc, -⟩ := h𝒲 W hW
    refine ih (r - 1) (by omega) W (hWd W hW) hWc hWi _ fun Y hY => ?_
    rw [Finset.mem_filter] at hY
    obtain ⟨⟨hYsub, hYi, hYc, hYmax⟩, hYe⟩ := hT Y hY.1
    refine ⟨⟨fun x hx => ⟨hY.2 ▸ hYW Y hY.1 hx, (hYsub hx).2⟩, hYi, hYc, ?_⟩, hYe⟩
    intro Z' hYZ' hZ' hZ'i
    refine hYmax Z' hYZ' (fun x hx => ⟨?_, (hZ' hx).2⟩) hZ'i
    exact ((h𝒲 W hW).1 (hZ' hx).1).1
  have hbez := sum_deg_le_mul_deg hS hi hp hn hpS (by omega) 𝒲 h𝒲
  have hDS : (n : ℝ) * deg S ≤ D * deg S :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hnD) (deg_nonneg S)
  calc ∑ Y ∈ T, deg Y = ∑ W ∈ 𝒲, ∑ Y ∈ T with W' Y = W, deg Y :=
        (Finset.sum_fiberwise_of_maps_to (fun Y hY => Finset.mem_image_of_mem W' hY) _).symm
    _ ≤ ∑ W ∈ 𝒲, deg W * (D : ℝ) ^ (r - 1 - e) := Finset.sum_le_sum hfib
    _ = (∑ W ∈ 𝒲, deg W) * (D : ℝ) ^ (r - 1 - e) := (Finset.sum_mul _ _ _).symm
    _ ≤ (D * deg S) * (D : ℝ) ^ (r - 1 - e) := by gcongr; exact hbez.trans hDS
    _ = deg S * (D : ℝ) ^ (r - e) := by
        rw [show r - e = r - 1 - e + 1 by omega, pow_succ]
        ring

/-- **Masser, Lemma 3** (Masser–Wüstholz 1983, Ch. 2, Thm II; Heintz 1983, Thm 1; Fulton,
Ex. 8.4.6). -/
theorem sum_deg_components_le (S : Set (PS σ)) (hS : IsClosed S) (hi : IsIrreducible S)
    (D : ℕ) (hD : 1 ≤ D) (f : Finset (MvPolynomial σ ℂ))
    (hf : ∀ p ∈ f, ∃ n ≤ D, p.IsHomogeneous n) (e : ℕ) (T : Finset (Set (PS σ)))
    (hT : ∀ Z ∈ T, IsComponentOf Z (S ∩ zeroLocus f) ∧ dim Z = e) :
    ∑ Z ∈ T, deg Z ≤ deg S * (D : ℝ) ^ (dim S - e) :=
  sum_deg_components_le_aux D hD f hf e (dim S) S rfl hS hi T hT

/-- The components of top dimension of a closed set have total degree at most its degree. -/
theorem sum_deg_components_le_deg (Z : Set (PS σ)) (_hZ : IsClosed Z)
    (T : Finset (Set (PS σ))) (hT : ∀ Y ∈ T, IsComponentOf Y Z ∧ dim Y = dim Z) :
    ∑ Y ∈ T, deg Y ≤ deg Z := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simpa using deg_nonneg Z
  obtain ⟨hdim, hsum⟩ := sum_deg_le_deg_sUnion T
    (fun Y hY => ⟨(hT Y hY).1.2.1, (hT Y hY).1.2.2.1⟩)
    (fun Y hY Y' hY' h => eq_of_isComponentOf_subset (hT Y hY).1 (hT Y' hY').1 h)
    (fun Y hY => (hT Y hY).2)
    hTne
  obtain ⟨Y₀, hY₀⟩ := hTne
  refine hsum.trans (deg_le_deg_of_subset
    ((hT Y₀ hY₀).1.2.1.nonempty.mono (Set.subset_sUnion_of_mem hY₀))
    (Set.sUnion_subset fun Y hY => (hT Y hY).1.1) hdim)

/-- The number of components of top dimension of a closed set is at most its degree. -/
theorem card_le_deg (Z : Set (PS σ)) (hZ : IsClosed Z)
    (T : Finset (Set (PS σ))) (hT : ∀ Y ∈ T, IsComponentOf Y Z ∧ dim Y = dim Z) :
    (T.card : ℝ) ≤ deg Z := by
  refine le_trans ?_ (sum_deg_components_le_deg Z hZ T hT)
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact Finset.sum_le_sum fun Y hY => one_le_deg (hT Y hY).1.2.1.nonempty

end SectionConjecture.Masser.PS
