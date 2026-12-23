import SectionConjecture.Masser.S8.Poincare.Unif
import OAI.NumberTheory.ShaAV.AV.Basic
import OAI.NumberTheory.ShaAV.PV.Biforms
import OAI.NumberTheory.ShaAV.PV.Sub

/-!
# S8b (iii). Embedded abelian varieties as openai/math point-set abelian varieties

An abelian `ProjGroup` `E` gives an `SAV.AV` (`toAV`): points `E.G`, coordinates the
normalized homogeneous coordinates (first nonzero coordinate `1`, for a fixed order on `σ`),
`cut` from closedness of the image, and regular addition and negation from the complete
systems of laws. The Zariski topology of `toAV` is induced from `ℙ^σ` (`top_eq`), so closed
and irreducible subsets correspond (`isClosed_iff`, `isIrreducible_iff`).
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial

namespace SectionConjecture.Masser.S8b

noncomputable section

open SectionConjecture.Masser.S8a

variable {σ : Type} [Fintype σ]

/-! ## Normalized coordinates -/

variable (σ) in
/-- A fixed linear order on `σ`. -/
@[instance_reducible] def lo : LinearOrder σ :=
  LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective

attribute [local instance] lo

open Classical in
theorem nonempty_rep (x : PS σ) : (Finset.univ.filter fun i => x.rep i ≠ 0).Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (PS.rep_ne_zero x)
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

open Classical in
/-- The first index at which the coordinates of `x` do not vanish. -/
def first (x : PS σ) : σ :=
  (Finset.univ.filter fun i => x.rep i ≠ 0).min' (nonempty_rep x)

open Classical in
theorem rep_first_ne_zero (x : PS σ) : x.rep (first x) ≠ 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (nonempty_rep x))).2

open Classical in
theorem rep_eq_zero_of_lt_first (x : PS σ) {j : σ} (hj : j < first x) : x.rep j = 0 := by
  by_contra h
  exact absurd hj (not_lt.mpr (Finset.min'_le _ j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))

/-- Normalized homogeneous coordinates. -/
def ncoord (x : PS σ) : σ → ℂ := fun i => x.rep i / x.rep (first x)

theorem normalized_ncoord (x : PS σ) : SAV.PV.Normalized (ncoord x) :=
  ⟨first x, div_self (rep_first_ne_zero x), fun j hj => by
    simp [ncoord, rep_eq_zero_of_lt_first x hj]⟩

theorem ncoord_eq_smul (x : PS σ) : ncoord x = (x.rep (first x))⁻¹ • x.rep := by
  funext i
  simp [ncoord, div_eq_inv_mul]

theorem ncoord_ne_zero (x : PS σ) : ncoord x ≠ 0 := (normalized_ncoord x).ne_zero

theorem mk_ncoord (x : PS σ) : PS.mk (ncoord x) (ncoord_ne_zero x) = x := by
  have h : PS.mk x.rep (PS.rep_ne_zero x) = x := Projectivization.mk_rep (K := ℂ) (V := σ → ℂ) x
  refine Eq.trans ((PS.mk_eq_mk_iff _ _).mpr
    ⟨Units.mk0 (x.rep (first x))⁻¹ (inv_ne_zero (rep_first_ne_zero x)), ?_⟩) h
  rw [ncoord_eq_smul]
  rfl

theorem ncoord_injective : Function.Injective (ncoord : PS σ → σ → ℂ) := fun x y h => by
  rw [← mk_ncoord x, ← mk_ncoord y]
  congr 1

theorem ncoord_mk {u : σ → ℂ} (hu : SAV.PV.Normalized u) :
    ncoord (PS.mk u hu.ne_zero) = u := by
  obtain ⟨a, ha⟩ := PS.exists_rep_eq_smul (x := PS.mk u hu.ne_zero) rfl
  refine (normalized_ncoord _).ext hu fun i j => ?_
  rw [ncoord_eq_smul, ha]
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
  ring

theorem eval_ncoord_eq_zero_iff {p : MvPolynomial σ ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    (x : PS σ) : eval (ncoord x) p = 0 ↔ eval x.rep p = 0 := by
  rw [ncoord_eq_smul, Masser.Hilbert.eval_smul_of_isHomogeneous hp, mul_eq_zero]
  simp [rep_first_ne_zero x]

/-! ## The point-set projective variety -/

variable (E : ProjGroup σ) (hE : E.IsAbelian)

/-- The image of `E` as an `SAV.PV`. -/
abbrev toPV : SAV.PV where
  pts := E.G
  ι := σ
  coord x := ncoord (E.ι x)
  coord_injective := ncoord_injective.comp E.injective
  normalized x := normalized_ncoord _
  cut := by
    intro u hu hv
    have hy : PS.mk u hu.ne_zero ∈ Set.range E.ι := by
      by_contra hy
      obtain ⟨p, n, hp, hpy, hps⟩ := exists_form_of_isOpen hE.isOpen_compl hy
      refine hpy ?_
      rw [eval_rep_eq_zero_iff hp]
      refine hv n p hp fun x => ?_
      rw [eval_ncoord_eq_zero_iff hp]
      by_contra h
      exact hps _ h ⟨x, rfl⟩
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, by rw [hx, ncoord_mk hu]⟩

theorem toPV_coord (x : E.G) : (toPV E hE).coord x = ncoord (E.ι x) := rfl

/-- The Zariski topology of `toPV` is induced from `ℙ^σ`. -/
theorem top_eq : (toPV E hE).top = TopologicalSpace.induced E.ι inferInstance := by
  change TopologicalSpace.generateFrom
      {s | ∃ d f, f ∈ (toPV E hE).forms d ∧ s = Function.support f} =
    TopologicalSpace.induced E.ι (TopologicalSpace.generateFrom
      {U | ∃ (p : MvPolynomial σ ℂ) (n : ℕ), p.IsHomogeneous n ∧ U = {x | eval x.rep p ≠ 0}})
  rw [induced_generateFrom_eq]
  congr 1
  ext s
  constructor
  · rintro ⟨d, f, hf, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (toPV E hE).mem_forms.mp hf
    refine ⟨{y | eval y.rep p ≠ 0}, ⟨p, d, hp, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.mem_support]
    change ¬_ ↔ ¬eval (ncoord (E.ι x)) p = 0
    rw [eval_ncoord_eq_zero_iff hp]
  · rintro ⟨_, ⟨p, n, hp, rfl⟩, rfl⟩
    refine ⟨n, (toPV E hE).ev p, (toPV E hE).ev_mem hp, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.mem_support]
    change ¬_ ↔ ¬eval (ncoord (E.ι x)) p = 0
    rw [eval_ncoord_eq_zero_iff hp]

theorem isClosed_iff {s : Set E.G} : (toPV E hE).IsClosed s ↔ IsClosed (E.ι '' s) := by
  change @IsClosed _ (toPV E hE).top s ↔ _
  rw [top_eq, isClosed_induced_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have : E.ι '' (E.ι ⁻¹' t) = Set.range E.ι ∩ t := by
      rw [Set.image_preimage_eq_range_inter]
    rw [this]
    exact hE.inter ht
  · intro h
    exact ⟨_, h, Set.preimage_image_eq _ E.injective⟩

theorem isIrreducible_iff {s : Set E.G} :
    @IsIrreducible _ (toPV E hE).top s ↔ IsIrreducible (E.ι '' s) := by
  let : TopologicalSpace E.G := (toPV E hE).top
  have hc : Continuous E.ι := by
    rw [continuous_iff_le_induced]
    exact (top_eq E hE).le
  constructor
  · intro h
    exact h.image _ hc.continuousOn
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨_, ⟨x, hx, rfl⟩⟩ := h.nonempty
      exact ⟨x, hx⟩
    · rw [isPreirreducible_iff_isClosed_union_isClosed]
      intro z₁ z₂ hz₁ hz₂ hsub
      have h₁ := (isClosed_iff E hE).mp hz₁
      have h₂ := (isClosed_iff E hE).mp hz₂
      have himg : E.ι '' s ⊆ E.ι '' z₁ ∪ E.ι '' z₂ := by
        rintro _ ⟨x, hx, rfl⟩
        rcases hsub hx with h | h
        · exact Or.inl ⟨x, h, rfl⟩
        · exact Or.inr ⟨x, h, rfl⟩
      rcases (isPreirreducible_iff_isClosed_union_isClosed.mp h.isPreirreducible) _ _ h₁ h₂
        himg with h | h
      · refine Or.inl fun x hx => ?_
        obtain ⟨y, hy, he⟩ := h ⟨x, hx, rfl⟩
        exact E.injective he ▸ hy
      · refine Or.inr fun x hx => ?_
        obtain ⟨y, hy, he⟩ := h ⟨x, hx, rfl⟩
        exact E.injective he ▸ hy

/-! ## Regularity of the laws -/

/-- The bidegree weight on `σ ⊕ τ`. -/
abbrev biw (σ τ : Type) : σ ⊕ τ → ℕ × ℕ :=
  Sum.elim (fun _ => ((1 : ℕ), (0 : ℕ))) fun _ => ((0 : ℕ), (1 : ℕ))

theorem weight_biw {τ : Type} [Fintype τ] (m : σ ⊕ τ →₀ ℕ) :
    Finsupp.weight (biw σ τ) m = (∑ i, m (Sum.inl i), ∑ j, m (Sum.inr j)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- Bihomogeneous polynomials of bidegree `(D, D)` are forms on the Segre product. -/
theorem bihom_mem_forms (X Y : SAV.PV) {H : MvPolynomial (X.ι ⊕ Y.ι) ℂ} {D : ℕ}
    (hH : H.IsWeightedHomogeneous (biw X.ι Y.ι) (D, D)) :
    (fun z : X × Y => eval (Sum.elim (X.coord z.1) (Y.coord z.2)) H) ∈ (X.prod Y).forms D := by
  have hsum : (fun z : X × Y => eval (Sum.elim (X.coord z.1) (Y.coord z.2)) H) =
      ∑ m ∈ H.support, fun z : X × Y => H.coeff m *
        ((∏ i, X.coord z.1 i ^ m (Sum.inl i)) * ∏ j, Y.coord z.2 j ^ m (Sum.inr j)) := by
    funext z
    rw [Finset.sum_apply, eval_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    rw [Finset.prod_subset (Finset.subset_univ m.support) ?_, Fintype.prod_sum_type]
    · rfl
    · intro k _ hk
      rw [Finsupp.notMem_support_iff.mp hk, pow_zero]
  rw [hsum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hw := hH (mem_support_iff.mp hm)
  rw [weight_biw, Prod.mk.injEq] at hw
  have h1 : (fun x : X => ∏ i, X.coord x i ^ m (Sum.inl i)) ∈ X.forms D := by
    refine X.mem_forms.mpr ⟨∏ i, MvPolynomial.X i ^ m (Sum.inl i), ?_, ?_⟩
    · have := IsHomogeneous.prod Finset.univ (fun i => (MvPolynomial.X i : MvPolynomial X.ι ℂ) ^
        m (Sum.inl i)) (fun i => m (Sum.inl i)) fun i _ => isHomogeneous_X_pow _ _
      rwa [hw.1] at this
    · funext x
      simp [SAV.PV.ev_apply]
  have h2 : (fun y : Y => ∏ j, Y.coord y j ^ m (Sum.inr j)) ∈ Y.forms D := by
    refine Y.mem_forms.mpr ⟨∏ j, MvPolynomial.X j ^ m (Sum.inr j), ?_, ?_⟩
    · have := IsHomogeneous.prod Finset.univ (fun j => (MvPolynomial.X j : MvPolynomial Y.ι ℂ) ^
        m (Sum.inr j)) (fun j => m (Sum.inr j)) fun j _ => isHomogeneous_X_pow _ _
      rwa [hw.2] at this
    · funext y
      simp [SAV.PV.ev_apply]
  exact Submodule.smul_mem _ (H.coeff m) (SAV.PV.prod_mem X Y h1 h2)

/-- A complete system of forms gives a regular map. -/
theorem reg_of_isLocalMap {τ : Type} [Fintype τ] {E' : ProjGroup τ} (hE' : E'.IsAbelian)
    {P : ℂ → Prop} {d : ℕ} {f : E.G → E'.G} (hf : IsLocalMap P d E.ι E'.ι f) :
    (toPV E hE).Reg (toPV E' hE') f := by
  let := lo τ
  obtain ⟨J, _, F, -, hhom, hcov, hrep⟩ := hf
  intro x₀
  obtain ⟨j, hj⟩ := hcov x₀
  have hscale : ∀ x i, eval (ncoord (E.ι x)) (F j i) =
      ((E.ι x).rep (first (E.ι x)))⁻¹ ^ d * eval (E.ι x).rep (F j i) := fun x i => by
    rw [ncoord_eq_smul, Masser.Hilbert.eval_smul_of_isHomogeneous (hhom j i)]
  -- the value of the system at `x` is a multiple of the normalized coordinates of `f x`
  have hval : ∀ x, (fun i => eval (ncoord (E.ι x)) (F j i)) =
      eval (ncoord (E.ι x)) (F j (first (E'.ι (f x)))) • ncoord (E'.ι (f x)) := by
    intro x
    by_cases h0 : (fun i => eval (E.ι x).rep (F j i)) = 0
    · funext i
      have := congrFun h0
      simp only [Pi.zero_apply] at this
      simp [hscale, this]
    · have hfx := hrep x j h0
      obtain ⟨a, ha⟩ := PS.exists_rep_eq_smul hfx
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, hscale, ncoord, ha, Units.smul_def,
        Pi.smul_apply, smul_eq_mul]
      have ha0 : (a : ℂ) ≠ 0 := a.ne_zero
      have hf0 : eval (E.ι x).rep (F j (first (E'.ι (f x)))) ≠ 0 := by
        have := rep_first_ne_zero (E'.ι (f x))
        rw [ha, Units.smul_def, Pi.smul_apply, smul_eq_mul] at this
        exact right_ne_zero_of_mul this
      field_simp
  refine ⟨d, fun x => eval (ncoord (E.ι x)) (F j (first (E'.ι (f x)))), ?_, fun i => ?_⟩
  · have h1 := hval x₀
    intro h
    have h' : eval (ncoord (E.ι x₀)) (F j (first (E'.ι (f x₀)))) = 0 := h
    rw [h', zero_smul] at h1
    apply hj
    funext i
    have := congrFun h1 i
    rw [hscale] at this
    simpa [rep_first_ne_zero (E.ι x₀)] using this
  · refine (toPV E hE).mem_forms.mpr ⟨F j i, hhom j i, funext fun x => ?_⟩
    rw [SAV.PV.ev_apply]
    have := congrFun (hval x) i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [Pi.mul_apply, Function.comp_apply]
    exact this

/-- A complete system of bihomogeneous laws gives a regular map on the product. -/
theorem reg_of_isLocalLaw {P : ℂ → Prop}
    (hf : IsLocalLaw P E.ι E.ι fun x y => E.ι (x + y)) :
    ((toPV E hE).prod (toPV E hE)).Reg (toPV E hE) fun z => z.1 + z.2 := by
  obtain ⟨J, _, a, b, F, -, hhom, hcov, hrep⟩ := hf
  rintro ⟨x₀, y₀⟩
  obtain ⟨j, hj⟩ := hcov x₀ y₀
  let l := first (E.ι x₀)
  let l' := first (E.ι y₀)
  -- balance the bidegree to `(a + b, a + b)`
  let G : σ → MvPolynomial (σ ⊕ σ) ℂ := fun i =>
    F j i * MvPolynomial.X (Sum.inl l) ^ b * MvPolynomial.X (Sum.inr l') ^ a
  have hG : ∀ i, (G i).IsWeightedHomogeneous (biw σ σ) (a + b, a + b) := by
    intro i
    have h1 := ((hhom j i).mul ((isWeightedHomogeneous_X ℂ (biw σ σ) (Sum.inl l)).pow b)).mul
      ((isWeightedHomogeneous_X ℂ (biw σ σ) (Sum.inr l')).pow a)
    convert h1 using 1
    simp [biw, add_comm]
  let c : E.G → ℂ := fun x => ((E.ι x).rep (first (E.ι x)))⁻¹
  have hscale : ∀ x y i, eval (Sum.elim (ncoord (E.ι x)) (ncoord (E.ι y))) (F j i) =
      (c x ^ a * c y ^ b) * eval (Sum.elim (E.ι x).rep (E.ι y).rep) (F j i) := fun x y i => by
    rw [ncoord_eq_smul, ncoord_eq_smul, eval_sumElim_smul (hhom j i)]
  let ev2 : E.G → E.G → σ → ℂ := fun x y i =>
    eval (Sum.elim (ncoord (E.ι x)) (ncoord (E.ι y))) (F j i)
  have hval : ∀ x y, ev2 x y = ev2 x y (first (E.ι (x + y))) • ncoord (E.ι (x + y)) := by
    intro x y
    by_cases h0 : (fun i => eval (Sum.elim (E.ι x).rep (E.ι y).rep) (F j i)) = 0
    · funext i
      have := congrFun h0
      simp only [Pi.zero_apply] at this
      simp [ev2, hscale, this]
    · have hfx := hrep x y j h0
      obtain ⟨u, hu⟩ := PS.exists_rep_eq_smul hfx
      have hu0 : (u : ℂ) ≠ 0 := u.ne_zero
      have hf0 : eval (Sum.elim (E.ι x).rep (E.ι y).rep) (F j (first (E.ι (x + y)))) ≠ 0 := by
        have := rep_first_ne_zero (E.ι (x + y))
        rw [hu, Units.smul_def, Pi.smul_apply, smul_eq_mul] at this
        exact right_ne_zero_of_mul this
      funext i
      simp only [ev2, Pi.smul_apply, smul_eq_mul, hscale, ncoord, hu, Units.smul_def,
        Pi.smul_apply, smul_eq_mul]
      field_simp
  have hGe : ∀ x y i, eval (Sum.elim (ncoord (E.ι x)) (ncoord (E.ι y))) (G i) =
      ev2 x y i * (ncoord (E.ι x) l ^ b * ncoord (E.ι y) l' ^ a) := fun x y i => by
    simp only [G, map_mul, map_pow, eval_X, Sum.elim_inl, Sum.elim_inr, ev2]
    ring
  refine ⟨a + b, fun z => ev2 z.1 z.2 (first (E.ι (z.1 + z.2))) *
    (ncoord (E.ι z.1) l ^ b * ncoord (E.ι z.2) l' ^ a), ?_, fun i => ?_⟩
  · have hl : ncoord (E.ι x₀) l = 1 := div_self (rep_first_ne_zero _)
    have hl' : ncoord (E.ι y₀) l' = 1 := div_self (rep_first_ne_zero _)
    simp only [hl, hl', one_pow, mul_one]
    intro h
    have h1 := hval x₀ y₀
    rw [h, zero_smul] at h1
    apply hj
    funext i
    have := congrFun h1 i
    simp only [ev2, hscale, Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff'] at this
    simpa [c, rep_first_ne_zero] using this
  · have hmem := bihom_mem_forms (toPV E hE) (toPV E hE) (hG i)
    convert hmem using 1
    funext z
    change _ = eval (Sum.elim (ncoord (E.ι z.1)) (ncoord (E.ι z.2))) (G i)
    rw [hGe, Pi.mul_apply, Function.comp_apply]
    change _ * ncoord (E.ι (z.1 + z.2)) i = _
    have := congrFun (hval z.1 z.2) i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    ring

/-- The point-set abelian variety of an abelian `ProjGroup`. -/
abbrev toAV : SAV.AV where
  toPV := toPV E hE
  add := E.grp
  irred := by
    change @IrreducibleSpace _ (toPV E hE).top
    rw [@irreducibleSpace_def _ (toPV E hE).top]
    exact (isIrreducible_iff E hE (s := Set.univ)).mpr (by
      rw [Set.image_univ]
      exact E.isIrreducible)
  reg_add := reg_of_isLocalLaw E hE E.addLaw
  reg_neg := by
    obtain ⟨d, hd⟩ := E.negLaw
    exact reg_of_isLocalMap E hE hE hd

end

end SectionConjecture.Masser.S8b
