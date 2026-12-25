import SectionConjecture.AbelianVarieties.FormalCoordinates
import SectionConjecture.Foundations.MvFormalGroupMap
import SectionConjecture.AbelianVarieties.PointTrace
import SectionConjecture.PartI.UnramifiedReduction
import SectionConjecture.PartI.DifferentTower
import SectionConjecture.PartI.HenselLift
import SectionConjecture.Standard.SplitPlace
import OAI.NumberTheory.Transcendence.Deep.Et.Integral
import OAI.NumberTheory.Transcendence.Deep.RZ.Basic

/-!
# The coordinates of the group trace

Lemma 2.2 (`intnorms.tex`, lines 174–181): if `P ∈ A(M)` reduces to zero and has coordinates `w`,
the coordinates of the group trace `Tr_{M/E} P` are `S(1)`, where
`S(T) = ∑^F_τ T τ(w)` is the formal sum over the `E`-embeddings `τ : M → ℂ_p`. So, if every
coefficient of `S(T)` is divisible by `p^n`, the trace is zero modulo `p^n`.

* `MvFormalGroup.foldr_addVia_comm`: iterated formal sums of tuples without constant term commute
  with ring maps that commute with one formal sum, such as maps of coefficients
  (`MvFormalGroup.map_addVia`) and `T ↦ ϖ T` (`MvFormalGroup.rescale_addVia`).
* `GoodModel.FormalCoordinates.coord_list_sum`: over a power series ring, the coordinates of a
  sum of points are the iterated formal sum of their coordinates (`coord_add`).
* `exists_evalHom`: the evaluation `S[[T]] → R` at an element that is nilpotent in `R`.
* `sum_pointMap_mk_eq_zero`: the statement over `O_{ℂ_p}`, for any finite family of points that
  reduce to zero.
* `reductionMod_pointTrace_eq_zero_of_foldr`: the statement of Lemma 2.2, lines 174–181, with
  `S(T)` written out.

The series `S(T)` cannot be evaluated at `T = 1` directly. The proof writes `τ(w) = ϖ u_τ` with
`|ϖ| < 1` and `u_τ` integral, sums the points with coordinates `T u_τ` over `O_{ℂ_p}[[T]]`, and
evaluates at `T = ϖ` in `O_{ℂ_p}/p^n`, where `ϖ` is nilpotent.
-/

noncomputable section

open IsLocalRing MvPowerSeries

namespace SectionConjecture

/-! ### Iterated formal sums -/

namespace MvFormalGroup

variable {R S : Type*} [CommRing R] [CommRing S] {g : ℕ} (F : MvFormalGroup R g)

/-- The iterated formal sum of tuples without constant term has no constant term. -/
theorem constantCoeff_foldr_addVia {τ : Type*} (φ : R →+* S)
    (L : List (Fin g → MvPowerSeries τ S)) (hL : ∀ v ∈ L, ∀ i, constantCoeff (v i) = 0)
    (j : Fin g) : constantCoeff (L.foldr (F.addVia φ) 0 j) = 0 := by
  induction L generalizing j with
  | nil => simp
  | cons v L ih =>
    exact constantCoeff_subst₂ (f := (F.law j).map φ)
      (by rw [constantCoeff_map, F.constantCoeff_law, map_zero])
      (hL v List.mem_cons_self) (ih fun v' hv' => hL v' (List.mem_cons_of_mem _ hv'))

/-- A ring map that commutes with the formal sum of tuples without constant term commutes with
iterated formal sums. -/
theorem foldr_addVia_comm {S' τ τ' : Type*} [CommRing S'] (φ : R →+* S) (φ' : R →+* S')
    (Θ : MvPowerSeries τ S →+* MvPowerSeries τ' S')
    (hΘ : ∀ a b : Fin g → MvPowerSeries τ S, (∀ i, constantCoeff (a i) = 0) →
      (∀ i, constantCoeff (b i) = 0) → ∀ j,
        Θ (F.addVia φ a b j) = F.addVia φ' (fun i => Θ (a i)) (fun i => Θ (b i)) j)
    (L : List (Fin g → MvPowerSeries τ S)) (hL : ∀ v ∈ L, ∀ i, constantCoeff (v i) = 0)
    (j : Fin g) :
    Θ (L.foldr (F.addVia φ) 0 j) = (L.map fun v i => Θ (v i)).foldr (F.addVia φ') 0 j := by
  induction L generalizing j with
  | nil => simp
  | cons v L ih =>
    have hL' : ∀ v' ∈ L, ∀ i, constantCoeff (v' i) = 0 :=
      fun v' hv' => hL v' (List.mem_cons_of_mem _ hv')
    rw [List.foldr_cons, hΘ _ _ (hL v List.mem_cons_self) (F.constantCoeff_foldr_addVia φ L hL'),
      List.map_cons, List.foldr_cons]
    congr 1
    exact funext (ih hL')

/-- Mapping the coefficients commutes with the formal sum. -/
theorem map_addVia {S' τ : Type*} [CommRing S'] (φ : R →+* S) (κ : S →+* S')
    (a b : Fin g → MvPowerSeries τ S) (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (j : Fin g) :
    (F.addVia φ a b j).map κ =
      F.addVia (κ.comp φ) (fun i => (a i).map κ) (fun i => (b i).map κ) j := by
  simp only [addVia]
  rw [map_subst₂ κ _ ha hb, MvPowerSeries.map_map]

/-- The substitution `T ↦ c T` commutes with the formal sum. -/
theorem rescale_addVia {τ : Type*} (φ : R →+* S) (c : τ → S) (a b : Fin g → MvPowerSeries τ S)
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (j : Fin g) :
    rescale c (F.addVia φ a b j) =
      F.addVia φ (fun i => rescale c (a i)) (fun i => rescale c (b i)) j := by
  have h : ∀ s : Fin 2 × Fin g, constantCoeff (![a, b] s.1 s.2) = 0 := by
    rintro ⟨s, i⟩
    fin_cases s
    · exact ha i
    · exact hb i
  simp only [addVia, subst₂]
  rw [rescale_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h)
    (HasSubst.smul_X c)]
  congr 1
  funext ⟨s, i⟩
  fin_cases s <;> simp [rescale_eq_subst]

end MvFormalGroup

/-! ### Coordinates of a sum of points -/

section CoordSum

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} {𝒜 : A.GoodModel O}
  (χ : 𝒜.FormalCoordinates)

/-- **The coordinates of a sum of points** over a power series ring `S[[T]]`, with structure map
`O → S → S[[T]]`: if the coordinates of the points have no constant term, the coordinates of
their sum are the iterated formal sum of their coordinates (`coord_add`, applied to the
substitution of the coordinates into the law). -/
theorem _root_.SAV.AbVar.GoodModel.FormalCoordinates.coord_list_sum {σ S : Type} [Finite σ]
    [CommRing S] [HenselianLocalRing S] (ψ : O →+* S) [IsLocalHom ψ]
    (xs : List (𝒜.formalKernel ((MvPowerSeries.C (σ := σ) (R := S)).comp ψ)))
    (hxs : ∀ x ∈ xs, ∀ i, constantCoeff (χ.coord _ x i : MvPowerSeries σ S) = 0)
    (j : Fin χ.dim) :
    (χ.coord _ xs.sum j : MvPowerSeries σ S) =
      (xs.map fun x i => (χ.coord _ x i : MvPowerSeries σ S)).foldr (χ.law.addVia ψ) 0 j := by
  induction xs generalizing j with
  | nil => simp [χ.coord_zero]
  | cons x xs ih =>
    have hxs' : ∀ y ∈ xs, ∀ i, constantCoeff (χ.coord _ y i : MvPowerSeries σ S) = 0 :=
      fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    have hL : ∀ v ∈ xs.map fun x i => (χ.coord _ x i : MvPowerSeries σ S),
        ∀ i, constantCoeff (v i) = 0 := by
      intro v hv
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      exact hxs' y hy
    let a : Fin 2 × Fin χ.dim → MvPowerSeries σ S := fun s =>
      ![fun i => (χ.coord _ x i : MvPowerSeries σ S),
        (xs.map fun x i => (χ.coord _ x i : MvPowerSeries σ S)).foldr (χ.law.addVia ψ) 0] s.1 s.2
    have ha : HasSubst a := hasSubst_of_constantCoeff_zero (by
      rintro ⟨s, i⟩
      fin_cases s
      · exact hxs x List.mem_cons_self i
      · exact χ.law.constantCoeff_foldr_addVia ψ _ hL i)
    let Φ : MvPowerSeries (Fin 2 × Fin χ.dim) O →+* MvPowerSeries σ S :=
      (substAlgHom ha).toRingHom.comp (MvPowerSeries.map ψ)
    have hC : Φ.comp MvPowerSeries.C = (MvPowerSeries.C (σ := σ) (R := S)).comp ψ :=
      RingHom.ext fun r => by
        simp [Φ, MvPowerSeries.map_C, coe_substAlgHom]
    have hX : ∀ i, Φ (X ((0 : Fin 2), i)) = χ.coord _ x i := fun i => by
      simp only [Φ, RingHom.coe_comp, Function.comp_apply, MvPowerSeries.map_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom, subst_X ha, a]
      rfl
    have hY : ∀ i, Φ (X ((1 : Fin 2), i)) = χ.coord _ xs.sum i := fun i => by
      simp only [Φ, RingHom.coe_comp, Function.comp_apply, MvPowerSeries.map_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom, subst_X ha, a]
      exact (ih hxs' i).symm
    rw [List.sum_cons, χ.coord_add _ x xs.sum Φ hC hX hY j]
    change substAlgHom ha ((χ.law.law j).map ψ) = _
    rw [coe_substAlgHom]
    rfl

end CoordSum

/-! ### The trace -/

section Trace

open CpExt

variable (p : ℕ) [Fact p.Prime]

/-- An element of `O_{ℂ_p}` of norm at most `|p|^n` is divisible by `p^n`. -/
theorem mem_span_pow_of_norm_le {x : PadicComplexInt p} {n : ℕ}
    (h : ‖(x : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ n) : x ∈ Ideal.span {(p : PadicComplexInt p) ^ n} := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Ideal.mem_span_singleton']
  refine ⟨⟨(x : ℂ_[p]) / (p : ℂ_[p]) ^ n, ?_⟩, ?_⟩
  · rw [Standard.mem_padicComplexInt_iff, norm_div, norm_pow]
    exact div_le_one_of_le₀ h (by positivity)
  · apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    exact div_mul_cancel₀ _ (pow_ne_zero n hp0)

/-- Finitely many elements of the open unit disc of `ℂ_p` are multiples of one of them, with
integral cofactors. -/
theorem exists_mul_of_norm_lt_one {ι : Type*} [Finite ι] (f : ι → ℂ_[p]) (hf : ∀ i, ‖f i‖ < 1) :
    ∃ ϖ : PadicComplexInt p, ‖(ϖ : ℂ_[p])‖ < 1 ∧
      ∀ i, ∃ u : PadicComplexInt p, f i = (ϖ : ℂ_[p]) * u := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, by simp, fun i => isEmptyElim i⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => ‖f i‖
  refine ⟨⟨f i₀, (Standard.mem_padicComplexInt_iff _).2 (hf i₀).le⟩, hf i₀, fun i => ?_⟩
  by_cases h0 : f i₀ = 0
  · refine ⟨0, ?_⟩
    have : ‖f i‖ ≤ 0 := by simpa [h0] using hi₀ i
    simp [norm_le_zero_iff.1 this]
  · refine ⟨⟨f i / f i₀, (Standard.mem_padicComplexInt_iff _).2 ?_⟩, ?_⟩
    · rw [norm_div]
      exact div_le_one_of_le₀ (hi₀ i) (norm_nonneg _)
    · change f i = f i₀ * (f i / f i₀)
      rw [mul_div_cancel₀ _ h0]

/-- **Evaluation at a nilpotent element.** For a local map `π : S → R` to a local ring and
`ϖ ∈ S` with `π(ϖ)` nilpotent, the evaluation `S[[T]] → R` at `T = ϖ` is a local ring map. It
kills every `f` whose rescaling `f(ϖ T)` has all its coefficients in the kernel of `π`, since it
sends `f` to `∑_d π(f_d ϖ^d)`, a finite sum. -/
theorem exists_evalHom {S R : Type*} [CommRing S] [CommRing R] [IsLocalRing R] (π : S →+* R)
    [IsLocalHom π] (ϖ : S) (hnil : IsNilpotent (π ϖ)) :
    ∃ ev : MvPowerSeries Unit S →+* R, IsLocalHom ev ∧ (∀ r, ev (MvPowerSeries.C r) = π r) ∧
      ev (MvPowerSeries.X ()) = π ϖ ∧
      ∀ f, (∀ d, π (coeff d (rescale (fun _ : Unit => ϖ) f)) = 0) → ev f = 0 := by
  have hsub : HasSubst (fun _ : Unit => (MvPowerSeries.C (π ϖ) : MvPowerSeries Unit R)) :=
    hasSubst_of_constantCoeff_nilpotent fun _ => by rw [constantCoeff_C]; exact hnil
  let ev : MvPowerSeries Unit S →+* R := (constantCoeff (σ := Unit) (R := R)).comp
    ((substAlgHom hsub).toRingHom.comp (MvPowerSeries.map π))
  have ev_C (r : S) : ev (MvPowerSeries.C r) = π r := by
    simp [ev, MvPowerSeries.map_C, coe_substAlgHom]
  have ev_X : ev (MvPowerSeries.X ()) = π ϖ := by
    simp only [ev, RingHom.coe_comp, Function.comp_apply, MvPowerSeries.map_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom, subst_X hsub, constantCoeff_C]
  refine ⟨ev, isLocalHom_of_map_X ev ?_ ?_, ev_C, ev_X, fun f hf => ?_⟩
  · have h : ev.comp MvPowerSeries.C = π := RingHom.ext ev_C
    rw [h]
    infer_instance
  · intro _
    rw [ev_X]
    obtain ⟨k, hk⟩ := hnil
    exact (maximalIdeal.isMaximal _).isPrime.mem_of_pow_mem k (by rw [hk]; exact zero_mem _)
  · simp only [ev, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_substAlgHom, constantCoeff_subst hsub, coeff_map, smul_eq_mul,
      map_finsuppProd, map_pow, constantCoeff_C]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    have h := hf d
    rw [coeff_rescale, map_mul, map_finsuppProd] at h
    simp only [map_pow] at h
    rw [mul_comm]
    exact h

/-- **The reduction of a sum of points modulo `p^n`** (Lemma 2.2, `intnorms.tex`,
lines 174–181). Let `Q_t ∈ 𝒜(O_{ℂ_p})`, for `t` in a list, be points that reduce to zero, with
coordinates `a_t` in the open unit disc. If every coefficient of `S(T) = ∑^F_t T a_t` is divisible
by `p^n`, then `∑_t Q_t` is zero modulo `p^n`. Here `F` is the law of the coordinates, with
coefficients mapped to `ℂ_p` by `φ`.

Proof. Write `a_t = ϖ u_t` with `|ϖ| < 1` and `u_t` integral (`exists_mul_of_norm_lt_one`). Over
`O_{ℂ_p}[[T]]`, the points `Q'_t` with coordinates `T u_t` have a sum with coordinates
`c(T) = ∑^F_t T u_t` (`coord_list_sum`), and `c(ϖ T) = S(T)`. The evaluation
`ev : O_{ℂ_p}[[T]] → O_{ℂ_p}/p^n` at `T = ϖ`, defined since `ϖ` is nilpotent there, sends `Q'_t`
to the reduction of `Q_t` (`coord_map`), and `c` to `∑_d c_d ϖ^d = 0`, since the `c_d ϖ^d` are the
coefficients of `S(T)`. So the coordinates of the reduction of `∑_t Q_t` vanish. -/
theorem sum_pointMap_mk_eq_zero {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k}
    {𝒜 : A.GoodModel O} (χ : 𝒜.FormalCoordinates) (ψ : O →+* PadicComplexInt p) [IsLocalHom ψ]
    (φ : O →+* ℂ_[p]) (hφ : (PadicComplexInt p).subtype.comp ψ = φ) {ι : Type} [Finite ι]
    (L : List ι) (Q : ι → 𝒜.formalKernel ψ) (a : ι → Fin χ.dim → PadicComplexInt p)
    (hQa : ∀ t i, (χ.coord ψ (Q t) i : PadicComplexInt p) = a t i)
    (ha : ∀ t i, ‖(a t i : ℂ_[p])‖ < 1) (n : ℕ)
    (hS : ∀ i m, ‖PowerSeries.coeff m ((L.map fun t i =>
      PowerSeries.C ((a t i : PadicComplexInt p) : ℂ_[p]) * PowerSeries.X).foldr
        (χ.law.addVia φ) 0 i)‖ ≤ ‖(p : ℂ_[p])‖ ^ n) :
    (L.map fun t => 𝒜.pointMap (Ideal.Quotient.mk (Ideal.span {(p : PadicComplexInt p) ^ n}))
      rfl (Q t : 𝒜.PointOf ψ)).sum = 0 := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- modulo `p^0` there is only one point
    have : Subsingleton (PadicComplexInt p ⧸ Ideal.span {(p : PadicComplexInt p) ^ 0}) :=
      Ideal.Quotient.subsingleton_iff.2 (by rw [pow_zero, Ideal.span_singleton_one])
    have : IsEmpty (AlgebraicGeometry.Spec
        (.of (PadicComplexInt p ⧸ Ideal.span {(p : PadicComplexInt p) ^ 0}))) :=
      inferInstanceAs (IsEmpty (PrimeSpectrum _))
    exact Additive.toMul.injective (CategoryTheory.Over.OverMorphism.ext
      ((AlgebraicGeometry.isInitialOfIsEmpty (X := AlgebraicGeometry.Spec
        (.of (PadicComplexInt p ⧸ Ideal.span {(p : PadicComplexInt p) ^ 0})))).hom_ext _ _))
  obtain ⟨I, hI⟩ : ∃ I : Ideal (PadicComplexInt p), I = Ideal.span {(p : PadicComplexInt p) ^ n} :=
    ⟨_, rfl⟩
  rw [← hI]
  -- `O_{ℂ_p}/p^n` is a Henselian local ring
  have hle : I ≤ maximalIdeal (PadicComplexInt p) := by
    rw [hI, Ideal.span_le, Set.singleton_subset_iff]
    rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 := norm_eq_one_of_isUnit p hu
    rw [SubmonoidClass.coe_pow, norm_pow] at h1
    push_cast at h1
    rw [norm_natCast_p] at h1
    exact (pow_lt_one₀ (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)) hn.ne').ne h1
  have hIne : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hle
  have : Nontrivial (PadicComplexInt p ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hIne
  have : IsLocalRing (PadicComplexInt p ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : HenselianLocalRing (PadicComplexInt p ⧸ I) :=
    OAI.NumberTheory.Transcendence.Hensel.henselian_of_integral (PadicComplexInt p)
  have : IsLocalHom (Ideal.Quotient.mk I) := isLocalHom_of_le_jacobson_bot I (by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact hle)
  -- `a_t = ϖ u_t` with `ϖ` nilpotent modulo `p^n`
  obtain ⟨ϖ, hϖ, hu⟩ := exists_mul_of_norm_lt_one p
    (fun t : ι × Fin χ.dim => (a t.1 t.2 : ℂ_[p])) (fun t => ha t.1 t.2)
  choose u hu using hu
  have hnil : IsNilpotent (Ideal.Quotient.mk I ϖ) := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.2 hp0) n) hϖ
    refine ⟨k, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hI]
    apply mem_span_pow_of_norm_le
    rw [SubmonoidClass.coe_pow, norm_pow]
    exact hk.le
  -- the points `Q' t` over `O_{ℂ_p}[[T]]` with coordinates `T u_t`
  let Q' : ι → 𝒜.formalKernel ((MvPowerSeries.C (σ := Unit) (R := PadicComplexInt p)).comp ψ) :=
    fun t => (χ.coord _).symm fun i => ⟨MvPowerSeries.C (u (t, i)) * MvPowerSeries.X (),
      Ideal.mul_mem_left _ _ (OAI.NumberTheory.Transcendence.Modularity.CNL.X_mem ())⟩
  have hQ' (t : ι) (i : Fin χ.dim) :
      (χ.coord _ (Q' t) i : MvPowerSeries Unit (PadicComplexInt p)) =
        MvPowerSeries.C (u (t, i)) * MvPowerSeries.X () := by
    simp [Q']
  -- the evaluation `O_{ℂ_p}[[T]] → O_{ℂ_p}/p^n` at `T = ϖ`
  obtain ⟨ev, hev, ev_C, ev_X, ev_zero⟩ := exists_evalHom (Ideal.Quotient.mk I) ϖ hnil
  have hevC : ev.comp ((MvPowerSeries.C (σ := Unit) (R := PadicComplexInt p)).comp ψ) =
      (Ideal.Quotient.mk I).comp ψ :=
    RingHom.ext fun o => ev_C _
  -- `ev` maps `Q' t` to the reduction of `Q t`
  have hpt (t : ι) : 𝒜.formalKernelMap ev hevC (Q' t) =
      𝒜.formalKernelMap (Ideal.Quotient.mk I) rfl (Q t) := by
    apply (χ.coord ((Ideal.Quotient.mk I).comp ψ)).injective
    funext i
    apply Subtype.ext
    rw [χ.coord_map _ _ ev hevC, χ.coord_map _ _ (Ideal.Quotient.mk I) rfl, hQ', hQa, map_mul,
      ev_C, ev_X, ← map_mul]
    congr 1
    apply Subtype.ext
    change (u (t, i) : ℂ_[p]) * ϖ = a t i
    rw [hu (t, i), mul_comm]
  -- the coordinates `c(T) = ∑^F_t T u_t` of the sum of the `Q' t`
  set c := (L.map fun t i => (MvPowerSeries.C (u (t, i)) * MvPowerSeries.X () :
    MvPowerSeries Unit (PadicComplexInt p))).foldr (χ.law.addVia ψ) 0 with hc
  have hsum (j : Fin χ.dim) :
      (χ.coord _ (L.map Q').sum j : MvPowerSeries Unit (PadicComplexInt p)) = c j := by
    rw [χ.coord_list_sum ψ (L.map Q') (fun x hx i => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      rw [hQ']
      simp) j, List.map_map, hc]
    exact congrArg (fun l => List.foldr (χ.law.addVia ψ) 0 l j)
      (List.map_congr_left fun t _ => funext fun i => hQ' t i)
  have hcc : ∀ v ∈ L.map fun t i => (MvPowerSeries.C (u (t, i)) * MvPowerSeries.X () :
      MvPowerSeries Unit (PadicComplexInt p)), ∀ i, constantCoeff (v i) = 0 := by
    intro v hv i
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hv
    simp
  -- `c(ϖ T) = S(T)`, so the coefficients of `c(ϖ T)` are divisible by `p^n`
  have hrescale (j : Fin χ.dim) : rescale (fun _ : Unit => ϖ) (c j) =
      (L.map fun t i => (MvPowerSeries.C (a t i) * MvPowerSeries.X () :
        MvPowerSeries Unit (PadicComplexInt p))).foldr (χ.law.addVia ψ) 0 j := by
    rw [hc, χ.law.foldr_addVia_comm _ _ (rescale fun _ : Unit => ϖ)
      (fun a b ha hb j => χ.law.rescale_addVia _ _ a b ha hb j) _ hcc j, List.map_map]
    refine congrArg (fun l => List.foldr (χ.law.addVia ψ) 0 l j)
      (List.map_congr_left fun t _ => funext fun i => ?_)
    change rescale (fun _ : Unit => ϖ) (MvPowerSeries.C (u (t, i)) * MvPowerSeries.X ()) =
      MvPowerSeries.C (a t i) * MvPowerSeries.X ()
    rw [map_mul, rescale_eq_subst, rescale_eq_subst, subst_C, subst_X (HasSubst.smul_X _),
      Pi.smul_apply', smul_eq_C_mul, ← mul_assoc, ← map_mul]
    congr 2
    apply Subtype.ext
    change (u (t, i) : ℂ_[p]) * ϖ = a t i
    rw [hu (t, i), mul_comm]
  have hmapS (j : Fin χ.dim) :
      ((L.map fun t i => (MvPowerSeries.C (a t i) * MvPowerSeries.X () :
        MvPowerSeries Unit (PadicComplexInt p))).foldr (χ.law.addVia ψ) 0 j).map
          (PadicComplexInt p).subtype =
      (L.map fun t i => PowerSeries.C ((a t i : PadicComplexInt p) : ℂ_[p]) *
        PowerSeries.X).foldr (χ.law.addVia φ) 0 j := by
    rw [χ.law.foldr_addVia_comm _ φ (MvPowerSeries.map (PadicComplexInt p).subtype)
      (fun a b ha hb j => by rw [χ.law.map_addVia _ _ a b ha hb j, hφ]) _ (by
        intro v hv i
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hv
        simp) j, List.map_map]
    refine congrArg (fun l => List.foldr (χ.law.addVia φ) 0 l j)
      (List.map_congr_left fun t _ => funext fun i => ?_)
    simp only [Function.comp_apply, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X]
    rfl
  have hcoef (j : Fin χ.dim) (d : Unit →₀ ℕ) :
      coeff d (rescale (fun _ : Unit => ϖ) (c j)) ∈ I := by
    have h := hS j (d ())
    rw [← hmapS j, ← hrescale j] at h
    have hd : Finsupp.single () (d ()) = d := (Finsupp.unique_single d).symm
    change ‖coeff (Finsupp.single () (d ())) _‖ ≤ _ at h
    rw [hd, coeff_map] at h
    rw [hI]
    exact mem_span_pow_of_norm_le p h
  -- so `ev` kills `c`, and the reduction of the sum has coordinates zero
  have hev0 (j : Fin χ.dim) : ev (c j) = 0 :=
    ev_zero _ fun d => Ideal.Quotient.eq_zero_iff_mem.2 (hcoef j d)
  have hzero : 𝒜.formalKernelMap ev hevC (L.map Q').sum = 0 := by
    apply (χ.coord _).injective
    refine Eq.trans ?_ (χ.coord_zero ((Ideal.Quotient.mk I).comp ψ)).symm
    funext j
    apply Subtype.ext
    rw [χ.coord_map _ _ ev hevC (L.map Q').sum j, hsum j, hev0 j]
    rfl
  have s1 : 𝒜.formalKernelMap ev hevC (L.map Q').sum =
      (L.map fun t => 𝒜.formalKernelMap ev hevC (Q' t)).sum :=
    (map_list_sum (𝒜.formalKernelMap ev hevC) (L.map Q')).trans (congrArg List.sum List.map_map)
  have s2 : (𝒜.formalKernel ((Ideal.Quotient.mk I).comp ψ)).subtype
      (L.map fun t => 𝒜.formalKernelMap ev hevC (Q' t)).sum =
      (L.map fun t => (𝒜.formalKernel ((Ideal.Quotient.mk I).comp ψ)).subtype
        (𝒜.formalKernelMap ev hevC (Q' t))).sum :=
    (map_list_sum (𝒜.formalKernel ((Ideal.Quotient.mk I).comp ψ)).subtype _).trans
      (congrArg List.sum List.map_map)
  calc (L.map fun t => 𝒜.pointMap (Ideal.Quotient.mk I) rfl (Q t : 𝒜.PointOf ψ)).sum
      = (L.map fun t => (𝒜.formalKernel ((Ideal.Quotient.mk I).comp ψ)).subtype
          (𝒜.formalKernelMap ev hevC (Q' t))).sum :=
        congrArg List.sum (List.map_congr_left fun t _ =>
          congrArg (𝒜.formalKernel ((Ideal.Quotient.mk I).comp ψ)).subtype (hpt t).symm)
    _ = (𝒜.formalKernel ((Ideal.Quotient.mk I).comp ψ)).subtype
          (L.map fun t => 𝒜.formalKernelMap ev hevC (Q' t)).sum := s2.symm
    _ = (𝒜.formalKernel ((Ideal.Quotient.mk I).comp ψ)).subtype
          (𝒜.formalKernelMap ev hevC (L.map Q').sum) :=
        congrArg (𝒜.formalKernel ((Ideal.Quotient.mk I).comp ψ)).subtype s1.symm
    _ = 0 := (congrArg (𝒜.formalKernel ((Ideal.Quotient.mk I).comp ψ)).subtype hzero).trans
        (map_zero _)

variable {E : Type} [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [Algebra E ℂ_[p]]
  [IsScalarTower ℚ_[p] E ℂ_[p]] (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M]

/-- An `E`-embedding of `M` into `ℂ_p` preserves the norm. -/
theorem norm_algHom_intermediateField (τ : M →ₐ[E] ℂ_[p]) (y : M) :
    ‖τ y‖ = ‖(y : ℂ_[p])‖ := by
  have : IsScalarTower ℚ_[p] E M := ⟨fun a b x => Subtype.ext (smul_assoc a b (x : ℂ_[p]))⟩
  have : FiniteDimensional ℚ_[p] M := Module.Finite.trans E M
  exact norm_algHom_eq (τ.restrictScalars ℚ_[p]) (M.val.restrictScalars ℚ_[p]) y

/-- The map `O_M → O_{ℂ_p}` induced by an `E`-embedding `τ : M → ℂ_p`. -/
def intSubringMap (τ : M →ₐ[E] ℂ_[p]) : intSubring p M →+* PadicComplexInt p :=
  ((τ : M →+* ℂ_[p]).comp (intSubring p M).subtype).codRestrict (PadicComplexInt p).toSubring
    fun y => by
      change τ y ∈ PadicComplexInt p
      rw [Standard.mem_padicComplexInt_iff, norm_algHom_intermediateField p M]
      exact (mem_intSubring_iff (p := p)).1 y.2

instance (τ : M →ₐ[E] ℂ_[p]) : IsLocalHom (intSubringMap p M τ) :=
  (OAI.NumberTheory.Transcendence.RZ.local_iff (τ : M →+* ℂ_[p]) (intSubringMap p M τ)
    fun _ => rfl).mpr (by
      ext y
      change τ y ∈ PadicComplexInt p ↔ y ∈ intSubring p M
      rw [Standard.mem_padicComplexInt_iff, norm_algHom_intermediateField p M,
        mem_intSubring_iff])

variable {A : SAV.AbVar E}

omit [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [IsScalarTower ℚ_[p] E ℂ_[p]] in
/-- The group trace as a sum over the list of the `E`-embeddings of `M`. -/
theorem pointTrace_eq_list_sum (P : A.Point M) :
    pointTrace p A M P =
      ((Finset.univ : Finset (M →ₐ[E] ℂ_[p])).toList.map fun τ => A.map τ P).sum := by
  rw [pointTrace, finsum_eq_sum_of_fintype, AddMonoidHom.finsetSum_apply, Finset.sum_map_toList]

/-- **From `S(T)` to the group trace** (Lemma 2.2, `intnorms.tex`, lines 174–181), with the
series `S(T) = ∑^F_τ T τ(w)` written out. Let `P ∈ A(M)` reduce to zero. Its extension to
`O_M` has coordinates `w` in the maximal ideal of `O_M`. If every coefficient of `S(T)` is
divisible by `p^n` in `O_{ℂ_p}`, then the group trace `Tr_{M/E} P` is zero modulo `p^n`.

Proof. The extension of `τ(P)` to `O_{ℂ_p}` is the image of the extension `P_M` of `P` to `O_M`,
so its coordinates are `τ(w)` (`coord_map`). Write `τ(w) = ϖ u_τ` with `|ϖ| < 1` and `u_τ`
integral. Over `O_{ℂ_p}[[T]]`, the points with coordinates `T u_τ` have a sum with coordinates
`c(T) = ∑^F_τ T u_τ` (`coord_list_sum`), and `c(ϖ T) = S(T)`. The map
`O_{ℂ_p}[[T]] → O_{ℂ_p}/p^n`, `T ↦ ϖ`, is defined since `ϖ` is nilpotent there. It sends the
point with coordinates `T u_τ` to the reduction of `τ(P)`, and `c` to `∑_d c_d ϖ^d`, which is
`0` modulo `p^n` since the `c_d ϖ^d` are the coefficients of `S(T)`. So the coordinates of the
reduction of the trace vanish. -/
theorem reductionMod_pointTrace_eq_zero_of_foldr
    (𝒜 : A.GoodModel (placeSubring p (algebraMap E ℂ_[p]))) (χ : 𝒜.FormalCoordinates)
    (P : A.Point M) (hP : 𝒜.reduction (W := PadicComplexInt p) rfl (A.map M.val P) = 0) :
    ∃ w : Fin χ.dim → M, (∀ i, ‖(w i : ℂ_[p])‖ < 1) ∧ ∀ n : ℕ,
      (∀ i m, ‖PowerSeries.coeff m
        (((Finset.univ : Finset (M →ₐ[E] ℂ_[p])).toList.map fun τ i =>
          PowerSeries.C (τ (w i)) * PowerSeries.X).foldr
          (χ.law.addVia ((algebraMap E ℂ_[p]).comp
            (algebraMap (placeSubring p (algebraMap E ℂ_[p])) E))) 0 i)‖ ≤
          ‖(p : ℂ_[p])‖ ^ n) →
        𝒜.reductionMod (W := PadicComplexInt p) rfl
          (Ideal.span {(p : PadicComplexInt p) ^ n}) (pointTrace p A M P) = 0 := by
  have : HenselianLocalRing (intSubring p M) := henselianLocalRing_intSubring p M inferInstance
  have hWM : (intSubring p M).comap (algebraMap E M) = placeSubring p (algebraMap E ℂ_[p]) := rfl
  have hW : (PadicComplexInt p).comap (algebraMap E ℂ_[p]) =
      placeSubring p (algebraMap E ℂ_[p]) := rfl
  have : IsLocalHom (integralMap hWM) :=
    (OAI.NumberTheory.Transcendence.RZ.local_iff (algebraMap E M) (integralMap hWM)
      fun _ => rfl).mpr hWM
  have : IsLocalHom (integralMap hW) :=
    (OAI.NumberTheory.Transcendence.RZ.local_iff (algebraMap E ℂ_[p]) (integralMap hW)
      fun _ => rfl).mpr hW
  -- the extension `P_M` of `P` to `O_M`, and its images under the embeddings
  set PM := (𝒜.integralPointEquiv hWM).symm (𝒜.genericPoint P)
  have hnat (τ : M →ₐ[E] ℂ_[p]) :=
    𝒜.integralPoint_map hWM hW τ (intSubringMap p M τ) (fun _ => rfl) P
  -- `P_M` reduces to zero
  have hmem : PM ∈ 𝒜.formalKernel (integralMap hWM) := by
    change 𝒜.pointMap (IsLocalRing.residue _) rfl
      ((𝒜.integralPointEquiv hW).symm (𝒜.genericPoint _)) = 0 at hP
    rw [hnat M.val, pointMap_pointMap] at hP
    change 𝒜.pointMap (IsLocalRing.residue _) rfl PM = 0
    set κ := IsLocalRing.ResidueField.map (intSubringMap p M M.val)
    have hκ : κ.comp (residueMap hWM) = residueMap hW := RingHom.ext fun o =>
      IsLocalRing.ResidueField.map_residue (intSubringMap p M M.val) (integralMap hWM o)
    apply 𝒜.pointMap_injective κ κ.injective hκ
    rw [pointMap_pointMap, map_zero,
      𝒜.pointMap_congr' (IsLocalRing.ResidueField.map_comp_residue (intSubringMap p M M.val))]
    exact hP
  set x₀ : 𝒜.formalKernel (integralMap hWM) := ⟨PM, hmem⟩
  set w : Fin χ.dim → M := fun i => (χ.coord (integralMap hWM) x₀ i : intSubring p M)
  have hw : ∀ i, ‖(w i : ℂ_[p])‖ < 1 := fun i => by
    have h := (χ.coord (integralMap hWM) x₀ i).2
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_intSubring_iff] at h
    exact lt_of_le_of_ne ((mem_intSubring_iff (p := p)).1 (χ.coord (integralMap hWM) x₀ i).1.2) h
  refine ⟨w, hw, fun n hS => ?_⟩
  have hQ (τ : M →ₐ[E] ℂ_[p]) (i : Fin χ.dim) :
      (χ.coord (integralMap hW) (𝒜.formalKernelMap (intSubringMap p M τ)
        (comp_integralMap hWM hW τ _ fun _ => rfl) x₀) i : PadicComplexInt p) =
        intSubringMap p M τ (χ.coord (integralMap hWM) x₀ i) :=
    χ.coord_map _ _ _ _ x₀ i
  have key := sum_pointMap_mk_eq_zero p χ (integralMap hW)
    ((algebraMap E ℂ_[p]).comp (algebraMap (placeSubring p (algebraMap E ℂ_[p])) E))
    (RingHom.ext fun _ => rfl) (Finset.univ : Finset (M →ₐ[E] ℂ_[p])).toList
    (fun τ => 𝒜.formalKernelMap (intSubringMap p M τ)
      (comp_integralMap hWM hW τ _ fun _ => rfl) x₀)
    (fun τ i => intSubringMap p M τ (χ.coord (integralMap hWM) x₀ i)) hQ
    (fun τ i => by
      change ‖τ (w i)‖ < 1
      rw [norm_algHom_intermediateField]
      exact hw i) n hS
  refine (congrArg (𝒜.reductionMod (W := PadicComplexInt p) rfl
    (Ideal.span {(p : PadicComplexInt p) ^ n})) (pointTrace_eq_list_sum p M P)).trans
      ((map_list_sum (𝒜.reductionMod (W := PadicComplexInt p) rfl
        (Ideal.span {(p : PadicComplexInt p) ^ n})) _).trans ?_)
  rw [List.map_map]
  refine Eq.trans ?_ key
  congr 1
  refine List.map_congr_left fun τ _ => ?_
  change 𝒜.pointMap (Ideal.Quotient.mk _) rfl
    ((𝒜.integralPointEquiv hW).symm (𝒜.genericPoint (A.map τ P))) = _
  rw [hnat τ]
  rfl

end Trace

end SectionConjecture
