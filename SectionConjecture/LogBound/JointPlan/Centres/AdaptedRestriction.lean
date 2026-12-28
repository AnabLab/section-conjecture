import SectionConjecture.LogBound.JointPlan.Centres.IntegralFlagBasis
import SectionConjecture.LogBound.JointPlan.Centres.AdaptedCuts

/-!
# An adapted basis and retraction for the integral moving diagram

For #2721 and #3672, doubt 5. Apply after the two changes of lattice
in blueprint/Proof-RankTable.md. The ambient basis is already marked.
The quotient monomial basis is prescribed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open MarkedWires Restriction Restriction.Basis

/-- Integral coordinate vectors supported in weights at most t. -/
def weightLattice {I : Type} (w : I → ℝ) (t : ℝ) : Submodule ℤ (I → ℤ) :=
  Submodule.pi {i | t < w i} ⊥

/-- Membership in the integral cut is coordinatewise vanishing above the cut. -/
private theorem mem_weightLattice {I : Type} {μ : I → ℝ} {t : ℝ} {x : I → ℤ} :
    x ∈ weightLattice μ t ↔ ∀ i, t < μ i → x i = 0 :=
  Iff.rfl

/-- The cuts depend only on the set of indices below or at the threshold. -/
private theorem weightLattice_le {I : Type} {μ : I → ℝ} {t u : ℝ}
    (h : ∀ i, μ i ≤ t → μ i ≤ u) : weightLattice μ t ≤ weightLattice μ u := by
  intro x hx
  exact mem_weightLattice.mpr fun i hi =>
    mem_weightLattice.mp hx i (lt_of_not_ge fun h' => hi.not_ge (h i h'))

/-- The whole lattice is reached once every weight is included. -/
private theorem weightLattice_top {I : Type} {μ : I → ℝ} {t : ℝ}
    (h : ∀ i, μ i ≤ t) : weightLattice μ t = ⊤ :=
  top_unique fun _ _ => mem_weightLattice.mpr fun i hi => absurd (h i) hi.not_ge

/-- No coordinate survives below every weight. -/
private theorem weightLattice_bot {I : Type} {μ : I → ℝ} {t : ℝ}
    (h : ∀ i, t < μ i) : weightLattice μ t = ⊥ :=
  bot_unique fun _ hx => (Submodule.mem_bot ℤ).mpr
    (funext fun i => mem_weightLattice.mp hx i (h i))

/-- Pullbacks of coordinate cuts are pure by cancellation in each high coordinate. -/
private theorem pure_weightLattice_comap {I M : Type} [AddCommGroup M] [Module ℤ M]
    (μ : I → ℝ) (f : M →ₗ[ℤ] (I → ℤ)) (t : ℝ) :
    Module.IsTorsionFree ℤ (M ⧸ (weightLattice μ t).comap f) := by
  obtain rfl : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro n x
  refine Submodule.Quotient.induction_on _ x fun y hy => ?_
  by_cases hn : n = 0
  · exact Or.inl hn
  right
  have h : n • y ∈ (weightLattice μ t).comap f := (Submodule.Quotient.mk_eq_zero _).mp hy
  rw [Submodule.mem_comap, f.map_smul, mem_weightLattice] at h
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, mem_weightLattice]
  exact fun i hi => (smul_eq_zero_iff_right hn).mp (h i hi)

/-- Lift a basis of the image filtration at its assigned weights. Subtracting
the lifted image shows that the splitting preserves cuts in both directions.
This is the common argument in “Two integral lifting steps” in
`blueprint/Proof-RankTable.md` (trmark 7–31). -/
private theorem filtered_split {S L M N J : Type} [CommRing S] [AddCommGroup L] [Module S L]
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] [Fintype J]
    (i : L →ₗ[S] M) (g : M →ₗ[S] N) (hi : Function.Injective i) (hex : Function.Exact i g)
    (F : ℝ → Submodule S M) (hF : Monotone F)
    (b : Module.Basis J S N) (v : J → ℝ)
    (hb : ∀ t y, y ∈ (F t).map g ↔ ∀ j, t < v j → b.repr y j = 0) :
    ∃ e : (L × N) ≃ₗ[S] M, (∀ z, e (z, 0) = i z) ∧ (∀ x, g (e x) = x.2) ∧
      ∀ t x, e x ∈ F t ↔ i x.1 ∈ F t ∧ x.2 ∈ (F t).map g := by
  classical
  have lift (j : J) : ∃ u ∈ F (v j), g u = b j := by
    apply Submodule.mem_map.mp
    refine (hb _ _).mpr fun k hk => ?_
    rw [b.repr_self_apply, ite_eq_right (ne_of_apply_ne v hk.ne)]
  choose u hu hgu using lift
  let s := b.constr S u
  have hs : g.comp s = LinearMap.id := by
    apply b.ext
    intro j
    simp only [s, LinearMap.comp_apply, b.constr_basis, hgu, LinearMap.id_apply]
  have hcut (t : ℝ) (y : N) (hy : y ∈ (F t).map g) : s y ∈ F t := by
    rw [show s y = _ from b.constr_apply_fintype S u y]
    refine (F t).sum_mem fun j _ => ?_
    rcases le_or_gt (v j) t with hj | hj
    · exact (F t).smul_mem _ (hF hj (hu j))
    · rw [b.equivFun_apply, (hb t y).mp hy j hj, zero_smul]
      exact (F t).zero_mem
  let e := (hex.splitSurjectiveEquiv hi ⟨s, hs⟩).val.symm
  have he (x : L × N) : e x = i x.1 + s x.2 := rfl
  have hg (x : L × N) : g (e x) = x.2 := by
    rw [he, map_add, hex.apply_apply_eq_zero, zero_add]
    exact LinearMap.congr_fun hs _
  refine ⟨e, fun z => ?_, hg, fun t x => ?_⟩
  · change i z + s 0 = i z
    rw [map_zero, add_zero]
  constructor
  · intro hx
    have hy : x.2 ∈ (F t).map g := ⟨e x, hx, hg x⟩
    exact ⟨by simpa only [he, add_sub_cancel_right] using (F t).sub_mem hx (hcut t _ hy), hy⟩
  · rintro ⟨hz, hy⟩
    rw [he]
    exact (F t).add_mem hz (hcut t _ hy)

variable {W : FI} {h d R : ℕ}

/-- Split the complementary quotient and keep the first coordinate of the inverse. -/
private theorem filtered_retraction (a : Restriction W h d R) (μ : W.α → ℝ)
    (quot_cut : ∀ t, Module.IsTorsionFree ℤ
      (((W.α → ℤ) ⧸ a.U) ⧸ ((weightLattice μ t).map a.U.mkQ))) :
    ∃ p : (W.α → ℤ) →ₗ[ℤ] a.U, (∀ x : a.U, p x.val = x) ∧
      ∀ t x, x ∈ weightLattice μ t → (p x).val ∈ weightLattice μ t := by
  let _ := a.saturated
  obtain ⟨b, v, -, hb⟩ := exists_integral_flag_basis μ
    (fun t => (weightLattice μ t).map a.U.mkQ) quot_cut
    (fun t ht => by
      rw [weightLattice_top ht, Submodule.map_top, LinearMap.range_eq_top.mpr a.U.mkQ_surjective])
    (fun t ht => by rw [weightLattice_bot ht, Submodule.map_bot])
    (fun _ _ htu => Submodule.map_mono (weightLattice_le htu))
  obtain ⟨e, he, -, hcut⟩ := filtered_split a.U.subtype a.U.mkQ a.U.subtype_injective
    (LinearMap.exact_subtype_mkQ a.U) (weightLattice μ)
    (fun _ _ htu => weightLattice_le fun _ h => h.trans htu) b v hb
  refine ⟨(LinearMap.fst ℤ _ _).comp e.symm.toLinearMap, fun x => ?_, fun t x hx => ?_⟩
  · change (e.symm (a.U.subtype x)).1 = x
    rw [← he, e.symm_apply_apply]
  · exact ((hcut t (e.symm x)).mp (by rwa [e.apply_symm_apply])).1

/-- Combine the adapted kernel basis with lifts of the specified monomials.
The image condition identifies the second block at every cut. -/
private theorem filtered_lift (a : Restriction W h d R) (μ : W.α → ℝ)
    (read_cut : ∀ t, ((weightLattice μ t).comap a.U.subtype).map a.read =
      weightLattice movingWeight t) :
    ∃ (e : (Source a.forgotten h d R → ℤ) ≃ₗ[ℤ] a.U) (w : a.forgotten.α → ℝ),
      (∀ y j, a.read (e y) j = y (.inr j)) ∧ (∀ z, w z ∈ Set.range μ) ∧
      ∀ t y, (e y).val ∈ weightLattice μ t ↔ y ∈ weightLattice (Sum.elim w movingWeight) t := by
  let k := a.U.subtype.comp a.read.ker.subtype
  obtain ⟨c, w, hw, hc⟩ := exists_integral_flag_basis μ
    (fun t => (weightLattice μ t).comap k) (pure_weightLattice_comap μ k)
    (fun t ht => by rw [weightLattice_top ht, Submodule.comap_top])
    (fun t ht => by
      rw [weightLattice_bot ht, Submodule.comap_bot, LinearMap.ker_eq_bot]
      exact a.U.subtype_injective.comp a.read.ker.subtype_injective)
    (fun _ _ htu => Submodule.comap_mono (weightLattice_le htu))
  let F := fun t => (weightLattice μ t).comap a.U.subtype
  obtain ⟨s, -, hs, hcut⟩ := filtered_split a.read.ker.subtype a.read
    a.read.ker.subtype_injective a.read.exact_subtype_ker_map F
    (fun _ _ htu => Submodule.comap_mono (weightLattice_le fun _ h => h.trans htu))
    (Pi.basisFun ℤ _) movingWeight (by
      intro t y
      simp only [F, read_cut, mem_weightLattice, Pi.basisFun_repr])
  let blocks := (LinearEquiv.sumArrowLequivProdArrow a.forgotten.α
    (Request h d ⊕ Coeff h d R) ℤ ℤ).trans
    (c.equivFun.symm.prodCongr (LinearEquiv.refl ℤ _))
  refine ⟨blocks.trans s, w, fun y j => congrFun (hs (blocks y)) j, hw, fun t y => ?_⟩
  change s (blocks y) ∈ F t ↔ _
  rw [hcut]
  change (blocks y).1 ∈ (weightLattice μ t).comap k ∧
    (blocks y).2 ∈ ((weightLattice μ t).comap a.U.subtype).map a.read ↔ _
  rw [hc, read_cut, mem_weightLattice, mem_weightLattice]
  have hleft : c.equivFun (blocks y).1 = fun z => y (.inl z) :=
    c.equivFun.apply_symm_apply _
  rw [← c.equivFun_apply, hleft]
  exact ⟨fun ⟨hl, hr⟩ j => Sum.rec hl hr j, fun hy => ⟨fun z => hy (.inl z), fun j => hy (.inr j)⟩⟩

/-- A filtered map has no entry from a lower weight to a higher weight. -/
private theorem entry_weight {I J : Type} [Fintype J] [DecidableEq J]
    (μ : I → ℝ) (v : J → ℝ) (f : (J → ℤ) →ₗ[ℤ] (I → ℤ))
    (hf : ∀ t y, y ∈ weightLattice v t → f y ∈ weightLattice μ t) (i : I) (j : J)
    (h : LinearMap.toMatrix' f i j ≠ 0) : μ i ≤ v j := by
  have hj : Pi.single j (1 : ℤ) ∈ weightLattice v (v j) :=
    mem_weightLattice.mpr fun k hk => Pi.single_eq_of_ne (ne_of_apply_ne v hk.ne') _
  exact le_of_not_gt fun hi => h (mem_weightLattice.mp (hf _ _ hj) i hi)

/-- The quotient map reaches the prescribed lattice at every cut. The other
projection, to the complement, has saturated image at every cut.
Then one basis and retraction work for every marker cutoff at once. -/
theorem Restriction.exists_adapted {W : FI} {h d R : ℕ} (a : Restriction W h d R)
    (μ : W.α → ℝ)
    (read_cut : ∀ t, ((weightLattice μ t).comap a.U.subtype).map a.read =
      weightLattice movingWeight t)
    (quot_cut : ∀ t, Module.IsTorsionFree ℤ
      (((W.α → ℤ) ⧸ a.U) ⧸ ((weightLattice μ t).map a.U.mkQ))) :
    ∃ (b : a.Basis) (w : a.forgotten.α → ℝ),
      (∀ z, w z ∈ Set.range μ) ∧
      (∀ i j, b.moving i j ≠ 0 → μ i ≤ Sum.elim w movingWeight j) ∧
      (∀ j i, b.project j i ≠ 0 → Sum.elim w movingWeight j ≤ μ i) := by
  obtain ⟨p, hp, hp_cut⟩ := filtered_retraction a μ quot_cut
  obtain ⟨e, w, he, hw, he_cut⟩ := filtered_lift a μ read_cut
  refine ⟨⟨p, hp, e, he⟩, w, hw, ?_, ?_⟩
  · exact entry_weight μ (Sum.elim w movingWeight) (a.U.subtype.comp e.toLinearMap)
      fun t y hy => (he_cut t y).mpr hy
  · refine entry_weight (Sum.elim w movingWeight) μ (e.symm.toLinearMap.comp p) ?_
    intro t x hx
    apply (he_cut t (e.symm (p x))).mp
    rw [e.apply_symm_apply]
    exact hp_cut t x hx

end SectionConjecture.LogBound.JointPlan.Centres
