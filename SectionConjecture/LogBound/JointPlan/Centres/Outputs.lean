import SectionConjecture.LogBound.JointPlan.Centres.Simultaneous

/-!
# Bounded sections of the output projection

Lemma 17.1, the upper rows `I`, `P_c`, `C` and `CX` (trrank 200–207).
On a preliminary restriction other than the full one, the output of a
vector in an active step is removed by subtracting a bounded section of
the output projection. The bound is polynomial in the conversion bound
and uniform in the lift.

Jets are measured by the supremum of their coefficients below the
truncation order, as in `JetBound`.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds Groups
open scoped Matrix

/-! ### Coefficients of jets -/

/-- Monomials of degree below the truncation order. -/
abbrev Low (σ : Type) (n : ℕ) := {m : σ →₀ ℕ // m.degree < n}

instance Low.instFinite (σ : Type) [Finite σ] (n : ℕ) : Finite (Low σ n) := by
  refine Finite.of_injective (β := σ → Fin n)
    (fun m j => ⟨m.val j, (Finsupp.le_degree j m.val).trans_lt m.prop⟩) ?_
  intro m m' hm
  exact Subtype.ext (Finsupp.ext fun j => congrArg Fin.val (congrFun hm j))

instance Low.instFintype (σ : Type) [Finite σ] (n : ℕ) : Fintype (Low σ n) :=
  Fintype.ofFinite _

/-- The coefficients of a jet below the truncation order. -/
def jetCoeff (σ : Type) (n : ℕ) : Ambient.Space ℂ σ n →ₗ[ℂ] (Low σ n → ℂ) :=
  ((idealOfVars σ ℂ ^ n).restrictScalars ℂ).liftQ
    (LinearMap.pi fun m : Low σ n => MvPolynomial.lcoeff ℂ m.val) fun p hp =>
      LinearMap.mem_ker.mpr (funext fun m => (mem_pow_idealOfVars_iff' n p).mp hp m.val m.prop)

section Coefficients

variable {σ : Type} {n : ℕ}

@[simp] theorem jetCoeff_proj (p : MvPolynomial σ ℂ) (m : Low σ n) :
    jetCoeff σ n (Ambient.proj ℂ σ n p) m = p.coeff m.val := rfl

theorem jetCoeff_injective : Function.Injective (jetCoeff σ n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (idealOfVars σ ℂ ^ n) x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (mem_pow_idealOfVars_iff' n p).mpr fun m hm => congrFun hx ⟨m, hm⟩

/-- `JetBound` bounds the coefficients below the truncation order. -/
theorem jetBound_iff {B : ℝ} (x : Ambient.Space ℂ σ n) :
    JetBound B x ↔ ∀ m, ‖jetCoeff σ n x m‖ ≤ B := by
  constructor
  · rintro ⟨p, rfl, hp⟩ m
    exact hp m.val m.prop
  · intro h
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (idealOfVars σ ℂ ^ n) x
    exact ⟨p, rfl, fun j hj => h ⟨j, hj⟩⟩

variable [Finite σ]

theorem norm_jetCoeff_le_of_jetBound {B : ℝ} (hB : 0 ≤ B) {x : Ambient.Space ℂ σ n}
    (h : JetBound B x) : ‖jetCoeff σ n x‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).mpr ((jetBound_iff x).mp h)

theorem jetBound_of_norm_le {B : ℝ} {x : Ambient.Space ℂ σ n} (h : ‖jetCoeff σ n x‖ ≤ B) :
    JetBound B x :=
  (jetBound_iff x).mpr fun m => (norm_le_pi_norm _ m).trans h

/-- A linear map whose unit coefficient ball goes to the `B` ball. -/
theorem norm_jetCoeff_map_le {τ : Type} [Finite τ] {k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (f : Ambient.Space ℂ σ n →ₗ[ℂ] Ambient.Space ℂ τ k)
    (hf : ∀ x, JetBound 1 x → JetBound B (f x)) (x : Ambient.Space ℂ σ n) :
    ‖jetCoeff τ k (f x)‖ ≤ B * ‖jetCoeff σ n x‖ := by
  by_cases hx : jetCoeff σ n x = 0
  · have : x = 0 := jetCoeff_injective (hx.trans (map_zero _).symm)
    simp [this]
  have ht : 0 < ‖jetCoeff σ n x‖ := norm_pos_iff.mpr hx
  have h1 : JetBound 1 ((‖jetCoeff σ n x‖ : ℂ)⁻¹ • x) := by
    apply jetBound_of_norm_le
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le,
      inv_mul_cancel₀ ht.ne']
  have h2 := norm_jetCoeff_le_of_jetBound hB (hf _ h1)
  rw [map_smul, map_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg ht.le] at h2
  rwa [inv_mul_le_iff₀ ht, mul_comm] at h2

theorem norm_jetCoeff_one_le : ‖jetCoeff σ n 1‖ ≤ 1 := by
  classical
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun m => ?_
  rw [← map_one (Ambient.proj ℂ σ n), jetCoeff_proj, coeff_one_apply]
  split_ifs <;> simp

/-- Coefficients of a product, with the number of low monomials as the constant. -/
theorem norm_jetCoeff_mul_le (x y : Ambient.Space ℂ σ n) :
    ‖jetCoeff σ n (x * y)‖ ≤
      Fintype.card (Low σ n) * (‖jetCoeff σ n x‖ * ‖jetCoeff σ n y‖) := by
  classical
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (idealOfVars σ ℂ ^ n) x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (idealOfVars σ ℂ ^ n) y
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  have hlow : ∀ u ∈ Finset.HasAntidiagonal.antidiagonal m.val, u.1.degree < n ∧ u.2.degree < n := by
    intro u hu
    have h := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp hu)
    rw [map_add] at h
    have := m.prop
    omega
  have hcard : (Finset.HasAntidiagonal.antidiagonal m.val).card ≤ Fintype.card (Low σ n) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective (fun u => ⟨u.val.1, (hlow u.val u.prop).1⟩) ?_
    intro u v huv
    have h1 : u.val.1 = v.val.1 := congrArg Subtype.val huv
    have hu := Finset.HasAntidiagonal.mem_antidiagonal.mp u.prop
    have hv := Finset.HasAntidiagonal.mem_antidiagonal.mp v.prop
    rw [h1] at hu
    exact Subtype.ext (Prod.ext h1 (add_left_cancel (hu.trans hv.symm)))
  change ‖jetCoeff σ n (Ambient.proj ℂ σ n (p * q)) m‖ ≤ _
  rw [jetCoeff_proj, coeff_mul_apply]
  calc ‖∑ u ∈ Finset.HasAntidiagonal.antidiagonal m.val, p.coeff u.1 * q.coeff u.2‖
      ≤ ∑ _u ∈ Finset.HasAntidiagonal.antidiagonal m.val, ‖jetCoeff σ n (Ambient.proj ℂ σ n p)‖ *
          ‖jetCoeff σ n (Ambient.proj ℂ σ n q)‖ := by
        refine norm_sum_le_of_le _ fun u hu => ?_
        rw [norm_mul]
        exact mul_le_mul
          (norm_le_pi_norm (jetCoeff σ n (Ambient.proj ℂ σ n p)) ⟨u.1, (hlow u hu).1⟩)
          (norm_le_pi_norm (jetCoeff σ n (Ambient.proj ℂ σ n q)) ⟨u.2, (hlow u hu).2⟩)
          (norm_nonneg _) (norm_nonneg _)
    _ = (Finset.HasAntidiagonal.antidiagonal m.val).card * (‖jetCoeff σ n (Ambient.proj ℂ σ n p)‖ *
          ‖jetCoeff σ n (Ambient.proj ℂ σ n q)‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

theorem norm_jetCoeff_coord_le (c : σ → ℂ) (j : σ) :
    ‖jetCoeff σ n (Ambient.coord n c j)‖ ≤ 1 + ‖c j‖ := by
  classical
  have h : Ambient.coord n c j = Ambient.proj ℂ σ n (X j + C (c j)) := by
    rw [map_add]
    exact congrArg (Ambient.delta ℂ σ n j + ·) ((Ambient.proj ℂ σ n).commutes (c j)).symm
  rw [h]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  rw [jetCoeff_proj, coeff_add_apply, coeff_X_apply, coeff_C_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> split_ifs <;> simp

/-- Taylor expansion of a monomial at a centre with coordinates of size below `β - 1`. -/
theorem norm_jetCoeff_taylor_monomial_le (c : σ → ℂ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ j, 1 + ‖c j‖ ≤ β) (k : ℕ) (s : σ →₀ ℕ) (hs : s.degree = k) :
    ‖jetCoeff σ n (Ambient.taylor n c (monomial s 1))‖ ≤
      (Fintype.card (Low σ n) * β) ^ k := by
  induction k generalizing s with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff s).mp hs, monomial_zero', C_1, map_one, pow_zero]
    exact norm_jetCoeff_one_le
  | succ k ih =>
    obtain ⟨j, hj⟩ : s.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      simp at hs
    have hle : Finsupp.single j 1 ≤ s := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    have hs' : s = (s - Finsupp.single j 1) + Finsupp.single j 1 :=
      (tsub_add_cancel_of_le hle).symm
    have hdeg : (s - Finsupp.single j 1).degree = k := by
      rw [hs', map_add, Finsupp.degree_single] at hs
      omega
    rw [hs', monomial_add_single, pow_one, map_mul]
    have hX : Ambient.taylor n c (X j) = Ambient.coord n c j := aeval_X _ _
    rw [hX]
    calc _ ≤ Fintype.card (Low σ n) *
          (‖jetCoeff σ n (Ambient.taylor n c (monomial (s - Finsupp.single j 1) 1))‖ *
            ‖jetCoeff σ n (Ambient.coord n c j)‖) := norm_jetCoeff_mul_le _ _
      _ ≤ Fintype.card (Low σ n) * ((Fintype.card (Low σ n) * β) ^ k * β) := by
          gcongr
          · exact ih _ hdeg
          · exact (norm_jetCoeff_coord_le c j).trans (hβ j)
      _ = _ := by ring

/-! ### Fixed linear maps -/

/-- A linear map is bounded by any injective linear map into a finite dimensional space. -/
theorem exists_bound_of_injective {V W X : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (j : V →ₗ[ℂ] W) (hj : Function.Injective j) (f : V →ₗ[ℂ] X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v, ‖f v‖ ≤ K * ‖j v‖ := by
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective j (LinearMap.ker_eq_bot.mpr hj)
  let g : W →L[ℂ] X := LinearMap.toContinuousLinearMap (f ∘ₗ l)
  refine ⟨‖g‖, norm_nonneg _, fun v => ?_⟩
  have h : f v = g (j v) := by
    change f v = f (l (j v))
    rw [← LinearMap.comp_apply l j, hl, LinearMap.id_apply]
  rw [h]
  exact g.le_opNorm _

/-- A linear right inverse on the range. -/
theorem exists_rightInverse_on_range {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) :
    ∃ g : W →ₗ[ℂ] V, ∀ y ∈ LinearMap.range f, f (g y) = y := by
  obtain ⟨g₁, hg₁⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range f).subtype
    (Submodule.ker_subtype _)
  refine ⟨g₁ ∘ₗ p, fun y hy => ?_⟩
  have h1 : p y = ⟨y, hy⟩ := LinearMap.congr_fun hp ⟨y, hy⟩
  have h2 : (f.rangeRestrict (g₁ (p y)) : W) = (p y : W) :=
    congrArg Subtype.val (LinearMap.congr_fun hg₁ (p y))
  change f (g₁ (p y)) = y
  rw [h1] at h2 ⊢
  exact h2

/-- Coefficients of a joint jet: the point jet and the positive time powers. -/
def jointCoeff (σ : Type) [Finite σ] (n : ℕ) :
    Ambient.Joint σ n →ₗ[ℂ] (Low σ (n + 1) → ℂ) × (Fin n → ℂ) :=
  LinearMap.prodMap (jetCoeff σ (n + 1)) LinearMap.id

theorem jointCoeff_injective : Function.Injective (jointCoeff σ n) := fun x y h => by
  have h1 : (jointCoeff σ n x).1 = (jointCoeff σ n y).1 := congrArg Prod.fst h
  have h2 : (jointCoeff σ n x).2 = (jointCoeff σ n y).2 := congrArg Prod.snd h
  exact Prod.ext (jetCoeff_injective h1) h2

end Coefficients

/-! ### The inclusion of joint jets in the output jets -/

section Include

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

namespace HodgeData

variable (a : HodgeData S H) (i : Fin R)

/-- `includeJet` as a linear map. -/
def includeJetL : Ambient.Joint a.jets.pointVariables.α i.val →ₗ[ℂ]
    Ambient.Space ℂ a.outputVariables.α (i.val + 1) where
  toFun := a.includeJet i
  map_add' x y := by
    simp only [includeJet, Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [includeJet, Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
      mul_smul, ← Finset.smul_sum, RingHom.id_apply, smul_add]

theorem includeJet_sub (x y : Ambient.Joint a.jets.pointVariables.α i.val) :
    a.includeJet i (x - y) = a.includeJet i x - a.includeJet i y :=
  (a.includeJetL i).map_sub x y

theorem pointMap_proj (p : MvPolynomial a.jets.pointVariables.α ℂ) :
    a.pointMap i (Ambient.proj ℂ _ (i.val + 1) p) =
      Ambient.proj ℂ _ (i.val + 1) (rename (fun j => a.outputCoordinates (.inl j)) p) := by
  have h : (a.pointMap i).comp (Ambient.proj ℂ a.jets.pointVariables.α (i.val + 1)) =
      (Ambient.proj ℂ a.outputVariables.α (i.val + 1)).comp
        (rename fun j => a.outputCoordinates (.inl j)) := by
    apply MvPolynomial.algHom_ext
    intro j
    change aeval (fun j => Ambient.delta ℂ a.outputVariables.α (i.val + 1)
      (a.outputCoordinates (.inl j))) (X j) = Ambient.proj ℂ _ _ (rename _ (X j))
    rw [aeval_X, rename_X]
    rfl
  exact AlgHom.congr_fun h p

theorem includeJet_proj (p : MvPolynomial a.jets.pointVariables.α ℂ) (τ : Fin i.val → ℂ) :
    a.includeJet i (Ambient.proj ℂ _ (i.val + 1) p, τ) =
      Ambient.proj ℂ _ (i.val + 1) (rename (fun j => a.outputCoordinates (.inl j)) p +
        ∑ j : Fin i.val, τ j • X (a.outputCoordinates (.inr ())) ^ (j.val + 1)) := by
  rw [includeJet, pointMap_proj, map_add, map_sum]
  simp only [map_smul, map_pow]
  rfl

private theorem not_mem_range_inl :
    a.outputCoordinates (.inr ()) ∉ Set.range fun j => a.outputCoordinates (.inl j) := by
  rintro ⟨j, hj⟩
  exact Sum.inl_ne_inr (a.outputCoordinates.injective hj)

private theorem single_ne_mapDomain (k : ℕ) (hk : k ≠ 0)
    (u : a.jets.pointVariables.α →₀ ℕ) :
    u.mapDomain (fun j => a.outputCoordinates (.inl j)) ≠
      Finsupp.single (a.outputCoordinates (.inr ())) k := by
  intro he
  have := congrArg (fun v => v (a.outputCoordinates (.inr ()))) he
  simp only [Finsupp.mapDomain_of_notMem_range _ _ (a.not_mem_range_inl), Finsupp.single_eq_same]
    at this
  exact hk this.symm

/-- The coefficient of `includeJet` at an embedded point monomial. -/
theorem jetCoeff_includeJet_point (x : Ambient.Joint a.jets.pointVariables.α i.val)
    (m : Low a.jets.pointVariables.α (i.val + 1)) :
    jetCoeff _ _ (a.includeJet i x)
      ⟨m.val.mapDomain (fun j => a.outputCoordinates (.inl j)), by
        rw [Finsupp.degree_mapDomain]; exact m.prop⟩ = jetCoeff _ _ x.1 m := by
  classical
  obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective ℂ _ x.1
  obtain ⟨x₁, τ⟩ := x
  subst hp
  rw [includeJet_proj, jetCoeff_proj, jetCoeff_proj, coeff_add_apply, coeff_sum_apply]
  have hr : coeff (m.val.mapDomain fun j => a.outputCoordinates (.inl j))
      (rename (fun j => a.outputCoordinates (.inl j)) p) = coeff m.val p :=
    coeff_rename_mapDomain _ (fun _ _ h => Sum.inl_injective (a.outputCoordinates.injective h))
      p m.val
  rw [hr, Finset.sum_eq_zero, add_zero]
  intro j _
  rw [coeff_smul_apply, X_pow_eq_monomial, coeff_monomial_apply,
    ite_eq_right_of_eq_false _ _ (eq_false (a.single_ne_mapDomain _ j.val.succ_ne_zero m.val).symm),
    smul_zero]

/-- The coefficient of `includeJet` at a positive power of the time variable. -/
theorem jetCoeff_includeJet_time (x : Ambient.Joint a.jets.pointVariables.α i.val)
    (j : Fin i.val) :
    jetCoeff _ _ (a.includeJet i x)
      ⟨Finsupp.single (a.outputCoordinates (.inr ())) (j.val + 1), by
        rw [Finsupp.degree_single]; omega⟩ = x.2 j := by
  classical
  obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective ℂ _ x.1
  obtain ⟨x₁, τ⟩ := x
  subst hp
  rw [includeJet_proj, jetCoeff_proj, coeff_add_apply, coeff_sum_apply]
  have hr : coeff (Finsupp.single (a.outputCoordinates (.inr ())) (j.val + 1))
      (rename (fun j => a.outputCoordinates (.inl j)) p) = 0 :=
    coeff_rename_eq_zero _ p _ fun u hu => absurd hu (a.single_ne_mapDomain _ j.val.succ_ne_zero u)
  rw [hr, zero_add, Finset.sum_eq_single j]
  · rw [coeff_smul_apply, X_pow_eq_monomial, coeff_monomial_apply,
      ite_eq_left_of_eq_true _ _ (eq_true rfl), smul_eq_mul, mul_one]
  · intro j' _ hj
    have hne : Finsupp.single (a.outputCoordinates (.inr ())) (j'.val + 1) ≠
        Finsupp.single (a.outputCoordinates (.inr ())) (j.val + 1) := fun he =>
      hj (Fin.ext (Nat.succ_injective (Finsupp.single_injective _ he)))
    rw [coeff_smul_apply, X_pow_eq_monomial, coeff_monomial_apply,
      ite_eq_right_of_eq_false _ _ (eq_false hne), smul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem includeJetL_injective : Function.Injective (a.includeJetL i) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have hc : ∀ m, jetCoeff _ _ (a.includeJet i x) m = 0 := fun m => by
    change jetCoeff _ _ (a.includeJetL i x) m = 0
    rw [hx, map_zero]
    rfl
  refine Prod.ext (jetCoeff_injective (funext fun m => ?_)) (funext fun j => ?_)
  · rw [← a.jetCoeff_includeJet_point i x m, hc]
    simp
  · rw [← a.jetCoeff_includeJet_time i x j, hc]
    rfl

end HodgeData

end Include

/-! ### Parameters of the central quotient -/

/-- The parameters `(P, D, I, c, x, n, o)` of the central quotient, without the kernel. -/
abbrev Param (S : MarkedWires.Shape) (h d R : ℕ) :=
  Request h d ⊕ Coeff h d R ⊕ S.equations.α ⊕ Unit ⊕ S.inputs.α ⊕ S.inputs.α ⊕ S.output.α

namespace Param

variable {S : MarkedWires.Shape} {h d R : ℕ}

/-- The polynomial coordinates. -/
def P (q : Param S h d R → ℂ) : Request h d → ℂ := fun μ => q (.inl μ)

/-- The diagonal coefficient coordinates. -/
def D (q : Param S h d R → ℂ) : Coeff h d R → ℂ := fun z => q (.inr (.inl z))

/-- The equation inputs. -/
def I (q : Param S h d R → ℂ) : S.equations.α → ℂ := fun j => q (.inr (.inr (.inl j)))

/-- The extra scalar constant. -/
def c (q : Param S h d R → ℂ) : ℂ := q (.inr (.inr (.inr (.inl ()))))

/-- The scalar inputs. -/
def x (q : Param S h d R → ℂ) : S.inputs.α → ℂ :=
  fun j => q (.inr (.inr (.inr (.inr (.inl j)))))

/-- The negative scalar inputs. -/
def n (q : Param S h d R → ℂ) : S.inputs.α → ℂ :=
  fun j => q (.inr (.inr (.inr (.inr (.inr (.inl j))))))

/-- The output. -/
def output (q : Param S h d R → ℂ) : S.output.α → ℂ :=
  fun j => q (.inr (.inr (.inr (.inr (.inr (.inr j))))))

/-- Assemble the parameters. -/
def mk (P : Request h d → ℂ) (D : Coeff h d R → ℂ) (I : S.equations.α → ℂ) (c : ℂ)
    (x n : S.inputs.α → ℂ) (o : S.output.α → ℂ) : Param S h d R → ℂ :=
  Sum.elim P (Sum.elim D (Sum.elim I (Sum.elim (fun _ => c) (Sum.elim x (Sum.elim n o)))))

section Mk

variable (P₀ P₁ : Request h d → ℂ) (D₀ D₁ : Coeff h d R → ℂ) (I₀ I₁ : S.equations.α → ℂ)
  (c₀ c₁ : ℂ) (x₀ x₁ n₀ n₁ : S.inputs.α → ℂ) (o₀ o₁ : S.output.α → ℂ)

@[simp] theorem P_mk : P (mk P₀ D₀ I₀ c₀ x₀ n₀ o₀) = P₀ := rfl
@[simp] theorem D_mk : D (mk P₀ D₀ I₀ c₀ x₀ n₀ o₀) = D₀ := rfl
@[simp] theorem I_mk : I (mk P₀ D₀ I₀ c₀ x₀ n₀ o₀) = I₀ := rfl
@[simp] theorem c_mk : c (mk P₀ D₀ I₀ c₀ x₀ n₀ o₀) = c₀ := rfl
@[simp] theorem x_mk : x (mk P₀ D₀ I₀ c₀ x₀ n₀ o₀) = x₀ := rfl
@[simp] theorem n_mk : n (mk P₀ D₀ I₀ c₀ x₀ n₀ o₀) = n₀ := rfl
@[simp] theorem output_mk : output (mk P₀ D₀ I₀ c₀ x₀ n₀ o₀) = o₀ := rfl

theorem mk_add : mk P₀ D₀ I₀ c₀ x₀ n₀ o₀ + mk P₁ D₁ I₁ c₁ x₁ n₁ o₁ =
    mk (P₀ + P₁) (D₀ + D₁) (I₀ + I₁) (c₀ + c₁) (x₀ + x₁) (n₀ + n₁) (o₀ + o₁) := by
  funext k
  rcases k with μ | z | j | ⟨⟩ | j | j | j <;> rfl

theorem mk_smul (t : ℂ) : t • mk P₀ D₀ I₀ c₀ x₀ n₀ o₀ =
    mk (t • P₀) (t • D₀) (t • I₀) (t * c₀) (t • x₀) (t • n₀) (t • o₀) := by
  funext k
  rcases k with μ | z | j | ⟨⟩ | j | j | j <;> rfl

end Mk

variable (q q' : Param S h d R → ℂ)

theorem eta : mk (P q) (D q) (I q) (c q) (x q) (n q) (output q) = q := by
  funext k
  rcases k with μ | z | j | ⟨⟩ | j | j | j <;> rfl

@[simp] theorem P_sub : P (q - q') = P q - P q' := rfl
@[simp] theorem D_sub : D (q - q') = D q - D q' := rfl
@[simp] theorem I_sub : I (q - q') = I q - I q' := rfl
@[simp] theorem c_sub : c (q - q') = c q - c q' := rfl
@[simp] theorem x_sub : x (q - q') = x q - x q' := rfl
@[simp] theorem n_sub : n (q - q') = n q - n q' := rfl
@[simp] theorem output_sub : output (q - q') = output q - output q' := rfl
@[simp] theorem P_add : P (q + q') = P q + P q' := rfl
@[simp] theorem D_add : D (q + q') = D q + D q' := rfl
@[simp] theorem I_add : I (q + q') = I q + I q' := rfl
@[simp] theorem c_add : c (q + q') = c q + c q' := rfl
@[simp] theorem x_add : x (q + q') = x q + x q' := rfl
@[simp] theorem n_add : n (q + q') = n q + n q' := rfl
@[simp] theorem output_add : output (q + q') = output q + output q' := rfl

theorem norm_output_le : ‖output q‖ ≤ ‖q‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr fun _ => norm_le_pi_norm q _

/-- The output projection. -/
def outputL : (Param S h d R → ℂ) →ₗ[ℂ] (S.output.α → ℂ) where
  toFun := output
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inclusion of pure outputs. -/
def pure : (S.output.α → ℂ) →ₗ[ℂ] (Param S h d R → ℂ) where
  toFun o := mk 0 0 0 0 0 0 o
  map_add' o o' := by rw [mk_add]; simp
  map_smul' t o := by rw [RingHom.id_apply, mk_smul]; simp

theorem norm_pure_le (o : S.output.α → ℂ) : ‖pure (S := S) (h := h) (d := d) (R := R) o‖ ≤ ‖o‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg o)).mpr fun k => ?_
  rcases k with _ | _ | _ | ⟨⟩ | _ | _ | _ <;> simp [pure, mk, norm_le_pi_norm]


section PureComponents

variable (o : S.output.α → ℂ)

@[simp] theorem P_pure : P (pure (h := h) (d := d) (R := R) o) = 0 := rfl
@[simp] theorem D_pure : D (pure (h := h) (d := d) (R := R) o) = 0 := rfl
@[simp] theorem I_pure : I (pure (h := h) (d := d) (R := R) o) = 0 := rfl
@[simp] theorem c_pure : c (pure (h := h) (d := d) (R := R) o) = 0 := rfl
@[simp] theorem x_pure : x (pure (h := h) (d := d) (R := R) o) = 0 := rfl
@[simp] theorem n_pure : n (pure (h := h) (d := d) (R := R) o) = 0 := rfl
@[simp] theorem output_pure : output (pure (h := h) (d := d) (R := R) o) = o := rfl

end PureComponents

end Param

open Param in
/-- `Presentation.preliminary` without the kernel coordinates. -/
def Restricted {S : MarkedWires.Shape} {h d R : ℕ} (mode : Preliminary)
    (keepI keepC keepX keepN : Bool) (q : Param S h d R → ℂ) : Prop :=
  (match mode with
    | .full => True
    | .constant => ∃ t, P q = Pi.single (DigitBlocks.origin h d) t
    | .zero => P q = 0
    | .scalar => P q = 0 ∧ D q = 0 ∧ I q = 0) ∧
  (keepI = false → I q = 0) ∧ (keepC = false → c q = 0) ∧
  (keepX = false → x q = 0) ∧ (keepN = false → n q = 0)

theorem Restricted.sub {S : MarkedWires.Shape} {h d R : ℕ} {mode : Preliminary}
    {keepI keepC keepX keepN : Bool} {q q' : Param S h d R → ℂ}
    (hq : Restricted mode keepI keepC keepX keepN q)
    (hq' : Restricted mode keepI keepC keepX keepN q') :
    Restricted mode keepI keepC keepX keepN (q - q') := by
  obtain ⟨hm, hI, hC, hX, hN⟩ := hq
  obtain ⟨hm', hI', hC', hX', hN'⟩ := hq'
  refine ⟨?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · cases mode
    · trivial
    · obtain ⟨t, ht⟩ := hm
      obtain ⟨t', ht'⟩ := hm'
      exact ⟨t - t', by rw [Param.P_sub, ht, ht', Pi.single_sub]⟩
    · change Param.P q - Param.P q' = 0
      rw [hm, hm', sub_zero]
    · obtain ⟨h1, h2, h3⟩ := hm
      obtain ⟨h1', h2', h3'⟩ := hm'
      exact ⟨by rw [Param.P_sub, h1, h1', sub_zero], by rw [Param.D_sub, h2, h2', sub_zero],
        by rw [Param.I_sub, h3, h3', sub_zero]⟩
  · rw [Param.I_sub, hI e, hI' e, sub_zero]
  · rw [Param.c_sub, hC e, hC' e, sub_zero]
  · rw [Param.x_sub, hX e, hX' e, sub_zero]
  · rw [Param.n_sub, hN e, hN' e, sub_zero]

theorem Restricted.pure {S : MarkedWires.Shape} {h d R : ℕ} (mode : Preliminary)
    (keepI keepC keepX keepN : Bool) (o : S.output.α → ℂ) :
    Restricted mode keepI keepC keepX keepN (Param.pure (h := h) (d := d) (R := R) o) := by
  refine ⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  cases mode
  · trivial
  · exact ⟨0, by simp [Param.pure]⟩
  · rfl
  · exact ⟨rfl, rfl, rfl⟩

/-! ### Linearity of the active equations -/

section Linear

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {a : HodgeData S H}
  {arc : Bool}

theorem polynomial_add (P P' : Request h d → ℂ) :
    polynomial (P + P') = polynomial P + polynomial P' := by
  simp only [polynomial, Pi.add_apply, map_add, Finset.sum_add_distrib]

theorem polynomial_smul (t : ℂ) (P : Request h d → ℂ) :
    polynomial (t • P) = t • polynomial P := by
  simp only [polynomial, Pi.smul_apply, map_smul, Finset.smul_sum]

theorem polynomial_sub (P P' : Request h d → ℂ) :
    polynomial (P - P') = polynomial P - polynomial P' := by
  simp only [polynomial, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

theorem Extension.out_sub (o o' : S.output.α → ℂ) :
    Extension.out a (o - o') = Extension.out a o - Extension.out a o' := by
  simp only [Extension.out, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

theorem pointColumn_add {σ : Type} {n : ℕ} (x y : Ambient.Space ℂ σ (n + 1)) :
    JetArc.pointColumn (x + y) = JetArc.pointColumn x + JetArc.pointColumn y :=
  Prod.ext rfl (add_zero 0).symm

theorem pointColumn_smul {σ : Type} {n : ℕ} (t : ℂ) (x : Ambient.Space ℂ σ (n + 1)) :
    JetArc.pointColumn (t • x) = t • JetArc.pointColumn x :=
  Prod.ext rfl (smul_zero t).symm

theorem constantColumn_eq {σ : Type} {n : ℕ} (t : ℂ) :
    JetArc.constantColumn σ n t = t • JetArc.constantColumn σ n 1 := by
  rw [JetArc.constantColumn, JetArc.constantColumn, ← pointColumn_smul, map_one,
    ← Algebra.algebraMap_eq_smul_one]

namespace Location

variable (b : Location a arc) (i : Fin R)

/-- `effect` as a linear map on the parameters. -/
def effectL : (Param S h d R → ℂ) →ₗ[ℂ] Ambient.Joint a.jets.pointVariables.α i.val where
  toFun q := b.effect i (Param.P q) (Param.I q) (Param.c q) (Param.x q) (Param.n q)
  map_add' q q' := by
    simp only [effect, Param.P_add, Param.I_add, Param.c_add, Param.x_add, Param.n_add,
      polynomial_add, map_add, pointColumn_add, constantColumn_eq (Param.c q + Param.c q'),
      constantColumn_eq (Param.c q), constantColumn_eq (Param.c q'), Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
    abel
  map_smul' t q := by
    have hP : Param.P (t • q) = t • Param.P q := rfl
    have hI : Param.I (t • q) = t • Param.I q := rfl
    have hc : Param.c (t • q) = t * Param.c q := rfl
    have hx : Param.x (t • q) = t • Param.x q := rfl
    have hn : Param.n (t • q) = t • Param.n q := rfl
    simp only [effect, hP, hI, hc, hx, hn, polynomial_smul, map_smul, pointColumn_smul,
      constantColumn_eq (t * Param.c q), constantColumn_eq (Param.c q), Pi.smul_apply,
      smul_eq_mul, mul_smul, Finset.smul_sum, smul_add, RingHom.id_apply]

@[simp] theorem effectL_apply (q : Param S h d R → ℂ) :
    b.effectL i q = b.effect i (Param.P q) (Param.I q) (Param.c q) (Param.x q) (Param.n q) :=
  rfl

end Location

namespace Extension

variable {b : Location a arc} (E : Extension b)

theorem matchesRows_sub (i : Fin R) {P P' : Request h d → ℂ} {D D' : Coeff h d R → ℂ}
    (hm : E.matchesRows i P D) (hm' : E.matchesRows i P' D') :
    E.matchesRows i (P - P') (D - D') := by
  intro μ
  have hr : Extension.row (D - D') μ = Extension.row D μ - Extension.row D' μ :=
    polynomial_sub _ _
  rw [hr, polynomial_sub]
  simp only [map_sub]
  rw [coeff_sub_apply, hm μ, hm' μ]

theorem scalar_sub (i : Fin R) {P P' : Request h d → ℂ} {I I' : S.equations.α → ℂ}
    {c c' : ℂ} {x x' n n' : S.inputs.α → ℂ} {o o' : S.output.α → ℂ}
    (hs : E.scalar i P I c x n o) (hs' : E.scalar i P' I' c' x' n' o') :
    E.scalar i (P - P') (I - I') (c - c') (x - x') (n - n') (o - o') := by
  unfold Extension.scalar at hs hs' ⊢
  have he : b.effect i (P - P') (I - I') (c - c') (x - x') (n - n') =
      b.effect i P I c x n - b.effect i P' I' c' x' n' :=
    (b.effectL i).map_sub (Param.mk P 0 I c x n 0) (Param.mk P' 0 I' c' x' n' 0)
  rw [out_sub, map_sub, map_sub, he, a.includeJet_sub, mul_sub]
  linear_combination hs - hs'

theorem outputStep_sub {r : ℤ} {o o' : S.output.α → ℂ} (ho : E.outputStep r o)
    (ho' : E.outputStep r o') : E.outputStep r (o - o') := by
  intro j hj
  rw [out_sub, map_sub, coeff_sub_apply, ho j hj, ho' j hj, sub_zero]

/-- `Extension.active` on the parameters. -/
def activeAt (r : ℤ) (q : Param S h d R → ℂ) : Prop :=
  E.active r (Param.P q) (Param.D q) (Param.I q) (Param.c q) (Param.x q) (Param.n q)
    (Param.output q)

theorem activeAt_sub {r : ℤ} {q q' : Param S h d R → ℂ} (hq : E.activeAt r q)
    (hq' : E.activeAt r q') : E.activeAt r (q - q') := by
  obtain ⟨h1, h2⟩ := hq
  obtain ⟨h1', h2'⟩ := hq'
  refine ⟨fun i hi => ⟨E.matchesRows_sub i (h1 i hi).1 (h1' i hi).1,
    E.scalar_sub i (h1 i hi).2 (h1' i hi).2⟩, fun hr => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h2 hr
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2' hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, E.outputStep_sub a7 b7⟩
  · change Param.P q - Param.P q' = 0
    rw [a1, b1, sub_zero]
  · change Param.D q - Param.D q' = 0
    rw [a2, b2, sub_zero]
  · change Param.I q - Param.I q' = 0
    rw [a3, b3, sub_zero]
  · change Param.c q - Param.c q' = 0
    rw [a4, b4, sub_zero]
  · change Param.x q - Param.x q' = 0
    rw [a5, b5, sub_zero]
  · change Param.n q - Param.n q' = 0
    rw [a6, b6, sub_zero]

end Extension

end Linear

/-! ### The effect on a restriction, rescaled -/

namespace Outputs

section Rescale

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {A : HodgeData S H}

/-- Indicator of a kept block. -/
def flag (keep : Bool) : ℂ := if keep then 1 else 0

/-- Whether the restriction keeps the constant polynomial. -/
def keepP : Preliminary → ℂ
  | .constant => 1
  | _ => 0

/-- Whether the restriction keeps the equation inputs. -/
def keepE (mode : Preliminary) (keepI : Bool) : ℂ :=
  match mode with
  | .scalar => 0
  | _ => flag keepI

theorem flag_mul_self (keep : Bool) : flag keep * flag keep = flag keep := by
  cases keep <;> simp [flag]

theorem keepP_mul_self (mode : Preliminary) : keepP mode * keepP mode = keepP mode := by
  cases mode <;> simp [keepP]

theorem keepE_mul_self (mode : Preliminary) (keepI : Bool) :
    keepE mode keepI * keepE mode keepI = keepE mode keepI := by
  cases mode <;> simp [keepE, flag_mul_self]

/-- The coordinates of a restriction that carry an effect. The diagonal
coordinate at the origin is matched to the constant polynomial. -/
def keep (mode : Preliminary) (keepI keepC keepX : Bool) :
    (Param S h d R → ℂ) →ₗ[ℂ] (Param S h d R → ℂ) where
  toFun q := Param.mk
    (keepP mode • Pi.single (DigitBlocks.origin h d) (Param.P q (DigitBlocks.origin h d)))
    (keepP mode • Pi.single (DigitBlocks.origin h d, DigitBlocks.origin h (R - 1))
      (Param.P q (DigitBlocks.origin h d)))
    (keepE mode keepI • Param.I q) (flag keepC * Param.c q) (flag keepX • Param.x q) 0 0
  map_add' q q' := by
    rw [Param.mk_add]
    simp only [Param.P_add, Param.I_add, Param.c_add, Param.x_add, Pi.add_apply,
      Pi.single_add, smul_add, mul_add, add_zero]
  map_smul' t q := by
    rw [RingHom.id_apply, Param.mk_smul]
    have hP : Param.P (t • q) (DigitBlocks.origin h d) =
      t • Param.P q (DigitBlocks.origin h d) := rfl
    have hI : Param.I (t • q) = t • Param.I q := rfl
    have hc : Param.c (t • q) = t * Param.c q := rfl
    have hx : Param.x (t • q) = t • Param.x q := rfl
    simp only [hP, hI, hc, hx, Pi.single_smul', smul_comm t, smul_zero, mul_left_comm t]

variable {mode : Preliminary} {keepI keepC keepX : Bool} (q : Param S h d R → ℂ)

@[simp] theorem P_keep : Param.P (keep mode keepI keepC keepX q) =
    keepP mode • Pi.single (DigitBlocks.origin h d) (Param.P q (DigitBlocks.origin h d)) := rfl
@[simp] theorem D_keep : Param.D (keep mode keepI keepC keepX q) =
    keepP mode • Pi.single (DigitBlocks.origin h d, DigitBlocks.origin h (R - 1))
      (Param.P q (DigitBlocks.origin h d)) := rfl
@[simp] theorem I_keep : Param.I (keep mode keepI keepC keepX q) = keepE mode keepI • Param.I q :=
  rfl
@[simp] theorem c_keep : Param.c (keep mode keepI keepC keepX q) = flag keepC * Param.c q := rfl
@[simp] theorem x_keep : Param.x (keep mode keepI keepC keepX q) = flag keepX • Param.x q := rfl
@[simp] theorem n_keep : Param.n (keep mode keepI keepC keepX q) = 0 := rfl
@[simp] theorem output_keep : Param.output (keep mode keepI keepC keepX q) = 0 := rfl

theorem P_keep_single : Param.P (keep mode keepI keepC keepX q) =
    Pi.single (DigitBlocks.origin h d)
      (Param.P (keep mode keepI keepC keepX q) (DigitBlocks.origin h d)) := by
  rw [P_keep, Pi.smul_apply, Pi.single_eq_same, Pi.single_smul']

theorem keep_keep : keep mode keepI keepC keepX (keep mode keepI keepC keepX q) =
    keep mode keepI keepC keepX q := by
  have hk : ∀ {ι : Type} [DecidableEq ι] (i : ι) (v : ℂ),
      keepP mode • Pi.single i (keepP mode * v) = keepP mode • (Pi.single i v : ι → ℂ) := by
    intro ι _ i v
    rw [← smul_eq_mul, Pi.single_smul', smul_smul, keepP_mul_self]
  conv_rhs => rw [← Param.eta (keep mode keepI keepC keepX q)]
  conv_lhs => rw [← Param.eta (keep mode keepI keepC keepX (keep mode keepI keepC keepX q))]
  simp only [P_keep, D_keep, I_keep, c_keep, x_keep, n_keep, output_keep, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, ← mul_assoc, flag_mul_self, smul_smul, keepE_mul_self, hk]

theorem restricted_keep (keepN : Bool) :
    Restricted mode keepI keepC keepX keepN (keep mode keepI keepC keepX q) := by
  refine ⟨?_, fun e => ?_, fun e => ?_, fun e => ?_, fun _ => rfl⟩
  · cases mode
    · trivial
    · exact ⟨Param.P q (DigitBlocks.origin h d), by simp [keepP]⟩
    · simp [keepP]
    · exact ⟨by simp [keepP], by simp [keepP], by simp [keepE]⟩
  · rw [I_keep, e]
    cases mode <;> simp [keepE, flag]
  · rw [c_keep, e]
    simp [flag]
  · rw [x_keep, e]
    simp [flag]

theorem exp_eq_zero_iff (μ : Request h d) :
    Finsupp.equivFunOnFinite.symm μ.exp = 0 ↔ μ = DigitBlocks.origin h d := by
  constructor
  · intro he
    exact Request.ext fun j => congrArg (fun m : Fin h →₀ ℕ => m j) he
  · rintro rfl
    exact Finsupp.equivFunOnFinite_symm_coe (0 : Fin h →₀ ℕ)

/-- The constant polynomial with the matching diagonal coordinate satisfies the
induced active equations on D, for every lift. -/
theorem matchesRows_single {arc : Bool} {b : Location A arc} (E : Extension b) (i : Fin R)
    (t : ℂ) : E.matchesRows i (Pi.single (DigitBlocks.origin h d) t)
      (Pi.single (DigitBlocks.origin h d, DigitBlocks.origin h (R - 1)) t) := by
  classical
  intro μ
  have hc : coeff (Finsupp.equivFunOnFinite.symm μ.exp) ((b.relative i).rows (C t)) =
      if Finsupp.equivFunOnFinite.symm μ.exp = 0 then
        algebraMap ℂ (Ambient.Space ℂ (Fin h) (i.val + 1)) t else 0 :=
    (b.relative i).constant_lift t _
  rw [polynomial_origin, hc]
  by_cases hμ : μ = DigitBlocks.origin h d
  · subst hμ
    have hrow : Extension.row (Pi.single (DigitBlocks.origin h d,
        DigitBlocks.origin h (R - 1)) t) (DigitBlocks.origin h d) = C t := by
      unfold Extension.row
      have hf : (fun ν : Request h (R - 1) => Pi.single (M := fun _ => ℂ)
          (DigitBlocks.origin h d, DigitBlocks.origin h (R - 1)) t
          (DigitBlocks.origin h d, ν)) = Pi.single (DigitBlocks.origin h (R - 1)) t := by
        funext ν
        by_cases hν : ν = DigitBlocks.origin h (R - 1)
        · subst hν
          simp
        · rw [Pi.single_eq_of_ne (fun he => hν (Prod.ext_iff.mp he).2),
            Pi.single_eq_of_ne hν]
      rw [hf, polynomial_origin]
    rw [hrow, Ambient.taylor, aeval_C, AlgEquiv.commutes,
      ite_eq_left_of_eq_true _ _ (eq_true ((exp_eq_zero_iff _).mpr rfl))]
  · have hrow : Extension.row (Pi.single (DigitBlocks.origin h d,
        DigitBlocks.origin h (R - 1)) t) μ = 0 := by
      unfold Extension.row
      have hf : (fun ν : Request h (R - 1) => Pi.single (M := fun _ => ℂ)
          (DigitBlocks.origin h d, DigitBlocks.origin h (R - 1)) t (μ, ν)) = 0 := by
        funext ν
        exact Pi.single_eq_of_ne (fun he => hμ (Prod.ext_iff.mp he).1) _
      rw [hf]
      simp [polynomial]
    rw [hrow, map_zero, map_zero,
      ite_eq_right_of_eq_false _ _ (eq_false fun he => hμ ((exp_eq_zero_iff _).mp he))]

theorem matchesRows_keep {arc : Bool} {b : Location A arc} (E : Extension b) (i : Fin R) :
    E.matchesRows i (Param.P (keep mode keepI keepC keepX q))
      (Param.D (keep mode keepI keepC keepX q)) := by
  rw [P_keep, D_keep, ← Pi.single_smul', ← Pi.single_smul']
  exact matchesRows_single E i _

/-- The effect of a vector whose polynomial is constant, at a lift on the common side. -/
def weff (b : Location A false) (i : Fin R) :
    (Param S h d R → ℂ) →ₗ[ℂ] Ambient.Joint A.jets.pointVariables.α i.val where
  toFun q := (Param.P q (DigitBlocks.origin h d) + Param.c q) •
      JetArc.constantColumn A.jets.pointVariables.α i.val 1 +
    ∑ j, Param.I q j • b.equation i j + ∑ j, Param.x q j • b.input i j
  map_add' q q' := by
    simp only [Param.P_add, Param.c_add, Param.I_add, Param.x_add, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
    abel
  map_smul' t q := by
    have hP : Param.P (t • q) = t • Param.P q := rfl
    have hI : Param.I (t • q) = t • Param.I q := rfl
    have hc : Param.c (t • q) = t * Param.c q := rfl
    have hx : Param.x (t • q) = t • Param.x q := rfl
    simp only [hP, hI, hc, hx, Pi.smul_apply, smul_eq_mul, ← mul_add, mul_smul, smul_add,
      Finset.smul_sum, RingHom.id_apply]

theorem negative_eq_zero (b : Location A false) (i : Fin R) (j : S.inputs.α) :
    b.negative i j = 0 := rfl

theorem effect_eq_weff (b : Location A false) (i : Fin R) (q : Param S h d R → ℂ)
    (hP : Param.P q = Pi.single (DigitBlocks.origin h d) (Param.P q (DigitBlocks.origin h d))) :
    b.effectL i q = weff b i q := by
  set t := Param.P q (DigitBlocks.origin h d)
  change b.effect i (Param.P q) (Param.I q) (Param.c q) (Param.x q) (Param.n q) =
    (t + Param.c q) • JetArc.constantColumn A.jets.pointVariables.α i.val 1 +
      ∑ j, Param.I q j • b.equation i j + ∑ j, Param.x q j • b.input i j
  rw [hP, Location.effect, polynomial_origin, aeval_C]
  simp only [negative_eq_zero, smul_zero, add_zero, add_smul]
  rw [show JetArc.pointColumn (algebraMap ℂ (Ambient.Space ℂ A.jets.pointVariables.α
      (i.val + 1)) t) = JetArc.constantColumn A.jets.pointVariables.α i.val t from rfl,
    constantColumn_eq t, constantColumn_eq (Param.c q)]
  abel

/-- The columns of the scalar inputs after rescaling. -/
def col₀ (A : HodgeData S H) (i : Fin R) (j : S.inputs.α) :
    Ambient.Joint A.jets.pointVariables.α i.val :=
  match A.jets.inputColumns j with
  | .inl m => JetArc.polynomialColumn A.jets.common (monomial m.val 1)
  | .inr k => JetArc.timePower A.jets.pointVariables.α i.val 1 (k.val + 1)

/-- The effect after rescaling. It depends only on the Hodge data. -/
def weff₀ (A : HodgeData S H) (i : Fin R) :
    (Param S h d R → ℂ) →ₗ[ℂ] Ambient.Joint A.jets.pointVariables.α i.val where
  toFun q := (Param.P q (DigitBlocks.origin h d) + Param.c q) •
      JetArc.constantColumn A.jets.pointVariables.α i.val 1 +
    ∑ j, Param.I q j • JetArc.polynomialColumn A.jets.common (A.jets.equationColumn j) +
    ∑ j, Param.x q j • col₀ A i j
  map_add' q q' := by
    simp only [Param.P_add, Param.c_add, Param.I_add, Param.x_add, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
    abel
  map_smul' t q := by
    have hP : Param.P (t • q) = t • Param.P q := rfl
    have hI : Param.I (t • q) = t • Param.I q := rfl
    have hc : Param.c (t • q) = t * Param.c q := rfl
    have hx : Param.x (t • q) = t • Param.x q := rfl
    simp only [hP, hI, hc, hx, Pi.smul_apply, smul_eq_mul, ← mul_add, mul_smul, smul_add,
      Finset.smul_sum, RingHom.id_apply]

/-- Rescale the positive time coefficients by powers of the time centre. -/
def timeScale {σ : Type} {n : ℕ} (θ : ℂ) : Ambient.Joint σ n →ₗ[ℂ] Ambient.Joint σ n :=
  LinearMap.prodMap LinearMap.id (LinearMap.pi fun m : Fin n => θ ^ (m.val + 1) • LinearMap.proj m)

theorem timeScale_apply {σ : Type} {n : ℕ} (θ : ℂ) (y : Ambient.Joint σ n) :
    timeScale θ y = (y.1, fun m => θ ^ (m.val + 1) * y.2 m) := rfl

theorem timeScale_pointColumn {σ : Type} {n : ℕ} (θ : ℂ) (y : Ambient.Space ℂ σ (n + 1)) :
    timeScale θ (JetArc.pointColumn y) = JetArc.pointColumn y := by
  rw [timeScale_apply]
  exact Prod.ext rfl (funext fun m => mul_zero _)

theorem coeff_X_add_C_pow (θ : ℂ) (k j : ℕ) :
    PowerSeries.coeff j ((PowerSeries.X + PowerSeries.C θ) ^ k) = θ ^ (k - j) * k.choose j := by
  rw [← Polynomial.coe_X, ← Polynomial.coe_C, ← Polynomial.coe_add, ← Polynomial.coe_pow,
    Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow]

theorem timeScale_timePower {σ : Type} {n : ℕ} (θ : ℂ) (k : ℕ) :
    timeScale θ (JetArc.timePower σ n θ k) = θ ^ k • JetArc.timePower σ n 1 k := by
  have hc : ∀ j : ℕ, θ ^ j * (θ ^ (k - j) * k.choose j) =
      θ ^ k * ((1 : ℂ) ^ (k - j) * k.choose j) := by
    intro j
    rcases le_or_gt j k with hj | hj
    · rw [one_pow, one_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
    · rw [Nat.choose_eq_zero_of_lt hj]
      simp
  rw [timeScale_apply]
  refine Prod.ext ?_ (funext fun m => ?_)
  · change TimeJet.coeff n 0 (TimeJet.project n ((PowerSeries.X + PowerSeries.C θ) ^ k)) • _ =
      θ ^ k • (TimeJet.coeff n 0 (TimeJet.project n ((PowerSeries.X + PowerSeries.C 1) ^ k)) • _)
    rw [TimeJet.coeff_project, TimeJet.coeff_project, Fin.val_zero, coeff_X_add_C_pow,
      coeff_X_add_C_pow, smul_smul]
    congr 1
    simp
  · change θ ^ (m.val + 1) * TimeJet.coeff n m.succ (TimeJet.project n
        ((PowerSeries.X + PowerSeries.C θ) ^ k)) =
      θ ^ k * TimeJet.coeff n m.succ (TimeJet.project n ((PowerSeries.X + PowerSeries.C 1) ^ k))
    rw [TimeJet.coeff_project, TimeJet.coeff_project, Fin.val_succ, coeff_X_add_C_pow,
      coeff_X_add_C_pow]
    exact hc _

/-- Multiply each scalar input by a factor. -/
def inputScaleL (w : S.inputs.α → ℂ) : (Param S h d R → ℂ) →ₗ[ℂ] (Param S h d R → ℂ) where
  toFun q := Param.mk (Param.P q) (Param.D q) (Param.I q) (Param.c q) (w * Param.x q)
    (Param.n q) (Param.output q)
  map_add' q q' := by
    rw [Param.mk_add]
    simp only [Param.P_add, Param.D_add, Param.I_add, Param.c_add, Param.x_add, Param.n_add,
      Param.output_add, mul_add]
  map_smul' t q := by
    rw [RingHom.id_apply, Param.mk_smul]
    have hx : Param.x (t • q) = t • Param.x q := rfl
    rw [hx, mul_smul_comm]
    rfl

section InputScale

variable (w : S.inputs.α → ℂ)

@[simp] theorem P_inputScaleL : Param.P (inputScaleL w q) = Param.P q := rfl
@[simp] theorem D_inputScaleL : Param.D (inputScaleL w q) = Param.D q := rfl
@[simp] theorem I_inputScaleL : Param.I (inputScaleL w q) = Param.I q := rfl
@[simp] theorem c_inputScaleL : Param.c (inputScaleL w q) = Param.c q := rfl
@[simp] theorem x_inputScaleL : Param.x (inputScaleL w q) = w * Param.x q := rfl
@[simp] theorem n_inputScaleL : Param.n (inputScaleL w q) = Param.n q := rfl
@[simp] theorem output_inputScaleL : Param.output (inputScaleL w q) = Param.output q := rfl

end InputScale

theorem inputScaleL_inputScaleL {w w' : S.inputs.α → ℂ} (hw : ∀ j, w j * w' j = 1)
    (q : Param S h d R → ℂ) : inputScaleL w (inputScaleL w' q) = q := by
  conv_rhs => rw [← Param.eta q]
  conv_lhs => rw [← Param.eta (inputScaleL w (inputScaleL w' q))]
  simp only [P_inputScaleL, D_inputScaleL, I_inputScaleL, c_inputScaleL, x_inputScaleL,
    n_inputScaleL, output_inputScaleL, ← mul_assoc, show w * w' = 1 from funext hw, one_mul]

theorem keep_inputScaleL (w : S.inputs.α → ℂ) (q : Param S h d R → ℂ) :
    keep mode keepI keepC keepX (inputScaleL w q) =
      inputScaleL w (keep mode keepI keepC keepX q) := by
  conv_rhs => rw [← Param.eta (inputScaleL w (keep mode keepI keepC keepX q))]
  conv_lhs => rw [← Param.eta (keep mode keepI keepC keepX (inputScaleL w q))]
  simp only [P_inputScaleL, D_inputScaleL, I_inputScaleL, c_inputScaleL, x_inputScaleL,
    n_inputScaleL, output_inputScaleL, P_keep, D_keep, I_keep, c_keep, x_keep, n_keep,
    output_keep, mul_smul_comm]

/-- The rescaling factor of an input column. -/
def inputWeight (b : Location A false) (j : S.inputs.α) : ℂ :=
  b.inputScale j * match A.jets.inputColumns j with
    | .inl _ => 1
    | .inr k => b.theta ^ (k.val + 1)

theorem inputWeight_ne_zero (b : Location A false) (j : S.inputs.α) : inputWeight b j ≠ 0 := by
  unfold inputWeight
  refine mul_ne_zero (b.inputScale_ne j) ?_
  split
  · exact one_ne_zero
  · exact pow_ne_zero _ b.theta_ne

/-- After dividing the inputs by their weights and rescaling the time
coefficients, the effect no longer depends on the lift. -/
theorem timeScale_weff (b : Location A false) (i : Fin R) (q : Param S h d R → ℂ) :
    timeScale b.theta (weff b i (inputScaleL (fun j => (inputWeight b j)⁻¹) q)) =
      weff₀ A i q := by
  change timeScale b.theta ((Param.P q (DigitBlocks.origin h d) + Param.c q) •
      JetArc.constantColumn A.jets.pointVariables.α i.val 1 +
    ∑ j, Param.I q j • b.equation i j +
    ∑ j, ((inputWeight b j)⁻¹ * Param.x q j) • b.input i j) = _
  simp only [map_add, map_sum, map_smul]
  have he : ∀ j, timeScale b.theta (b.equation i j) =
      JetArc.polynomialColumn A.jets.common (A.jets.equationColumn j) := fun j =>
    timeScale_pointColumn _ _
  have hx : ∀ j, ((inputWeight b j)⁻¹ * Param.x q j) • timeScale b.theta (b.input i j) =
      Param.x q j • col₀ A i j := by
    intro j
    unfold Location.input inputWeight col₀
    rcases A.jets.inputColumns j with m | k
    · change ((b.inputScale j * 1)⁻¹ * Param.x q j) •
        timeScale b.theta (b.inputScale j • JetArc.pointColumn _) = _
      rw [map_smul, timeScale_pointColumn, smul_smul, mul_one, mul_comm _ (Param.x q j),
        mul_assoc, inv_mul_cancel₀ (b.inputScale_ne j), mul_one]
      rfl
    · change ((b.inputScale j * b.theta ^ (k.val + 1))⁻¹ * Param.x q j) •
        timeScale b.theta (b.inputScale j • JetArc.timePower _ _ b.theta (k.val + 1)) = _
      rw [map_smul, timeScale_timePower, smul_smul, smul_smul]
      refine congrArg₂ (· • ·) ?_ rfl
      have hs := b.inputScale_ne j
      have ht := pow_ne_zero (k.val + 1) b.theta_ne
      field_simp
  simp only [he, hx]
  rw [show timeScale b.theta (JetArc.constantColumn A.jets.pointVariables.α i.val 1) =
    JetArc.constantColumn A.jets.pointVariables.α i.val 1 from timeScale_pointColumn _ _]
  rfl

theorem timeScale_injective {σ : Type} {n : ℕ} {θ : ℂ} (hθ : θ ≠ 0) :
    Function.Injective (timeScale (σ := σ) (n := n) θ) := by
  intro y y' he
  rw [timeScale_apply, timeScale_apply] at he
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  exact Prod.ext h1 (funext fun m => mul_left_cancel₀ (pow_ne_zero _ hθ) (congrFun h2 m))

theorem norm_jointCoeff_timeScale_le {σ : Type} [Finite σ] {n N : ℕ} (hn : n ≤ N) {θ : ℂ}
    {M : ℝ} (hM : 1 ≤ M) (hθ : ‖θ‖ ≤ M) (y : Ambient.Joint σ n) :
    ‖jointCoeff σ n (timeScale θ y)‖ ≤ M ^ N * ‖jointCoeff σ n y‖ := by
  have hMN : 1 ≤ M ^ N := one_le_pow₀ hM
  have h0 : 0 ≤ ‖jointCoeff σ n y‖ := norm_nonneg _
  rw [timeScale_apply]
  change ‖(jetCoeff σ (n + 1) y.1, fun m : Fin n => θ ^ (m.val + 1) * y.2 m)‖ ≤
    M ^ N * ‖(jetCoeff σ (n + 1) y.1, y.2)‖
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le ((le_max_left _ _).trans (le_mul_of_one_le_left (by positivity) hMN)) ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  rw [norm_mul, norm_pow]
  calc ‖θ‖ ^ (m.val + 1) * ‖y.2 m‖ ≤ M ^ N * ‖y.2‖ := by
        gcongr
        · exact (pow_le_pow_left₀ (norm_nonneg _) hθ _).trans
            (pow_le_pow_right₀ hM (by omega))
        · exact norm_le_pi_norm y.2 m
    _ ≤ M ^ N * max ‖jetCoeff σ (n + 1) y.1‖ ‖y.2‖ := by
        gcongr
        exact le_max_right _ _

theorem norm_inputScaleL_le {S : MarkedWires.Shape} {h d R : ℕ} {w : S.inputs.α → ℂ} {K : ℝ}
    (hK : 1 ≤ K) (hw : ∀ j, ‖w j‖ ≤ K) (q : Param S h d R → ℂ) :
    ‖inputScaleL w q‖ ≤ K * ‖q‖ := by
  have hq : ‖q‖ ≤ K * ‖q‖ := le_mul_of_one_le_left (norm_nonneg _) hK
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  rcases k with μ | z | j | ⟨⟩ | j | j | j
  · exact (norm_le_pi_norm q _).trans hq
  · exact (norm_le_pi_norm q _).trans hq
  · exact (norm_le_pi_norm q _).trans hq
  · exact (norm_le_pi_norm q _).trans hq
  · change ‖w j * q _‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hw j) (norm_le_pi_norm q _) (norm_nonneg _) (by positivity)
  · exact (norm_le_pi_norm q _).trans hq
  · exact (norm_le_pi_norm q _).trans hq

/-- The output polynomial as a linear map. -/
def outL (A : HodgeData S H) : (S.output.α → ℂ) →ₗ[ℂ] MvPolynomial A.outputVariables.α ℂ where
  toFun := Extension.out A
  map_add' o o' := by
    simp only [Extension.out, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' t o := by
    simp only [Extension.out, Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

theorem restricted_P_single (hmode : mode ≠ .full) {keepN : Bool}
    (hq : Restricted mode keepI keepC keepX keepN q) :
    Param.P q = Pi.single (DigitBlocks.origin h d) (Param.P q (DigitBlocks.origin h d)) := by
  obtain ⟨hm, -⟩ := hq
  cases mode
  · exact absurd rfl hmode
  · obtain ⟨t, ht⟩ := hm
    rw [ht, Pi.single_eq_same]
  · change Param.P q = 0 at hm
    rw [hm]
    simp
  · rw [hm.1]
    simp

theorem weff_keep (hmode : mode ≠ .full) {keepN : Bool}
    (hq : Restricted mode keepI keepC keepX keepN q) (b : Location A false) (i : Fin R) :
    weff b i (keep mode keepI keepC keepX q) = weff b i q := by
  have hP := restricted_P_single q hmode hq
  obtain ⟨hm, hI, hC, hX, -⟩ := hq
  have e1 : Param.P (keep mode keepI keepC keepX q) (DigitBlocks.origin h d) =
      Param.P q (DigitBlocks.origin h d) := by
    rw [P_keep, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    cases mode
    · exact absurd rfl hmode
    · exact one_mul _
    · change Param.P q = 0 at hm
      rw [hm]
      simp
    · rw [hm.1]
      simp
  have e2 : Param.I (keep mode keepI keepC keepX q) = Param.I q := by
    rw [I_keep]
    cases mode
    · exact absurd rfl hmode
    all_goals first
      | (rw [hm.2.2]; simp)
      | (cases keepI
         · rw [hI rfl]; simp
         · simp [keepE, flag])
  have e3 : Param.c (keep mode keepI keepC keepX q) = Param.c q := by
    rw [c_keep]
    cases keepC
    · rw [hC rfl]; simp
    · simp [flag]
  have e4 : Param.x (keep mode keepI keepC keepX q) = Param.x q := by
    rw [x_keep]
    cases keepX
    · rw [hX rfl]; simp
    · simp [flag]
  simp only [weff, LinearMap.coe_mk, AddHom.coe_mk, e1, e2, e3, e4]

end Rescale

section Step

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

theorem Restricted.add {mode : Preliminary} {keepI keepC keepX keepN : Bool}
    {q q' : Param S h d R → ℂ} (hq : Restricted mode keepI keepC keepX keepN q)
    (hq' : Restricted mode keepI keepC keepX keepN q') :
    Restricted mode keepI keepC keepX keepN (q + q') := by
  have h0 : Restricted mode keepI keepC keepX keepN (0 : Param S h d R → ℂ) := by
    have := Restricted.pure (S := S) (h := h) (d := d) (R := R) mode keepI keepC keepX keepN
      (0 : S.output.α → ℂ)
    rwa [map_zero] at this
  simpa using hq.sub (h0.sub hq')

theorem norm_inv_inputWeight_le {A : HodgeData S H} {b : Location A false} {E : Extension b}
    {B : ℝ} (hconv : Conversion E B) (j : S.inputs.α) :
    ‖(inputWeight b j)⁻¹‖ ≤ max 1 B ^ R := by
  have hM : 1 ≤ max 1 B := le_max_left _ _
  have hR : 1 ≤ R := A.order_pos
  have hs : ‖(b.inputScale j)⁻¹‖ ≤ max 1 B := (hconv.input j).2.trans (le_max_right _ _)
  have ht : ‖b.theta⁻¹‖ ≤ max 1 B := hconv.time.2.trans (le_max_right _ _)
  unfold inputWeight
  rw [mul_inv, norm_mul]
  split
  · rw [inv_one, norm_one, mul_one]
    exact hs.trans (le_self_pow₀ hM (by omega))
  · next k _ =>
    rw [← inv_pow, norm_pow]
    calc ‖(b.inputScale j)⁻¹‖ * ‖b.theta⁻¹‖ ^ (k.val + 1)
        ≤ max 1 B * max 1 B ^ (k.val + 1) := by gcongr
      _ = max 1 B ^ (k.val + 2) := by ring
      _ ≤ max 1 B ^ R := pow_le_pow_right₀ hM (by omega)

theorem norm_jetCoeff_taylor_out_le (A : HodgeData S H) (n : ℕ)
    (c : A.outputVariables.α → ℂ) {β : ℝ} (hβ1 : 1 ≤ β) (hβ : ∀ j, 1 + ‖c j‖ ≤ β)
    (o : S.output.α → ℂ) :
    ‖jetCoeff _ n (Ambient.taylor n c (Extension.out A o))‖ ≤
      Fintype.card S.output.α *
        (((Fintype.card (Low A.outputVariables.α n) + 1) * β) ^ (2 * R) * ‖o‖) := by
  set L : ℝ := (Fintype.card (Low A.outputVariables.α n) : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hY : 1 ≤ (L + 1) * β := one_le_mul_of_one_le_of_one_le (by linarith) hβ1
  have hmon : ∀ l, ‖jetCoeff _ n (Ambient.taylor n c (monomial (A.outputColumns l).val 1))‖ ≤
      ((L + 1) * β) ^ (2 * R) := by
    intro l
    refine (norm_jetCoeff_taylor_monomial_le c (by linarith) hβ _ _ rfl).trans ?_
    calc (L * β) ^ (A.outputColumns l).val.degree
        ≤ ((L + 1) * β) ^ (A.outputColumns l).val.degree := by
          gcongr
          linarith
      _ ≤ ((L + 1) * β) ^ (2 * R) := by
          apply pow_le_pow_right₀ hY
          have := (A.outputColumns l).prop
          omega
  have hout : Extension.out A o = ∑ l, o l • monomial (A.outputColumns l).val (1 : ℂ) := by
    simp only [Extension.out, smul_monomial, smul_eq_mul, mul_one]
  rw [hout, map_sum, map_sum]
  calc ‖∑ l, jetCoeff _ n (Ambient.taylor n c (o l • monomial (A.outputColumns l).val 1))‖
      ≤ ∑ l, ‖jetCoeff _ n (Ambient.taylor n c (o l • monomial (A.outputColumns l).val 1))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _l : S.output.α, ((L + 1) * β) ^ (2 * R) * ‖o‖ := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [map_smul, map_smul, norm_smul, mul_comm]
        exact mul_le_mul (hmon l) (norm_le_pi_norm o l) (norm_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- `keep` copies some coordinates and drops the others. -/
theorem norm_keep_le {mode : Preliminary} {keepI keepC keepX : Bool} (q : Param S h d R → ℂ) :
    ‖keep mode keepI keepC keepX q‖ ≤ ‖q‖ := by
  have hq : ∀ k, ‖q k‖ ≤ ‖q‖ := norm_le_pi_norm q
  have hm : ∀ {t : ℂ} (k), ‖t‖ ≤ 1 → ‖t * q k‖ ≤ ‖q‖ := fun k ht => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (hq k)
  have hP : ‖keepP mode‖ ≤ 1 := by cases mode <;> simp [keepP]
  have hE : ‖keepE mode keepI‖ ≤ 1 := by cases mode <;> cases keepI <;> simp [keepE, flag]
  have hf : ∀ b, ‖flag b‖ ≤ 1 := fun b => by cases b <;> simp [flag]
  have hs : ∀ {ι : Type} [DecidableEq ι] (o j : ι),
      ‖keepP mode * (Pi.single o (q (.inl (DigitBlocks.origin h d))) : ι → ℂ) j‖ ≤ ‖q‖ := by
    intro ι _ o j
    by_cases hj : j = o
    · subst hj
      rw [Pi.single_eq_same]
      exact hm _ hP
    · rw [Pi.single_eq_of_ne hj, mul_zero, norm_zero]
      exact norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr fun k => ?_
  rcases k with μ | z | j | ⟨⟩ | j | j | j
  · exact hs (DigitBlocks.origin h d) μ
  · exact hs (DigitBlocks.origin h d, DigitBlocks.origin h (R - 1)) z
  · exact hm (.inr (.inr (.inl j))) hE
  · exact hm (.inr (.inr (.inr (.inl ())))) (hf keepC)
  · exact hm (.inr (.inr (.inr (.inr (.inl j))))) (hf keepX)
  · change ‖(0 : ℂ)‖ ≤ ‖q‖
    rw [norm_zero]
    exact norm_nonneg q
  · change ‖(0 : ℂ)‖ ≤ ‖q‖
    rw [norm_zero]
    exact norm_nonneg q

/-- The monomials below the order of a step are output columns. -/
theorem card_low_le (A : HodgeData S H) (i : Fin R) :
    Fintype.card (Low A.outputVariables.α (i.val + 1)) ≤ Fintype.card S.output.α :=
  Fintype.card_le_of_injective
    (fun m => A.outputColumns.symm ⟨m.val, by have := m.prop; have := i.isLt; omega⟩)
    fun m m' hm => by
      have he := congrArg Subtype.val (A.outputColumns.symm.injective hm)
      exact Subtype.ext he

/-- The section at one active step, for a restriction other than the full one, from a right
inverse `G₀` on the range of the rescaled effect of the restriction, with bound `KG`, and a
left inverse `rb` of `includeJetL`, with bound `Kr`. Apart from `KG` and `Kr`, the constant
depends only on the number of outputs and on `R`. -/
theorem exists_step_section_of_inverses (A : HodgeData S H) (i : Fin R) (mode : Preliminary)
    (hmode : mode ≠ .full) (keepI keepC keepX keepN : Bool)
    (G₀ : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ))
    (hG₀ : ∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep mode keepI keepC keepX),
      weff₀ A i (keep mode keepI keepC keepX (G₀ y)) = y)
    {KG : ℝ} (hKG0 : 0 ≤ KG)
    (hKG : ∀ y, ‖G₀ y‖ ≤ KG * ‖jointCoeff A.jets.pointVariables.α i.val y‖)
    (rb : Ambient.Space ℂ A.outputVariables.α (i.val + 1) →ₗ[ℂ]
      Ambient.Joint A.jets.pointVariables.α i.val)
    (hrb : ∀ x, rb (A.includeJet i x) = x) {Kr : ℝ} (hKr0 : 0 ≤ Kr)
    (hKr : ∀ y, ‖jointCoeff A.jets.pointVariables.α i.val (rb y)‖ ≤
      Kr * ‖jetCoeff A.outputVariables.α (i.val + 1) y‖)
    {b : Location A false} (E : Extension b) {B : ℝ} (hconv : Conversion E B) :
    ∃ σ : (S.output.α → ℂ) →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ a, Param.output (σ a) = a) ∧
      (∀ a, Restricted mode keepI keepC keepX keepN (σ a)) ∧
      (∀ q, Restricted mode keepI keepC keepX keepN q → E.activeAt ((i : ℤ) + 1) q →
        E.activeAt ((i : ℤ) + 1) (σ (Param.output q))) ∧
      ∀ a, ‖σ a‖ ≤ (KG * Kr * ((Fintype.card S.output.α : ℝ) ^ 2 *
        ((Fintype.card S.output.α + 1) * 2) ^ (2 * R)) + 1) * max 1 B ^ (4 * R + 2) * ‖a‖ := by
  classical
  set n : ℝ := (Fintype.card S.output.α : ℝ)
  set L : ℝ := (Fintype.card (Low A.outputVariables.α (i.val + 1)) : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hLn : L ≤ n := Nat.cast_le.mpr (card_low_le A i)
  set C₀ : ℝ := KG * Kr * (n ^ 2 * ((n + 1) * 2) ^ (2 * R))
  have hB : 0 ≤ B := (norm_nonneg _).trans hconv.time.1
  have hM : 1 ≤ max 1 B := le_max_left _ _
  have hBM : B ≤ max 1 B := le_max_right _ _
  let T : (S.output.α → ℂ) →ₗ[ℂ] Ambient.Space ℂ A.outputVariables.α (i.val + 1) :=
    -(LinearMap.mulLeft ℂ (E.ramp i)⁻¹.val ∘ₗ (E.outputChange i).toLinearMap ∘ₗ
      (Ambient.taylor (i.val + 1) E.output).toLinearMap ∘ₗ outL A)
  have hTapply : ∀ a, T a = -((E.ramp i)⁻¹.val *
      E.outputChange i (Ambient.taylor (i.val + 1) E.output (Extension.out A a))) := fun _ => rfl
  let σin : (S.output.α → ℂ) →ₗ[ℂ] (Param S h d R → ℂ) :=
    keep mode keepI keepC keepX ∘ₗ inputScaleL (fun j => (inputWeight b j)⁻¹) ∘ₗ G₀ ∘ₗ
      timeScale b.theta ∘ₗ rb ∘ₗ T
  have hσin : ∀ a, σin a = keep mode keepI keepC keepX (inputScaleL (fun j => (inputWeight b j)⁻¹)
      (G₀ (timeScale b.theta (rb (T a))))) := fun _ => rfl
  let σ : (S.output.α → ℂ) →ₗ[ℂ] (Param S h d R → ℂ) := σin + Param.pure
  have hσa : ∀ a, σ a = σin a + Param.pure a := fun _ => rfl
  refine ⟨σ, fun a => ?_, fun a => ?_, fun q hq hact => ?_, fun a => ?_⟩
  · rw [hσa, Param.output_add, hσin, output_keep, zero_add]
    rfl
  · exact Restricted.add (restricted_keep _ keepN) (Restricted.pure _ _ _ _ _ a)
  · set a := Param.output q
    have hPq := restricted_P_single q hmode hq
    set y := weff b i (keep mode keepI keepC keepX q) with hy
    have heq : b.effectL i q = y := by
      rw [effect_eq_weff b i q hPq, hy, weff_keep q hmode hq]
    obtain ⟨h1, -⟩ := hact
    have hs := (h1 i rfl).2
    unfold Extension.scalar at hs
    have hT : A.includeJet i y = T a := by
      have h2 := congrArg ((E.ramp i)⁻¹.val * ·) hs
      simp only [mul_add, mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at h2
      rw [← heq, hTapply]
      change A.includeJet i (b.effect i (Param.P q) (Param.I q) (Param.c q) (Param.x q)
        (Param.n q)) = _
      linear_combination h2
    have hrbT : rb (T a) = y := by
      rw [← hT]
      exact hrb y
    have hran : timeScale b.theta y ∈
        LinearMap.range (weff₀ A i ∘ₗ keep mode keepI keepC keepX) := by
      refine ⟨inputScaleL (inputWeight b) q, ?_⟩
      change weff₀ A i (keep mode keepI keepC keepX (inputScaleL (inputWeight b) q)) = _
      rw [← timeScale_weff b i, keep_inputScaleL,
        inputScaleL_inputScaleL (fun j => inv_mul_cancel₀ (inputWeight_ne_zero b j))]
    have hG := hG₀ _ hran
    set g := G₀ (timeScale b.theta y)
    have hfix : weff b i (keep mode keepI keepC keepX
        (inputScaleL (fun j => (inputWeight b j)⁻¹) g)) = y := by
      apply timeScale_injective b.theta_ne
      rw [keep_inputScaleL, timeScale_weff]
      exact hG
    have hpure : ∀ o : S.output.α → ℂ, b.effectL i (Param.pure (h := h) (d := d) o) = 0 := by
      intro o
      change b.effectL i (Param.pure 0) = 0
      rw [map_zero, map_zero]
    have hσ : σ a = keep mode keepI keepC keepX
        (inputScaleL (fun j => (inputWeight b j)⁻¹) g) + Param.pure a := by
      rw [hσa, hσin, hrbT]
    rw [hσ]
    set v := keep mode keepI keepC keepX (inputScaleL (fun j => (inputWeight b j)⁻¹) g)
      with hv
    have heff : b.effectL i (v + Param.pure a) = b.effectL i q := by
      rw [map_add, hpure, add_zero, hv, effect_eq_weff b i _ (P_keep_single _), hfix, heq]
    have hout : Param.output (v + Param.pure a) = a := by
      rw [Param.output_add, hv, output_keep, zero_add, Param.output_pure]
    refine ⟨fun i' hi' => ?_, fun hr => absurd hr (by have := i.isLt; omega)⟩
    obtain rfl : i' = i := Fin.ext (by omega)
    refine ⟨?_, ?_⟩
    · rw [Param.P_add, Param.D_add, Param.P_pure, Param.D_pure, add_zero, add_zero, hv]
      exact matchesRows_keep _ E i'
    · unfold Extension.scalar
      change E.outputChange i' (Ambient.taylor (i'.val + 1) E.output
        (Extension.out A (Param.output (v + Param.pure a)))) +
          (E.ramp i').val * A.includeJet i' (b.effectL i' (v + Param.pure a)) = 0
      rw [hout, heff]
      exact hs
  · have hTa : ‖jetCoeff _ _ (T a)‖ ≤ n * (max 1 B * (max 1 B * (n *
        (((n + 1) * 2) ^ (2 * R) * max 1 B ^ (2 * R) * ‖a‖)))) := by
      rw [hTapply, map_neg, norm_neg]
      refine (norm_jetCoeff_mul_le _ _).trans ?_
      gcongr
      · exact norm_jetCoeff_le_of_jetBound hB (hconv.ramp i).2 |>.trans hBM
      · refine (norm_jetCoeff_map_le hB (E.outputChange i).toLinearMap
          (fun x hx => (hconv.change i x hx).1) _).trans ?_
        gcongr
        refine (norm_jetCoeff_taylor_out_le A (i.val + 1) E.output
          (β := 1 + B) (by linarith) (fun j => by linarith [hconv.output j]) a).trans ?_
        gcongr
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        have h2 : 1 + B ≤ 2 * max 1 B := by linarith
        calc (L + 1) * (1 + B) ≤ (n + 1) * (2 * max 1 B) :=
              mul_le_mul (by linarith) h2 (by linarith) (by linarith)
          _ = (n + 1) * 2 * max 1 B := by ring
    have hpa := Param.norm_pure_le (h := h) (d := d) (R := R) a
    have hMN : 1 ≤ max 1 B ^ (4 * R + 2) := one_le_pow₀ hM
    have hin : ‖σin a‖ ≤ C₀ * max 1 B ^ (4 * R + 2) * ‖a‖ := by
      rw [hσin]
      refine (norm_keep_le _).trans ?_
      refine (norm_inputScaleL_le (one_le_pow₀ hM) (norm_inv_inputWeight_le hconv) _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hKG _) (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (norm_jointCoeff_timeScale_le (N := R) i.isLt.le hM
          (hconv.time.1.trans hBM) _) hKG0) (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hKr _) (by positivity)) hKG0) (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hTa hKr0) (by positivity)) hKG0) (by positivity)).trans ?_
      apply le_of_eq
      simp only [C₀]
      ring
    calc ‖σ a‖ ≤ ‖σin a‖ + ‖Param.pure (h := h) (d := d) (R := R) a‖ := by
          rw [hσa]
          exact norm_add_le _ _
      _ ≤ C₀ * max 1 B ^ (4 * R + 2) * ‖a‖ + max 1 B ^ (4 * R + 2) * ‖a‖ :=
          add_le_add hin (hpa.trans (le_mul_of_one_le_left (norm_nonneg _) hMN))
      _ = (C₀ + 1) * max 1 B ^ (4 * R + 2) * ‖a‖ := by ring

/-- The section at one active step, for a restriction other than the full one. -/
theorem exists_step_section (A : HodgeData S H) (i : Fin R) (mode : Preliminary)
    (hmode : mode ≠ .full) (keepI keepC keepX keepN : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : Location A false} (E : Extension b) (B : ℝ), Conversion E B →
      (∀ j, ‖E.output j‖ ≤ B) →
      ∃ σ : (S.output.α → ℂ) →ₗ[ℂ] (Param S h d R → ℂ),
        (∀ a, Param.output (σ a) = a) ∧
        (∀ a, Restricted mode keepI keepC keepX keepN (σ a)) ∧
        (∀ q, Restricted mode keepI keepC keepX keepN q → E.activeAt ((i : ℤ) + 1) q →
          E.activeAt ((i : ℤ) + 1) (σ (Param.output q))) ∧
        ∀ a, ‖σ a‖ ≤ C * max 1 B ^ (4 * R + 2) * ‖a‖ := by
  obtain ⟨rb, hrb⟩ := LinearMap.exists_leftInverse_of_injective (A.includeJetL i)
    (LinearMap.ker_eq_bot.mpr (A.includeJetL_injective i))
  obtain ⟨G₀, hG₀⟩ := exists_rightInverse_on_range
    (weff₀ A i ∘ₗ keep (S := S) (h := h) (d := d) (R := R) mode keepI keepC keepX)
  obtain ⟨KG, hKG0, hKG⟩ := exists_bound_of_injective
    (jointCoeff A.jets.pointVariables.α i.val) jointCoeff_injective G₀
  obtain ⟨Kr, hKr0, hKr⟩ := exists_bound_of_injective
    (jetCoeff A.outputVariables.α (i.val + 1)) jetCoeff_injective
    (jointCoeff A.jets.pointVariables.α i.val ∘ₗ rb)
  exact ⟨_, by positivity, fun E B hconv _ => exists_step_section_of_inverses A i mode hmode
    keepI keepC keepX keepN G₀ hG₀ hKG0 hKG rb (LinearMap.congr_fun hrb) hKr0 hKr E hconv⟩

end Step

end Outputs


/-! ### Bounded sections of the output projection -/

section Main

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

theorem finite_preliminary : Finite Preliminary := by
  refine Finite.of_injective (β := Fin 4) (fun m => match m with
    | .full => 0 | .constant => 1 | .zero => 2 | .scalar => 3) ?_
  intro m m' hm
  cases m <;> cases m' <;> first | rfl | exact absurd hm (by decide)

/-- A bounded matrix from bounded sections of the output projection at the active steps. It
fixes the vectors with zero output and sends every vector of the step to one with zero output,
as `ρ q = q - σ (output q)`. Away from the steps `r = i + 1` the pure outputs are a section. -/
theorem Extension.exists_retraction_of_sections {A : HodgeData S H} {b : Location A false}
    (E : Extension b) (mode : Preliminary) (keepI keepC keepX keepN : Bool) (r : ℤ) {K : ℝ}
    (hK : 1 ≤ K)
    (hσ : ∀ i : Fin R, r = (i : ℤ) + 1 → ∃ σ : (S.output.α → ℂ) →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ a, Param.output (σ a) = a) ∧ (∀ a, Restricted mode keepI keepC keepX keepN (σ a)) ∧
      (∀ q, Restricted mode keepI keepC keepX keepN q → E.activeAt r q →
        E.activeAt r (σ (Param.output q))) ∧ ∀ a, ‖σ a‖ ≤ K * ‖a‖) :
    ∃ ρ : Matrix (Param S h d R) (Param S h d R) ℂ,
      (∀ q, Restricted mode keepI keepC keepX keepN q → Param.output q = 0 → ρ *ᵥ q = q) ∧
      (∀ q, Restricted mode keepI keepC keepX keepN q → E.activeAt r q →
        Restricted mode keepI keepC keepX keepN (ρ *ᵥ q) ∧ Param.output (ρ *ᵥ q) = 0 ∧
          E.activeAt r (ρ *ᵥ q)) ∧
      ∀ j k, ‖ρ j k‖ ≤ K + 1 := by
  classical
  obtain ⟨σ, hσo, hσr, hσa, hσb⟩ : ∃ σ : (S.output.α → ℂ) →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ a, Param.output (σ a) = a) ∧ (∀ a, Restricted mode keepI keepC keepX keepN (σ a)) ∧
      (∀ q, Restricted mode keepI keepC keepX keepN q → E.activeAt r q →
        E.activeAt r (σ (Param.output q))) ∧ ∀ a, ‖σ a‖ ≤ K * ‖a‖ := by
    by_cases hr : ∃ i : Fin R, r = (i : ℤ) + 1
    · obtain ⟨i, hi⟩ := hr
      exact hσ i hi
    · refine ⟨Param.pure, fun a => rfl, Restricted.pure _ _ _ _ _, fun q _ hact => ?_,
        fun a => (Param.norm_pure_le a).trans (le_mul_of_one_le_left (norm_nonneg _) hK)⟩
      obtain ⟨-, h2⟩ := hact
      refine ⟨fun i hi => absurd ⟨i, hi⟩ hr, fun hR => ?_⟩
      obtain ⟨-, -, -, -, -, -, h7⟩ := h2 hR
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h7⟩
  let f : (Param S h d R → ℂ) →ₗ[ℂ] (Param S h d R → ℂ) := LinearMap.id - σ ∘ₗ Param.outputL
  have hf : ∀ q, f q = q - σ (Param.output q) := fun _ => rfl
  refine ⟨LinearMap.toMatrix' f, fun q _ ho => ?_, fun q hq hact => ?_, fun j k => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec, hf, ho, map_zero, sub_zero]
  · rw [LinearMap.toMatrix'_mulVec, hf]
    exact ⟨hq.sub (hσr _), by rw [Param.output_sub, hσo, sub_self],
      E.activeAt_sub hact (hσa q hq hact)⟩
  · rw [LinearMap.toMatrix'_apply, hf, Pi.sub_apply]
    have he : ‖(Pi.single k 1 : Param S h d R → ℂ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j' => ?_
      by_cases hj : j' = k
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj]
    calc ‖(Pi.single k 1 : Param S h d R → ℂ) j - σ (Param.output (Pi.single k 1)) j‖
        ≤ ‖(Pi.single k 1 : Param S h d R → ℂ) j‖ +
            ‖σ (Param.output (Pi.single k 1)) j‖ := norm_sub_le _ _
      _ ≤ 1 + K * 1 := by
          refine add_le_add ((norm_le_pi_norm _ j).trans he) ?_
          refine (norm_le_pi_norm _ j).trans ((hσb _).trans ?_)
          gcongr
          exact (Param.norm_output_le _).trans he
      _ = K + 1 := by ring

/-- Lemma 17.1, the upper rows with zero output (trrank 200–207). On a preliminary
restriction other than the full one, a bounded matrix fixes the vectors with zero
output and sends every vector of an active step to a vector of the same step and
restriction with zero output. Equivalently `ρ q = q - σ (output q)` for a bounded
section `σ` of the output projection. The constants depend only on the Hodge data. -/
theorem Extension.outputSections (A : HodgeData S H) :
    ∃ (C : ℝ) (N : ℕ), ∀ {b : Location A false} (E : Extension b) (B : ℝ),
      Conversion E B → (∀ j, ‖E.output j‖ ≤ B) →
      ∀ (mode : Preliminary) (keepI keepC keepX keepN : Bool) (r : ℤ), mode ≠ .full →
      ∃ ρ : Matrix (Param S h d R) (Param S h d R) ℂ,
        (∀ q, Restricted mode keepI keepC keepX keepN q → Param.output q = 0 → ρ *ᵥ q = q) ∧
        (∀ q, Restricted mode keepI keepC keepX keepN q → E.activeAt r q →
          Restricted mode keepI keepC keepX keepN (ρ *ᵥ q) ∧ Param.output (ρ *ᵥ q) = 0 ∧
            E.activeAt r (ρ *ᵥ q)) ∧
        ∀ j k, ‖ρ j k‖ ≤ C * max 1 B ^ N := by
  classical
  have := finite_preliminary
  have hstep := fun x : Fin R × {m : Preliminary // m ≠ .full} × Bool × Bool × Bool × Bool =>
    Outputs.exists_step_section A x.1 x.2.1.val x.2.1.prop x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2
  choose Cs hCs0 hCs using hstep
  obtain ⟨C', hC'⟩ := Finite.exists_le Cs
  set C'' := max C' 0
  refine ⟨C'' + 1 + 1, 4 * R + 2,
    fun {b} E B hconv hcen mode keepI keepC keepX keepN r hmode => ?_⟩
  have hM : 1 ≤ max 1 B ^ (4 * R + 2) := one_le_pow₀ (le_max_left _ _)
  have hC0 : 0 ≤ C'' := le_max_right _ _
  obtain ⟨ρ, h1, h2, h3⟩ := E.exists_retraction_of_sections mode keepI keepC keepX keepN r
    (K := (C'' + 1) * max 1 B ^ (4 * R + 2)) (by nlinarith) fun i hi => by
      subst hi
      obtain ⟨σ, h1, h2, h3, h4⟩ :=
        hCs ⟨i, ⟨mode, hmode⟩, keepI, keepC, keepX, keepN⟩ E B hconv hcen
      refine ⟨σ, h1, h2, h3, fun a => (h4 a).trans ?_⟩
      have := hC' ⟨i, ⟨mode, hmode⟩, keepI, keepC, keepX, keepN⟩
      gcongr
      linarith [le_max_left C' 0]
  exact ⟨ρ, h1, h2, fun j k => (h3 j k).trans (by nlinarith)⟩

end Main

end
end SectionConjecture.LogBound.JointPlan.Centres
