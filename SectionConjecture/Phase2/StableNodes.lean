import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import SectionConjecture.Phase2.NodeParts

/-!
# The algebra of an inverse closed collar

Fix a finite extension `D` of `K₀`, a function `t` and integers `r, a, b`. The
rank-one points of the closed collar `a / r ≤ v(t) ≤ b / r` give a uniform norm,
rounded to a power of `p`, on the functions over the punctured line that are bounded
there. Its completion models the algebra of the inverse image of the collar in §4 of
*The p-adic section conjecture* (6 October 2026). The regular functions are dense
in it, every rank-one point of the collar evaluates continuously, and `p` has norm
less than one. Thus `HasNodeData` reduces to two statements: regular functions are
bounded on the collar, and `t` has annular factors in this completion.
-/

open UniformSpace (Completion)

namespace SectionConjecture.Phase2

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

section Collar

/-- The rank-one points of the closed collar `a / r ≤ v(t) ≤ b / r`: the rank-one
valuations agreeing with `W` on the constants, as in `HasNodeData`. -/
def collarPoints (p : ℕ) (W : ValuationSubring (Ω F)) (t : K₀) (r a b : ℕ) :
    Set (ValuationSubring (Ω F)) :=
  {V | IsCoatom V ∧ (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) ∧
    V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) ^ r ∧
      V.valuation (t : Ω F) ^ r ≤ V.valuation (p : Ω F) ^ a}

/-- The exponents `n` with `|x| ≤ |p| ^ n` at every rank-one point of the closed collar. -/
def collarExponents (p : ℕ) (W : ValuationSubring (Ω F)) (t : K₀) (r a b : ℕ) (x : Ω F) :
    Set ℤ :=
  {n | ∀ V ∈ collarPoints p W t r a b, V.valuation x ≤ V.valuation (p : Ω F) ^ n}

/-- The uniform norm on the closed collar, rounded to a power of `p`. -/
noncomputable def collarNorm (p : ℕ) (W : ValuationSubring (Ω F)) (t : K₀) (r a b : ℕ)
    (x : Ω F) : ℝ :=
  sInf ((fun n : ℤ ↦ ((p : ℝ) ^ n)⁻¹) '' collarExponents p W t r a b x)

variable {p : ℕ} {W : ValuationSubring (Ω F)} {r a b : ℕ}

theorem collarNorm_nonneg {t : K₀} (x : Ω F) : 0 ≤ collarNorm p W t r a b x :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ inv_nonneg.mpr (zpow_nonneg (Nat.cast_nonneg p) _)

theorem collarNorm_le {t : K₀} {x : Ω F} {n : ℤ} (hn : n ∈ collarExponents p W t r a b x) :
    collarNorm p W t r a b x ≤ ((p : ℝ) ^ n)⁻¹ :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ inv_nonneg.mpr (zpow_nonneg (Nat.cast_nonneg p) _)⟩
    ⟨n, hn, rfl⟩

end Collar

section Bounded

private theorem valuation_natCast_le_one (p : ℕ) (V : ValuationSubring (Ω F)) :
    V.valuation (p : Ω F) ≤ 1 :=
  (V.valuation_le_one_iff _).mpr (natCast_mem V p)

private theorem zpow_le_zpow_of_le_one {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {x : Γ₀} (h0 : x ≠ 0) (h1 : x ≤ 1) {m n : ℤ} (h : m ≤ n) : x ^ n ≤ x ^ m := by
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
  rw [show n = m + j by omega, zpow_add₀ h0, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' h1 j)

variable (p : ℕ) [Fact p.Prime] [CharZero k]

include k in
private theorem valuation_natCast_ne_zero (V : ValuationSubring (Ω F)) :
    V.valuation (p : Ω F) ≠ 0 := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  exact (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

variable {p} {W : ValuationSubring (Ω F)} {r a b : ℕ}

theorem mem_collarExponents_of_le {t : K₀} {x : Ω F} {m n : ℤ}
    (hn : n ∈ collarExponents p W t r a b x) (h : m ≤ n) :
    m ∈ collarExponents p W t r a b x := fun V hV ↦
  (hn V hV).trans (zpow_le_zpow_of_le_one (valuation_natCast_ne_zero (k := k) p V)
    (valuation_natCast_le_one p V) h)

theorem add_mem_collarExponents {t : K₀} {x y : Ω F} {m n : ℤ}
    (hm : m ∈ collarExponents p W t r a b x) (hn : n ∈ collarExponents p W t r a b y) :
    min m n ∈ collarExponents p W t r a b (x + y) := fun V hV ↦
  (V.valuation.map_add x y).trans (max_le
    (mem_collarExponents_of_le hm (min_le_left m n) V hV)
    (mem_collarExponents_of_le hn (min_le_right m n) V hV))

theorem mul_mem_collarExponents {t : K₀} {x y : Ω F} {m n : ℤ}
    (hm : m ∈ collarExponents p W t r a b x) (hn : n ∈ collarExponents p W t r a b y) :
    m + n ∈ collarExponents p W t r a b (x * y) := fun V hV ↦ by
  rw [map_mul, zpow_add₀ (valuation_natCast_ne_zero (k := k) p V)]
  exact mul_le_mul' (hm V hV) (hn V hV)

omit [Fact p.Prime] [CharZero k] in
theorem neg_mem_collarExponents {t : K₀} {x : Ω F} {n : ℤ}
    (hn : n ∈ collarExponents p W t r a b x) :
    n ∈ collarExponents p W t r a b (-x) := fun V hV ↦ by
  rw [Valuation.map_neg]
  exact hn V hV

variable (p W)

/-- The functions regular over the punctured line that are bounded on the closed
collar `a / r ≤ v(t) ≤ b / r`. -/
def collarBounded (D : IntermediateField K₀ (Ω F)) (t : K₀) (r a b : ℕ) :
    Subring (Ω F) where
  carrier := {x | x ∈ collarRing D t ∧ (collarExponents p W t r a b x).Nonempty}
  zero_mem' := ⟨(collarRing D t).zero_mem, 0, fun V _ ↦ by simp⟩
  one_mem' := ⟨(collarRing D t).one_mem, 0, fun V _ ↦ by simp⟩
  add_mem' := fun ⟨hx, m, hm⟩ ⟨hy, n, hn⟩ ↦
    ⟨(collarRing D t).add_mem hx hy, _, add_mem_collarExponents hm hn⟩
  neg_mem' := fun ⟨hx, n, hn⟩ ↦
    ⟨(collarRing D t).neg_mem hx, n, neg_mem_collarExponents hn⟩
  mul_mem' := fun ⟨hx, m, hm⟩ ⟨hy, n, hn⟩ ↦
    ⟨(collarRing D t).mul_mem hx hy, _, mul_mem_collarExponents hm hn⟩

variable {p W}

omit [CharZero k] in
private theorem collarNorm_zero {t : K₀} : collarNorm p W t r a b 0 = 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (collarNorm_nonneg 0)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  calc collarNorm p W t r a b 0 ≤ ((p : ℝ) ^ (n : ℤ))⁻¹ :=
        collarNorm_le fun V _ ↦ by simp
    _ = (p : ℝ)⁻¹ ^ n := by rw [zpow_natCast, inv_pow]
    _ < 0 + ε := by rwa [zero_add]

private theorem collarNorm_add_le {t : K₀} {x y : Ω F}
    (hx : (collarExponents p W t r a b x).Nonempty)
    (hy : (collarExponents p W t r a b y).Nonempty) :
    collarNorm p W t r a b (x + y) ≤ collarNorm p W t r a b x + collarNorm p W t r a b y := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : ∀ m ∈ collarExponents p W t r a b x, ∀ n ∈ collarExponents p W t r a b y,
      collarNorm p W t r a b (x + y) ≤ ((p : ℝ) ^ m)⁻¹ + ((p : ℝ) ^ n)⁻¹ := by
    intro m hm n hn
    refine (collarNorm_le (add_mem_collarExponents hm hn)).trans ?_
    have h1 : 0 ≤ ((p : ℝ) ^ m)⁻¹ := inv_nonneg.mpr (zpow_pos hp0 m).le
    have h2 : 0 ≤ ((p : ℝ) ^ n)⁻¹ := inv_nonneg.mpr (zpow_pos hp0 n).le
    rcases min_choice m n with h | h <;> rw [h] <;> linarith
  have h1 : ∀ n ∈ collarExponents p W t r a b y,
      collarNorm p W t r a b (x + y) - ((p : ℝ) ^ n)⁻¹ ≤ collarNorm p W t r a b x :=
    fun n hn ↦ le_csInf (hx.image _) fun _ ⟨m, hm, h⟩ ↦ by
      rw [← h]
      linarith [key m hm n hn]
  have h2 : collarNorm p W t r a b (x + y) - collarNorm p W t r a b x ≤
      collarNorm p W t r a b y :=
    le_csInf (hy.image _) fun _ ⟨n, hn, h⟩ ↦ by
      rw [← h]
      linarith [h1 n hn]
  linarith

private theorem collarNorm_mul_le {t : K₀} {x y : Ω F}
    (hx : (collarExponents p W t r a b x).Nonempty)
    (hy : (collarExponents p W t r a b y).Nonempty) :
    collarNorm p W t r a b (x * y) ≤ collarNorm p W t r a b x * collarNorm p W t r a b y := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ∀ n ∈ collarExponents p W t r a b y,
      collarNorm p W t r a b (x * y) ≤ collarNorm p W t r a b x * ((p : ℝ) ^ n)⁻¹ := by
    intro n hn
    have hpos : 0 < ((p : ℝ) ^ n)⁻¹ := inv_pos.mpr (zpow_pos hp0 n)
    rw [← div_le_iff₀ hpos]
    refine le_csInf (hx.image _) fun _ ⟨m, hm, h⟩ ↦ ?_
    rw [← h, div_le_iff₀ hpos, ← mul_inv, ← zpow_add₀ hp0.ne']
    exact collarNorm_le (mul_mem_collarExponents hm hn)
  rcases (collarNorm_nonneg (p := p) (W := W) (t := t) (r := r) (a := a) (b := b)
    x).eq_or_lt with h0 | hpos
  · obtain ⟨n, hn⟩ := hy
    have := h1 n hn
    rwa [← h0, zero_mul] at this ⊢
  · rw [mul_comm (collarNorm p W t r a b x), ← div_le_iff₀ hpos]
    refine le_csInf (hy.image _) fun _ ⟨n, hn, h⟩ ↦ ?_
    rw [← h, div_le_iff₀ hpos]
    show _ ≤ ((p : ℝ) ^ n)⁻¹ * collarNorm p W t r a b x
    rw [mul_comm ((p : ℝ) ^ n)⁻¹]
    exact h1 n hn

omit [Fact p.Prime] [CharZero k] in
private theorem collarNorm_neg {t : K₀} (x : Ω F) :
    collarNorm p W t r a b (-x) = collarNorm p W t r a b x := by
  have : collarExponents p W t r a b (-x) = collarExponents p W t r a b x := by
    ext n
    exact ⟨fun h ↦ by simpa using neg_mem_collarExponents h, neg_mem_collarExponents⟩
  rw [collarNorm, this, collarNorm]

variable (p W)

/-- The rounded uniform norm on the closed collar, as a ring seminorm. -/
noncomputable def collarSeminorm (D : IntermediateField K₀ (Ω F)) (t : K₀) (r a b : ℕ) :
    RingSeminorm (collarBounded p W D t r a b) where
  toFun x := collarNorm p W t r a b x
  map_zero' := collarNorm_zero
  add_le' x y := collarNorm_add_le x.2.2 y.2.2
  neg' x := collarNorm_neg (x : Ω F)
  mul_le' x y := collarNorm_mul_le x.2.2 y.2.2

noncomputable instance (D : IntermediateField K₀ (Ω F)) (t : K₀) (r a b : ℕ) :
    SeminormedCommRing (collarBounded p W D t r a b) where
  __ := (collarSeminorm p W D t r a b).toSeminormedRing
  mul_comm := mul_comm

variable {p W}

theorem norm_collarBounded {D : IntermediateField K₀ (Ω F)} {t : K₀}
    (x : collarBounded p W D t r a b) : ‖x‖ = collarNorm p W t r a b x :=
  rfl

/-- Elements of norm less than one are integral at every rank-one point of the collar. -/
theorem mem_of_collarNorm_lt_one {t : K₀} {x : Ω F}
    (hx : (collarExponents p W t r a b x).Nonempty)
    (h : collarNorm p W t r a b x < 1) {V : ValuationSubring (Ω F)}
    (hV : V ∈ collarPoints p W t r a b) : x ∈ V := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  obtain ⟨_, ⟨n, hn, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hx.image _) h
  have h0 : 0 ≤ n := by
    by_contra! hneg
    have : (p : ℝ) ^ n ≤ 1 := zpow_le_one_of_nonpos₀ hp1 hneg.le
    have hpos : 0 < (p : ℝ) ^ n := zpow_pos (by linarith) n
    exact absurd hlt (not_lt.mpr ((one_le_inv₀ hpos).mpr this))
  exact (V.valuation_le_one_iff x).mp ((mem_collarExponents_of_le hn h0 V hV).trans
    (by rw [zpow_zero]))

end Bounded

section DenseBaseChange

/-- The Laurent polynomials in `t` are regular over the punctured line. -/
theorem laurent_mem_collarRing (D : IntermediateField K₀ (Ω F)) {t : K₀} (ht : t ≠ 0)
    {x : Ω F} (hx : x ∈ Algebra.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹}) :
    x ∈ collarRing D t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact (collarUnit D t ht : collarRing D t).2
    · exact ((collarUnit D t ht)⁻¹ : (collarRing D t)ˣ).val.2
  | algebraMap c =>
    exact ⟨D.algebraMap_mem ⟨c, IntermediateField.subset_adjoin F _ c.2⟩,
      fun _ V hV _ ↦ coe_mem_of_liesOver hV c⟩
  | add x y _ _ hx hy => exact (collarRing D t).add_mem hx hy
  | mul x y _ _ hx hy => exact (collarRing D t).mul_mem hx hy

/-- Density of the regular functions gives the base change data of `IsDenseBaseChange`,
with `B` the closure of the Laurent polynomials. When the target is the algebra of the
inverse annulus, this closure is the image of the completed annulus algebra. -/
theorem IsDenseBaseChange.of_denseRange {D : IntermediateField K₀ (Ω F)} {t : K₀}
    (ht : t ≠ 0) {A : Type} [NormedCommRing A] {f : collarRing D t →+* A}
    (hf : DenseRange f) : IsDenseBaseChange D t f := by
  unfold IsDenseBaseChange
  intro S
  let φ : S →+* collarRing D t :=
    { toFun := fun s ↦ ⟨s, laurent_mem_collarRing D ht s.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let ψ : S →+* A := f.comp φ
  let B : Subring A := ψ.range.topologicalClosure
  let ι : S →+* B :=
    { toFun := fun s ↦ ⟨ψ s, ψ.range.le_topologicalClosure (ψ.mem_range_self s)⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ψ _ _)
      map_zero' := Subtype.ext (map_zero ψ)
      map_add' := fun _ _ ↦ Subtype.ext (map_add ψ _ _) }
  let : Algebra S (collarRing D t) := φ.toAlgebra
  let : Algebra S A := ψ.toAlgebra
  let : Algebra S B := ι.toAlgebra
  let : Algebra B A := B.subtype.toAlgebra
  have : IsScalarTower S B A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g : collarRing D t →ₐ[S] A := { f with commutes' := fun _ ↦ rfl }
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, g, fun _ ↦ rfl, rfl, ?_, continuous_subtype_val, ?_⟩
  · refine Subtype.dense_iff.mpr fun y hy ↦ closure_mono ?_ hy
    rintro _ ⟨s, rfl⟩
    exact ⟨ι s, ⟨s, rfl⟩, rfl⟩
  · refine hf.mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ x, by simp [g]⟩

end DenseBaseChange

section NodeData

variable [CharZero k] {p : ℕ} [Fact p.Prime] {ℓ : ℕ} {W : ValuationSubring (Ω F)}
  {r a b : ℕ}

/-- Annular factors of `t` in the completion of the bounded regular functions give
the data of `HasNodeData`, once every regular function is bounded on the collar. -/
theorem HasNodeData.of_hasAnnularFactors {D : IntermediateField K₀ (Ω F)} {t : K₀}
    (ht : t ≠ 0)
    (hbdd : ∀ x ∈ collarRing D t, (collarExponents p W t r a b x).Nonempty)
    {s : collarBounded p W D t r a b} (hs : (s : Ω F) = t)
    (hfac : HasAnnularFactors ℓ (s : Completion (collarBounded p W D t r a b))) :
    HasNodeData p ℓ W D t r a b := by
  let ι : collarRing D t →+* collarBounded p W D t r a b :=
    { toFun := fun x ↦ ⟨x, x.2, hbdd x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hι : Function.Surjective ι := fun y ↦ ⟨⟨y, y.2.1⟩, rfl⟩
  let f := (UniformSpace.Completion.coeRingHom (α := collarBounded p W D t r a b)).comp ι
  have hf : DenseRange f :=
    UniformSpace.Completion.denseRange_coe.comp hι.denseRange
      (UniformSpace.Completion.continuous_coe _)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨ht, Completion (collarBounded p W D t r a b), inferInstance, f,
    IsDenseBaseChange.of_denseRange ht hf, ?_, ?_, ?_⟩
  · rw [← map_natCast UniformSpace.Completion.coeRingHom, UniformSpace.Completion.coeRingHom,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, UniformSpace.Completion.norm_coe,
      norm_collarBounded]
    refine (collarNorm_le (n := 1) fun V _ ↦ ?_).trans_lt ?_
    · simp
    · rw [zpow_one]
      exact inv_lt_one_of_one_lt₀ hp1
  · have h1 : f (collarUnit D t ht : collarRing D t) =
        ((s : collarBounded p W D t r a b) : Completion (collarBounded p W D t r a b)) := by
      show ((ι (collarUnit D t ht : collarRing D t) : collarBounded p W D t r a b) :
        Completion (collarBounded p W D t r a b)) = _
      rw [show ι (collarUnit D t ht : collarRing D t) = s from Subtype.ext hs.symm]
    rw [h1]
    exact hfac
  · intro V hV hcV hb ht'
    refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    have hx' : collarNorm p W t r a b x < 1 := by
      rwa [show f x = ((ι x : collarBounded p W D t r a b) : Completion _) from rfl,
        UniformSpace.Completion.norm_coe, norm_collarBounded] at hx
    exact mem_of_collarNorm_lt_one (hbdd x x.2) hx' ⟨hV, hcV, hb, ht'⟩

end NodeData

end SectionConjecture.Phase2

namespace SectionConjecture.Phase2

open UniformSpace (Completion)

section Goals

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- **Regular functions are bounded on a closed collar.** A function on a finite
cover that is regular over the punctured line `t ≠ 0, ∞` is integral over the Laurent
polynomials `k̄[t, t⁻¹]`: the ring of such functions is the integral closure of the
Laurent polynomials, finite over them, as in the approximation step of
`blueprint/Phase2.md` (*Étale collar roots*). On the closed collar
`a / r ≤ v(t) ≤ b / r` the coefficients of an integral equation are bounded, since
`|t|` is bounded above and below there and the constants have fixed absolute values.
The ultrametric inequality then bounds every root of the equation. -/
theorem collarExponents_nonempty (hF : IsCurveFunctionField k F)
    (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (D : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ D]
    (t : K₀) {r : ℕ} (hr : 0 < r) (a b : ℕ) {x : Ω F} (hx : x ∈ collarRing D t) :
    (collarExponents p W t r a b x).Nonempty := by
  sorry

/-- **Annular factors on stable node collars**, *The p-adic section conjecture*
(6 October 2026), §4, `lem:etale-collars`, `lem:stable-edge-root` and
`lem:annular-unit`. Near each zero of `t`, use its order and the valuation of the
leading unit to translate a common deep interval to the local parameter. Choose node
annuli by blowups and apply model domination. The part outside the source node annuli
over a closed interval is compact. Its levels are rational, by the vertex and smooth
tube cases of `lem:etale-collars`; they form `S`.

Over a closed collar avoiding these levels, its inverse image lies in the source node
annuli. A common étale cover extracts `ℓ`-th roots of their stable edge coordinates.
By `lem:annular-unit`, on each annulus above the collar `t` is a constant times a
power of the edge coordinate times a principal unit. The completion of the bounded
regular functions for the uniform norm on the collar is the algebra of the inverse
image, the product of these closed annuli: the regular functions are finite over the
Laurent polynomials in `t`, which are dense in the annulus algebra. This needs further
decomposition. -/
theorem exists_stable_annular_factors [CharZero k]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F) (N : ℕ) :
    ∃ (u v : ℝ) (S : Set ℝ), (N : ℝ) ≤ u ∧ u < v ∧
      IsCompact S ∧ (∀ x ∈ S, ∃ q : ℚ, (q : ℝ) = x) ∧
      ∀ r a b : ℕ, 0 < r → a < b →
        Set.Icc ((a : ℝ) / r) ((b : ℝ) / r) ⊆ Set.Ioo u v \ S →
          ∃ Y : IntermediateField K₀ (Ω F), FiniteDimensional K₀ Y ∧
            (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
              ∀ x ∈ Y, ∃ a : K₀, V.valuation x = V.valuation (a : Ω F)) ∧
            ∃ s : collarBounded p W Y t r a b, (s : Ω F) = t ∧
              HasAnnularFactors ℓ (s : Completion (collarBounded p W Y t r a b)) := by
  sorry

end Goals

end SectionConjecture.Phase2
