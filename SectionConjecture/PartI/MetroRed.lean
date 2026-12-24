import SectionConjecture.PartI.SplitNorm
import SectionConjecture.AbelianVarieties.GoodReductionGalois
import SectionConjecture.AbelianVarieties.PointTrace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The draft's `W` and Proposition 3.1 (#716)

Draft §3 (`metrodisks.tex`, Proposition 3.1 `prop:metrored`) and §4 (`splitlocal.tex` l.35–50),
where `W ⊆ L/pL` is defined: it is the annihilator of the rows whose Kummer class mod `p` has
zero special class. Under the Weil pairing that is `W = L^⊥ mod p`, and `L^⊥` is the Tate
module of the multiplicative part of `𝒜[p^∞]`, on which inertia acts through the cyclotomic
character. This file defines `W` through that last description, which does not need the
pairing:

* `inertiaSet k V`: the automorphisms of `Ω/k` that preserve `V` and act trivially on its
  residue field (the hypotheses of `GoodModel.tateReduction_map_of_inertia`), and
  `geomInertia k V`, the normal subgroup of `Aut(Ω/k)` that they generate. For `k` a `p`-adic
  field and `Ω = ℂ_p`, its action on `T` is that of the inertia group of `k̄/k`: torsion points
  are defined over `k̄`, and every automorphism of `k̄/k` preserves the valuation, so conjugation
  keeps the restriction to `k̄` in the inertia group;
* `cycloChar k Ω p : Aut(Ω/k) → ℤ_p^×`, Mathlib's `cyclotomicCharacter`;
* `multTate 𝒥 V p = T_mult`: the `t ∈ T` with `τ t = χ(τ) t` for all `τ ∈ geomInertia k V`;
* `wSub 𝒢 hV p = T_mult + pL`: the draft's `W`, in the convention `pL ⊆ W ⊆ L` of
  `SplitLocal.wImage`.

Proved here:
* `smul_connected_le_wSub`: `pL ⊆ W`;
* `galoisTate_mem_multTate`: `T_mult` is stable under all of `Aut(Ω/k)`, and
  `galoisTate_mem_wSub`: so is `W` when `L` is;
* `multTate_le_connected`, so `wSub_le_connected`: `W ⊆ L` once the cyclotomic character is
  nontrivial on inertia. Inertia acts trivially on `U = T/L`
  (`GoodModel.tateReduction_map_of_inertia`) and `U` is torsion free;
* `orthogonal_le_multTate`: for a Galois-equivariant nondegenerate pairing `T × T → ℤ_p(1)`
  (written with values in `ℤ_p` and the twist by `χ`), `L^⊥ ⊆ T_mult`.

For `k/ℚ_p` finite and `Ω = ℂ_p`:
* `exists_decomposition_eq` (goal): every `σ ∈ Aut(ℂ_p/k)` acts on `T` as an automorphism that
  preserves `O_{ℂ_p}`. So `L` and `W` are stable under `Aut(ℂ_p/k)`
  (`galoisTate_mem_connected_padic`, `galoisTate_mem_wSub_padic`);
* `exists_inertia_cycloChar_ne_one` (standard result): `χ` is nontrivial on inertia;
* `finrank_multTate` (standard result): `rank T_mult = f`, Tate's theorem;
* `orthogonal_eq_multTate` (goal): `L^⊥ = T_mult` for a pairing as above, so that `W` is the
  draft's `L^⊥ mod p`. This is the bridge that the proof of Lemma 4.1 uses;
* `card_wSub` (goal): `|W/pL| = p^f`;
* `wSub_spec`: the three properties of `W` asserted in `splitnorm` and `splitgood`;
* `metrored` (goal): **Proposition 3.1** for `M = 1`.

## Proposition 3.1 for `M = 1`

For `Z = C_n` (`ZQuotient` at `b = n`) the deck group is `T_n = T/p^nT` and
`wImage n n W = p^{n-1} W mod p^n`. The projector `E = 1 − |W|^{-1} Σ_{x ∈ wImage} [x]` cuts out
the characters of `T_n` that are nontrivial on `p^{n-1} W`. A row `λ` gives such a character
exactly when `λ mod p` is nonzero on `W/pL`, and those are the draft's rows `𝒰` (metrodisks.tex
l.28–37): rows whose Kummer class mod `p` has nonzero special class. So
`imageAV qZ 𝒥Z (wSub …)` at `b = n` is the factor of Proposition 3.1.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Pointwise

namespace SectionConjecture

/-! ### Tate modules are torsion free -/

namespace TateModuleTorsionFree

variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]

/-- `p u = 0` implies `u = 0` in a Tate module. -/
theorem eq_zero_of_p_smul_eq_zero {u : TauCeti.TateModule p A}
    (h : (p : ℤ_[p]) • u = 0) : u = 0 := by
  have h' : p • u = 0 := by rwa [← Nat.cast_smul_eq_nsmul ℤ_[p]]
  refine TauCeti.TateModule.ext fun n ↦ Subtype.ext ?_
  rw [← TauCeti.TateModule.proj_succ, TauCeti.tateModuleTransition_apply,
    ← AddSubgroup.coe_nsmul, ← map_nsmul, h', map_zero, map_zero]
  rfl

/-- A Tate module is torsion free over `ℤ_p`. -/
theorem eq_zero_of_smul_eq_zero {a : ℤ_[p]} (ha : a ≠ 0) {u : TauCeti.TateModule p A}
    (h : a • u = 0) : u = 0 := by
  rw [PadicInt.unitCoeff_spec ha, mul_comm, mul_smul] at h
  have key : ∀ m : ℕ, ∀ v : TauCeti.TateModule p A, (p : ℤ_[p]) ^ m • v = 0 → v = 0 := by
    intro m
    induction m with
    | zero => intro v hv; rwa [pow_zero, one_smul] at hv
    | succ m ih =>
      intro v hv
      rw [pow_succ, mul_smul] at hv
      exact eq_zero_of_p_smul_eq_zero (ih _ hv)
  have hu := key _ _ h
  rw [← Units.smul_def] at hu
  simpa using congrArg ((PadicInt.unitCoeff ha)⁻¹ • ·) hu

end TateModuleTorsionFree

namespace SplitLocal

open LocalCover

/-! ### Inertia and the cyclotomic character -/

section Inertia

variable (k : Type) [Field k] {Ω : Type} [Field Ω] [Algebra k Ω]

/-- **The inertia elements of `V`**: the automorphisms of `Ω/k` that preserve `V` and act
trivially on its residue field, in the form of `GoodModel.tateReduction_map_of_inertia`. -/
def inertiaSet (V : ValuationSubring Ω) : Set (Ω ≃ₐ[k] Ω) :=
  {τ | (∀ x, τ x ∈ V ↔ x ∈ V) ∧ ∀ x ∈ V, V.valuation (τ x - x) < 1}

/-- The normal subgroup of `Aut(Ω/k)` generated by the inertia elements of `V`. For `k` a
`p`-adic field and `Ω = ℂ_p`, it acts on torsion points through the inertia group of `k̄/k`:
every automorphism of `k̄/k` preserves the valuation of `k̄`, which is unique since `k` is
henselian, so conjugates of inertia elements restrict to inertia elements of `k̄/k`. -/
def geomInertia (V : ValuationSubring Ω) : Subgroup (Ω ≃ₐ[k] Ω) :=
  Subgroup.normalClosure (inertiaSet k V)

variable (Ω) in
/-- **The cyclotomic character** `χ : Aut(Ω/k) → ℤ_p^×`: `σ ζ = ζ^{χ(σ)}` for `p`-power roots of
unity `ζ` (Mathlib's `cyclotomicCharacter`; it is trivial if `Ω` lacks them). -/
def cycloChar (p : ℕ) [Fact p.Prime] : (Ω ≃ₐ[k] Ω) →* ℤ_[p]ˣ :=
  (cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut (Ω ≃ₐ[k] Ω) Ω)

theorem cycloChar_conj (p : ℕ) [Fact p.Prime] (σ τ : Ω ≃ₐ[k] Ω) :
    cycloChar k Ω p (σ⁻¹ * τ * σ) = cycloChar k Ω p τ := by
  rw [map_mul, map_mul, map_inv, mul_comm (cycloChar k Ω p σ)⁻¹, inv_mul_cancel_right]

end Inertia

/-! ### The Galois action on `T` -/

section Galois

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem}
  {Ω : Type} [Field Ω] [Algebra k Ω] {p : ℕ} [Fact p.Prime]

theorem galoisTate_mul (σ τ : Ω ≃ₐ[k] Ω) (t : tate 𝒥 Ω p) :
    galoisTate 𝒥 p (σ * τ) t = galoisTate 𝒥 p σ (galoisTate 𝒥 p τ t) := by
  have h : (ofTC 𝒥.J).map ((σ * τ : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω) =
      ((ofTC 𝒥.J).map (σ : Ω →ₐ[k] Ω)).comp ((ofTC 𝒥.J).map (τ : Ω →ₐ[k] Ω)) :=
    AddMonoidHom.ext fun P ↦ (ofTC 𝒥.J).map_comp (σ : Ω →ₐ[k] Ω) (τ : Ω →ₐ[k] Ω) P
  simp only [galoisTate, TauCeti.TateModule.mapLinearMap_apply, h,
    TauCeti.TateModule.map_comp, AddMonoidHom.comp_apply]

theorem galoisTate_one (t : tate 𝒥 Ω p) : galoisTate 𝒥 p (1 : Ω ≃ₐ[k] Ω) t = t := by
  have h : (ofTC 𝒥.J).map ((1 : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω) = AddMonoidHom.id _ :=
    AddMonoidHom.ext fun P ↦ (ofTC 𝒥.J).map_id P
  simp only [galoisTate, TauCeti.TateModule.mapLinearMap_apply, h, TauCeti.TateModule.map_id,
    AddMonoidHom.id_apply]

theorem galoisTate_inv_apply (σ : Ω ≃ₐ[k] Ω) (t : tate 𝒥 Ω p) :
    galoisTate 𝒥 p σ (galoisTate 𝒥 p σ⁻¹ t) = t := by
  rw [← galoisTate_mul, mul_inv_cancel, galoisTate_one]

end Galois

/-! ### `T_mult` and `W` -/

section W

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O}
  {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {p : ℕ} [Fact p.Prime]

variable (𝒥 V p) in
/-- **`T_mult ⊆ T`**: the `t` with `τ t = χ(τ) t` for every `τ` in the normal subgroup generated
by the inertia group of `V`. For `k` a `p`-adic field and `Ω = ℂ_p` it is the Tate module of the
multiplicative part of `𝒜[p^∞]`, and `L^⊥` for the Weil pairing (`orthogonal_eq_multTate`). -/
def multTate : Submodule ℤ_[p] (tate 𝒥 Ω p) where
  carrier := {t | ∀ τ ∈ geomInertia k V, galoisTate 𝒥 p τ t = (cycloChar k Ω p τ : ℤ_[p]) • t}
  add_mem' {a b} ha hb τ hτ := by rw [map_add, ha τ hτ, hb τ hτ, smul_add]
  zero_mem' τ _ := by rw [map_zero, smul_zero]
  smul_mem' c t ht τ hτ := by rw [map_smul, ht τ hτ, smul_comm]

theorem mem_multTate {t : tate 𝒥 Ω p} :
    t ∈ multTate 𝒥 V p ↔
      ∀ τ ∈ geomInertia k V, galoisTate 𝒥 p τ t = (cycloChar k Ω p τ : ℤ_[p]) • t :=
  Iff.rfl

variable (𝒢 hV p) in
/-- **The draft's `W`** (splitlocal.tex l.37–50), as `pL ⊆ W ⊆ L`: `W = T_mult + pL`. The draft's
`W ⊆ L/pL` is `W/pL`, the image of `L^⊥` (`orthogonal_eq_multTate`). -/
def wSub : Submodule ℤ_[p] (tate 𝒥 Ω p) :=
  multTate 𝒥 V p ⊔ (p : ℤ_[p]) • connected 𝒥 z 𝒢 hV p

/-- `pL ⊆ W`. -/
theorem smul_connected_le_wSub :
    (p : ℤ_[p]) • connected 𝒥 z 𝒢 hV p ≤ wSub 𝒢 hV p :=
  le_sup_right

/-- **`T_mult` is Galois stable**: `geomInertia` is normal and `χ` takes values in a commutative
group. -/
theorem galoisTate_mem_multTate (σ : Ω ≃ₐ[k] Ω) {t : tate 𝒥 Ω p} (ht : t ∈ multTate 𝒥 V p) :
    galoisTate 𝒥 p σ t ∈ multTate 𝒥 V p := by
  rw [mem_multTate] at ht ⊢
  intro τ hτ
  have hτ' : σ⁻¹ * τ * σ ∈ geomInertia k V := by
    have h := (Subgroup.normalClosure_normal (s := inertiaSet k V)).conj_mem τ hτ σ⁻¹
    rwa [inv_inv] at h
  rw [← galoisTate_mul, show τ * σ = σ * (σ⁻¹ * τ * σ) by group, galoisTate_mul, ht _ hτ',
    map_smul, cycloChar_conj]

/-- **`W` is Galois stable** under every automorphism that preserves `L`. -/
theorem galoisTate_mem_wSub (σ : Ω ≃ₐ[k] Ω)
    (hσ : ∀ l ∈ connected 𝒥 z 𝒢 hV p, galoisTate 𝒥 p σ l ∈ connected 𝒥 z 𝒢 hV p)
    {w : tate 𝒥 Ω p} (hw : w ∈ wSub 𝒢 hV p) : galoisTate 𝒥 p σ w ∈ wSub 𝒢 hV p := by
  obtain ⟨y, hy, x, hx, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [map_add, map_smul]
  exact Submodule.add_mem_sup (galoisTate_mem_multTate σ hy)
    (Submodule.smul_mem_pointwise_smul _ _ _ (hσ l hl))

omit [Fact p.Prime] in
theorem mem_inertiaSet_iff {τ : Ω ≃ₐ[k] Ω} :
    τ ∈ inertiaSet k V ↔ (∀ x, τ x ∈ V ↔ x ∈ V) ∧ ∀ x ∈ V, V.valuation (τ x - x) < 1 :=
  Iff.rfl

/-- An inertia element of `V` acts trivially on `U = T/L`. -/
theorem galoisTate_sub_mem_connected_of_mem_inertiaSet {τ : Ω ≃ₐ[k] Ω}
    (hτ : τ ∈ inertiaSet k V) (y : tate 𝒥 Ω p) :
    galoisTate 𝒥 p τ y - y ∈ connected 𝒥 z 𝒢 hV p := by
  change 𝒢.jac.tateReduction hV p _ = 0
  rw [map_sub, galoisTate, 𝒢.jac.tateReduction_map_of_inertia hV p τ hτ.1 hτ.2, sub_self]

/-- **`geomInertia` acts trivially on `U = T/L`** when `L` is Galois stable. -/
theorem galoisTate_sub_mem_connected
    (hL : ∀ σ : Ω ≃ₐ[k] Ω, ∀ l ∈ connected 𝒥 z 𝒢 hV p,
      galoisTate 𝒥 p σ l ∈ connected 𝒥 z 𝒢 hV p)
    {τ : Ω ≃ₐ[k] Ω} (hτ : τ ∈ geomInertia k V) (y : tate 𝒥 Ω p) :
    galoisTate 𝒥 p τ y - y ∈ connected 𝒥 z 𝒢 hV p := by
  induction hτ using Subgroup.closure_induction generalizing y with
  | mem a ha =>
    obtain ⟨b, hb, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
    have h := hL c _ (galoisTate_sub_mem_connected_of_mem_inertiaSet (𝒢 := 𝒢) hb
      (galoisTate 𝒥 p c⁻¹ y))
    rwa [map_sub, galoisTate_inv_apply, ← galoisTate_mul, ← galoisTate_mul] at h
  | one => rw [galoisTate_one, sub_self]; exact zero_mem _
  | mul a b _ _ ha hb =>
    rw [galoisTate_mul, show galoisTate 𝒥 p a (galoisTate 𝒥 p b y) - y =
      (galoisTate 𝒥 p a (galoisTate 𝒥 p b y) - galoisTate 𝒥 p b y) +
        (galoisTate 𝒥 p b y - y) by abel]
    exact add_mem (ha _) (hb y)
  | inv a _ ha =>
    have h := ha (galoisTate 𝒥 p a⁻¹ y)
    rw [galoisTate_inv_apply] at h
    rw [← neg_sub]
    exact neg_mem h

/-- **`T_mult ⊆ L`** (splitlocal.tex l.42–50, `W ⊆ L/pL`): inertia acts trivially on `U = T/L`
and by `χ` on `T_mult`, so `(χ(τ) − 1) ū = 0` for `t ∈ T_mult`; and `U` is torsion free. -/
theorem multTate_le_connected
    (hχ : ∃ τ ∈ inertiaSet k V, cycloChar k Ω p τ ≠ 1) :
    multTate 𝒥 V p ≤ connected 𝒥 z 𝒢 hV p := by
  obtain ⟨τ, hτ, hχτ⟩ := hχ
  intro t ht
  have h1 := mem_multTate.mp ht τ (Subgroup.subset_normalClosure hτ)
  have h2 := congrArg (𝒢.jac.tateReduction hV p) h1
  rw [galoisTate, 𝒢.jac.tateReduction_map_of_inertia hV p τ hτ.1 hτ.2, map_smul] at h2
  have h3 : ((cycloChar k Ω p τ : ℤ_[p]) - 1) • 𝒢.jac.tateReduction hV p t = 0 := by
    rw [sub_smul, one_smul, ← h2, sub_self]
  refine TateModuleTorsionFree.eq_zero_of_smul_eq_zero ?_ h3
  rw [sub_ne_zero]
  exact fun h ↦ hχτ (Units.val_eq_one.mp h)

/-- **`W ⊆ L`**. -/
theorem wSub_le_connected (hχ : ∃ τ ∈ inertiaSet k V, cycloChar k Ω p τ ≠ 1) :
    wSub 𝒢 hV p ≤ connected 𝒥 z 𝒢 hV p :=
  sup_le (multTate_le_connected hχ) fun x hx ↦ by
    obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact Submodule.smul_mem _ _ hl

/-- **`L^⊥ ⊆ T_mult`** for a Galois-equivariant nondegenerate pairing `T × T → ℤ_p(1)`, written
with values in `ℤ_p` and the twist `e(σ x, σ y) = χ(σ) e(x, y)`. For `t ∈ L^⊥`, `τ ∈ geomInertia`
and any `x`: `e(x, τ t) = χ(τ) e(τ⁻¹ x, t)` and `τ⁻¹ x − x ∈ L`
(`galoisTate_sub_mem_connected`), so `e(x, τ t − χ(τ) t) = 0`. -/
theorem orthogonal_le_multTate (e : LinearMap.BilinForm ℤ_[p] (tate 𝒥 Ω p))
    (he : ∀ σ x y, e (galoisTate 𝒥 p σ x) (galoisTate 𝒥 p σ y) =
      (cycloChar k Ω p σ : ℤ_[p]) * e x y)
    (hnd : ∀ y, (∀ x, e x y = 0) → y = 0)
    (hL : ∀ σ : Ω ≃ₐ[k] Ω, ∀ l ∈ connected 𝒥 z 𝒢 hV p,
      galoisTate 𝒥 p σ l ∈ connected 𝒥 z 𝒢 hV p) :
    LinearMap.BilinForm.orthogonal e (connected 𝒥 z 𝒢 hV p) ≤ multTate 𝒥 V p := by
  intro t ht
  rw [mem_multTate]
  intro τ hτ
  rw [← sub_eq_zero]
  refine hnd _ fun x ↦ ?_
  have hx : e (galoisTate 𝒥 p τ⁻¹ x - x) t = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff.mp ht) _
      (galoisTate_sub_mem_connected hL (inv_mem hτ) x)
  have h := he τ (galoisTate 𝒥 p τ⁻¹ x) t
  rw [galoisTate_inv_apply] at h
  rw [map_sub, map_smul, h, smul_eq_mul, ← mul_sub, ← LinearMap.sub_apply, ← map_sub, hx,
    mul_zero]

end W

/-! ### The `p`-adic case -/

section Padic

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
  {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- **Every automorphism of `ℂ_p/k` acts on `T` as one that preserves `O_{ℂ_p}`.** Let `k̄` be
the algebraic closure of `k` in `ℂ_p`. Then `σ` restricts to an automorphism of `k̄/k`. It is an
isometry, because the absolute value of `k` extends uniquely to `k̄` (J. Neukirch, *Algebraic
Number Theory*, Ch. II, Theorem 4.8). So it extends by continuity to an automorphism `τ` of
the completion `ℂ_p` of `k̄`, and `τ` preserves `O_{ℂ_p}`. The `p`-power torsion points of `J`
over `ℂ_p` are defined over `k̄` (`J[p^n]` is finite étale over `k` and `k̄` is algebraically
closed), and `σ` and `τ` agree on `k̄`, so they act on `T` in the same way. Needs further
decomposition. -/
theorem exists_decomposition_eq (σ : ℂ_[p] ≃ₐ[k] ℂ_[p]) :
    ∃ τ : ℂ_[p] ≃ₐ[k] ℂ_[p], (∀ x, τ x ∈ PadicComplexInt p ↔ x ∈ PadicComplexInt p) ∧
      ∀ t, galoisTate 𝒥 p τ t = galoisTate 𝒥 p σ t := by
  sorry

variable {𝒥 z} in
/-- **`L` is stable under `Aut(ℂ_p/k)`** (splitlocal.tex l.21–23): by `exists_decomposition_eq`,
from its stability under the decomposition group (`GoodModel.map_mem_connectedTate`). -/
theorem galoisTate_mem_connected_padic (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (σ : ℂ_[p] ≃ₐ[k] ℂ_[p]) {t : tate 𝒥 ℂ_[p] p}
    (ht : t ∈ connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) :
    galoisTate 𝒥 p σ t ∈ connected 𝒥 z 𝒢 (comap_padicComplexInt p) p := by
  obtain ⟨τ, hτ, hτσ⟩ := exists_decomposition_eq p 𝒥 σ
  rw [← hτσ]
  exact 𝒢.jac.map_mem_connectedTate (comap_padicComplexInt p) p τ hτ ht

variable {𝒥 z} in
/-- **`W` is stable under `Aut(ℂ_p/k)`** (splitlocal.tex l.37–40). -/
theorem galoisTate_mem_wSub_padic (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (σ : ℂ_[p] ≃ₐ[k] ℂ_[p]) {w : tate 𝒥 ℂ_[p] p} (hw : w ∈ wSub 𝒢 (comap_padicComplexInt p) p) :
    galoisTate 𝒥 p σ w ∈ wSub 𝒢 (comap_padicComplexInt p) p :=
  galoisTate_mem_wSub σ (fun _ hl ↦ galoisTate_mem_connected_padic p 𝒢 σ hl) hw

/-- **Standard result.** The cyclotomic character is nontrivial on the inertia group of
`ℂ_p/k`. For `ζ` a primitive `p^m`-th root of unity, `ℚ_p(ζ)/ℚ_p` is totally ramified of degree
`(p − 1)p^{m−1}` (J. Neukirch, *Algebraic Number Theory*, Ch. II, Proposition 7.13). So for `m`
with `(p − 1)p^{m−1} > e(k/ℚ_p)`, `k(ζ)/k` is ramified and has an element `τ₀ ≠ 1` of its
inertia group, so `χ(τ₀) ≠ 1`. `τ₀` lifts to the inertia group of `k̄/k` (J.-P. Serre, *Local
Fields*, Ch. I, §7, Proposition 22). As in `exists_decomposition_eq`, an automorphism of `k̄/k`
is an isometry and extends by continuity to `ℂ_p`; the extension preserves `O_{ℂ_p}`, and acts
trivially on its residue field `𝔽̄_p`, which is the residue field of `k̄`. No Lean proof: Mathlib
has the cyclotomic character but not the ramification of `p`-adic cyclotomic extensions, and
Mathlib, TauCeti and openai/math do not extend automorphisms of `k̄` to `ℂ_p`. -/
theorem exists_inertia_cycloChar_ne_one :
    ∃ τ ∈ inertiaSet k (PadicComplexInt p), cycloChar k ℂ_[p] p τ ≠ 1 := by
  sorry

variable {𝒥 z} in
/-- **Standard result.** `rank T_mult = f`: `T_mult` is the Tate module of the multiplicative
part of `G = 𝒜[p^∞]`, which has height `f`.
* Over the completion `K` of the maximal unramified extension of `k`, whose absolute Galois group
  acts on `T` as the inertia group (see `geomInertia`), Tate's theorem identifies
  `Hom(μ_{p^∞}, G_{O_K})` with `Hom_{G_K}(ℤ_p(1), T)` (J. Tate, *p-divisible groups*, Proc.
  Conf. Local Fields, Driebergen 1966, Springer 1967, §4, Theorem 4 and Corollary 1). So `T_mult`
  is the Tate module of the largest multiplicative `p`-divisible subgroup `G^mult` of `G`.
* The principal polarization gives `G ≅ G^∨`, and `G^mult` is the Cartier dual of the étale
  quotient of `G^∨` (Tate, §2.2 and §2.3). That quotient has height the `p`-rank of the special
  fibre of `𝒜^∨`, which is `f`, since `𝒜^∨` and `𝒜` are isogenous (D. Mumford, *Abelian
  Varieties*, 2nd ed., 1974, §15).

No Lean proof: Mathlib, TauCeti and openai/math have no `p`-divisible groups over `O_k` and no
Tate's theorem. -/
theorem finrank_multTate (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) :
    Module.finrank ℤ_[p] (multTate 𝒥 (PadicComplexInt p) p) = 𝒢.jac.pRank p := by
  sorry

variable {𝒥 z} in
/-- **`|W/pL| = p^f`** (splitlocal.tex l.48–50: `W ⊆ L/pL` has dimension `f`).

Proof: `W/pL ≅ T_mult/(T_mult ∩ pL)`. Since `T_mult ⊆ L` (`multTate_le_connected` with
`exists_inertia_cycloChar_ne_one`) and `T_mult` is saturated in `T` (if `p t ∈ T_mult` then
`t ∈ T_mult`, since `T` is torsion free), `T_mult ∩ pL = p T_mult`. And `T_mult` is free of rank
`f` (`finrank_multTate`), so `|T_mult/p T_mult| = p^f`. -/
theorem card_wSub (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) :
    Nat.card (wSub 𝒢 (comap_padicComplexInt p) p ⧸
      ((p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p).comap
        (wSub 𝒢 (comap_padicComplexInt p) p).subtype) = p ^ 𝒢.jac.pRank p := by
  sorry

variable {𝒥 z} in
/-- **The properties of `W` used in §4**, in the form of `splitnorm` (#824) and `splitgood`
(#836): `W ⊆ L`, `W` is stable under `Aut(ℂ_p/k)`, and `|W/(W ∩ pL)| = p^f`. -/
theorem wSub_spec (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) :
    wSub 𝒢 (comap_padicComplexInt p) p ≤ connected 𝒥 z 𝒢 (comap_padicComplexInt p) p ∧
      (∀ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], ∀ w ∈ wSub 𝒢 (comap_padicComplexInt p) p,
        galoisTate 𝒥 p σ w ∈ wSub 𝒢 (comap_padicComplexInt p) p) ∧
      Nat.card (wSub 𝒢 (comap_padicComplexInt p) p ⧸
        ((p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p).comap
          (wSub 𝒢 (comap_padicComplexInt p) p).subtype) = p ^ 𝒢.jac.pRank p :=
  ⟨wSub_le_connected (exists_inertia_cycloChar_ne_one p),
    fun σ _ hw ↦ galoisTate_mem_wSub_padic p 𝒢 σ hw, card_wSub p 𝒢⟩

variable {𝒥 z} in
/-- **`W = L^⊥ mod p`**: the bridge to the draft's definition of `W` (splitlocal.tex l.37–50),
which the proof of Lemma 4.1 uses through the special Kummer classes. For a nondegenerate pairing
`T × T → ℤ_p(1)` that is equivariant under `Aut(ℂ_p/k)`, written with values in `ℤ_p` and the
twist by `χ` (for example the Weil pairing of `J`, `Standard.GaloisAbelData.tatePairing`, after
the choice of a generator of `ℤ_p(1)`), the orthogonal of `L` is `T_mult`. So
`W/pL = (L^⊥ + pL)/pL`. Under the Weil pairing on `J[p]`, this is the annihilator of `L/pL`.

Proof: `L^⊥ ⊆ T_mult` (`orthogonal_le_multTate`, with `galoisTate_mem_connected_padic`). Both
are saturated in `T`. `rank L^⊥ ≥ rank T − rank L = f` (`finrank_connectedTate_add_pRank`), and
`rank T_mult = f` (`finrank_multTate`). So `T_mult/L^⊥` is torsion free of rank `0`, hence `0`. -/
theorem orthogonal_eq_multTate (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (e : LinearMap.BilinForm ℤ_[p] (tate 𝒥 ℂ_[p] p))
    (he : ∀ σ x y, e (galoisTate 𝒥 p σ x) (galoisTate 𝒥 p σ y) =
      (cycloChar k ℂ_[p] p σ : ℤ_[p]) * e x y)
    (hnd : ∀ y, (∀ x, e x y = 0) → y = 0) :
    LinearMap.BilinForm.orthogonal e (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) =
      multTate 𝒥 (PadicComplexInt p) p := by
  sorry

variable {𝒥 z} in
/-- **Proposition 3.1** (`prop:metrored`, metrodisks.tex l.10–16) for `M = 1`: at every level
`n ≥ 1`, the factor `B_n` of `J_{C_n}` cut out by the characters of `T_n` that are nonzero on
`p^{n-1} W` (`imageAV` at `b = n`; see the module docstring) has potentially good reduction of
`p`-rank zero.

Proof in the draft (§3): the cyclic cover `D → Y` of degree `p^n` given by a row in `𝒰` is
`u^{p^n} = a` locally, with special differential `dā/ā` on `Y_0`. Its type-II points are the
Gauss point of `Y`, whose extension is purely inseparable of degree `p^n`, and Gauss points of
disks around the zeros of `dā/ā` at the radii `q_c(r) = q_j`, where the residue curves are
Frobenius twists of Artin–Schreier curves of genus `(p − 1)(d − 1)/2` and `p`-rank `0`
(eq:asredmetro). Their genera add up to `g(D)`. So `J_D` has potentially good reduction, and its
`p`-rank is that of `J_Y`; the complement of `J_Y` in `J_D` has `p`-rank `0`. `B_n` is a factor of
the product of these complements up to isogeny. The plan is #868; the valuation computation is
#869 and the criterion from valuations to good reduction is #870. Needs further
decomposition. -/
theorem metrored (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (hp : 2 * (ofTC 𝒥.J).dimNat < p)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) (hf : 0 < 𝒢.jac.pRank p)
    {n : ℕ} (hn : 1 ≤ n) (qZ : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) :
    CpExt.PotentiallyGoodPRankZero p
      (ofTC (imageAV qZ 𝒥Z (wSub 𝒢 (comap_padicComplexInt p) p))) := by
  sorry

end Padic

end SplitLocal

end SectionConjecture
