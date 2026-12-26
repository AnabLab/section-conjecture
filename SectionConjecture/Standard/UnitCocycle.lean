import SectionConjecture.Standard.FiniteLocalDuality
import SectionConjecture.Standard.FiniteLocalDualityOne
import SectionConjecture.Standard.FiniteTateDuality
import SectionConjecture.Standard.CupCoboundary
import SectionConjecture.Standard.LocalGaloisCohomology
import SectionConjecture.Standard.PadicSylow
import SectionConjecture.Standard.HochschildSerreMiddleRational.CocycleTwo
import TauCeti.Algebra.Module.CharacterModule

/-!
# Local duality in terms of explicit cocycles with values in `K̄ˣ`

Let `k` be a finite extension of `ℚ_p` and `K̄` any algebraic closure of `k`. This file and
`Standard/IsotropicCocycles.lean` restate two facts on the cohomology of `G = Gal(K̄/k)` for
explicit cochains, so that they can be applied to cochains made from functions on a curve.

* `exists_unitCocycle_invariant`: the Brauer group of `k` embeds in `ℚ/ℤ`. There is an additive
  map from the locally constant two-cocycles `G × G → K̄ˣ` to `ℚ/ℤ` whose kernel consists of the
  coboundaries of locally constant cochains.
* `mem_of_forall_isUnitCoboundary_cup` (in `Standard/IsotropicCocycles.lean`, from
  `mem_of_forall_pairing_eq_zero` below): let `M` be a finite `G`-module with an equivariant
  nondegenerate pairing `e : M × M → μ_n`, and `S` a group of one-cocycles `G → M` containing the
  coboundaries, such that `(σ, τ) ↦ e(a σ, σ b τ)` is a coboundary in `K̄ˣ` for `a, b ∈ S`. If `S`
  has at least `|H¹(G, M)|^{1/2}` classes, a cocycle orthogonal to `S` lies in `S`. This is Tate's
  local duality with his formula for the Euler characteristic, and a count.
-/

namespace SectionConjecture.Standard

noncomputable section

open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology CategoryTheory

/-! ### A maximal isotropic subgroup is its own annihilator -/

/-- Let `⟨·,·⟩ : H × H → ℚ/ℤ` be a pairing on a finite group, nondegenerate on the left, and `S`
an isotropic subgroup with `|H| ≤ |S|²`. Then every element orthogonal to `S` lies in `S`. -/
theorem mem_of_forall_pairing_eq_zero {H : Type*} [AddCommGroup H] [Finite H]
    (P : H →+ H →+ AddCircle (1 : ℚ)) (hP : ∀ x, (∀ y, P x y = 0) → x = 0) (S : AddSubgroup H)
    (hS : ∀ x ∈ S, ∀ y ∈ S, P x y = 0) (hcard : Nat.card H ≤ Nat.card S ^ 2) {x : H}
    (hx : ∀ y ∈ S, P x y = 0) : x ∈ S := by
  let T : AddSubgroup H :=
    { carrier := {x | ∀ y ∈ S, P x y = 0}
      add_mem' := fun {a b} ha hb y hy ↦ by rw [map_add, AddMonoidHom.add_apply, ha y hy, hb y hy,
        add_zero]
      zero_mem' := fun y _ ↦ by rw [map_zero, AddMonoidHom.zero_apply]
      neg_mem' := fun {a} ha y hy ↦ by rw [map_neg, AddMonoidHom.neg_apply, ha y hy, neg_zero] }
  have hST : S ≤ T := fun a ha y hy ↦ hS a ha y hy
  let f : T → CharacterModule (H ⧸ S) := fun a ↦ QuotientAddGroup.lift S (P a) fun y hy ↦ a.2 y hy
  have hf : Function.Injective f := fun a b hab ↦ by
    refine Subtype.ext (sub_eq_zero.mp (hP _ fun y ↦ ?_))
    have h : P a y = P b y := DFunLike.congr_fun hab (QuotientAddGroup.mk y)
    rw [map_sub, AddMonoidHom.sub_apply, h, sub_self]
  have hfin : Finite (CharacterModule (H ⧸ S)) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [TauCeti.natCard_characterModule]
    exact Nat.card_pos.ne'
  have h1 : Nat.card T ≤ Nat.card (H ⧸ S) :=
    (Nat.card_le_card_of_injective f hf).trans_eq (TauCeti.natCard_characterModule _)
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S
  have h3 : 0 < Nat.card S := Nat.card_pos
  have h4 : Nat.card (H ⧸ S) ≤ Nat.card S := by
    rw [h2, sq] at hcard
    exact Nat.le_of_mul_le_mul_right hcard h3
  have h5 : S = T := AddSubgroup.eq_of_le_of_card_ge hST (h1.trans h4)
  rw [h5]
  exact hx

/-! ### Cocycles with values in `K̄ˣ` -/

section Units

variable {k Kb : Type} [Field k] [Field Kb] [Algebra k Kb]

/-- `σ ∈ Gal(K̄/k)` on `K̄ˣ`. -/
abbrev unitsAct (σ : Gal(Kb/k)) : Kbˣ →* Kbˣ := Units.map (σ.toRingEquiv : Kb →* Kb)

theorem unitsAct_mul (σ τ : Gal(Kb/k)) (u : Kbˣ) :
    unitsAct (σ * τ) u = unitsAct σ (unitsAct τ u) :=
  Units.ext rfl

variable (k Kb) in
/-- The locally constant two-cocycles of `Gal(K̄/k)` with values in `K̄ˣ`. -/
def unitCocycles : Subgroup (Gal(Kb/k) × Gal(Kb/k) → Kbˣ) where
  carrier := {c | IsLocallyConstant c ∧ ∀ g h j,
    unitsAct g (c (h, j)) * c (g, h * j) = c (g * h, j) * c (g, h)}
  mul_mem' {c d} hc hd := ⟨hc.1.mul hd.1, fun g h j ↦ by
    have h1 := hc.2 g h j
    have h2 := hd.2 g h j
    simp only [Pi.mul_apply, map_mul]
    calc _ = (unitsAct g (c (h, j)) * c (g, h * j)) * (unitsAct g (d (h, j)) * d (g, h * j)) := by
          ac_rfl
      _ = _ := by rw [h1, h2]; ac_rfl⟩
  one_mem' := ⟨IsLocallyConstant.const 1, fun g h j ↦ by simp⟩
  inv_mem' {c} hc := ⟨hc.1.inv, fun g h j ↦ by
    have h1 := congrArg (·⁻¹) (hc.2 g h j)
    simpa only [Pi.inv_apply, map_inv, mul_inv] using h1⟩

/-- `c` is the coboundary of a locally constant cochain `Gal(K̄/k) → K̄ˣ`. -/
def IsUnitCoboundary (c : Gal(Kb/k) × Gal(Kb/k) → Kbˣ) : Prop :=
  ∃ b : Gal(Kb/k) → Kbˣ, IsLocallyConstant b ∧
    ∀ g h, c (g, h) * b (g * h) = unitsAct g (b h) * b g

variable [CharZero k] [IsAlgClosure k Kb]

/-- `K̄ˣ`, for any algebraic closure `K̄`, inside the coefficients of the Brauer group. -/
def unitsToRep : Kbˣ →* (SeparableClosure k)ˣ where
  toFun u := Units.mk0 ⟨IsAlgClosure.equiv k Kb (AlgebraicClosure k) u,
      (Algebra.IsSeparable.isSeparable k _ : IsSeparable k _)⟩ fun h ↦
    u.ne_zero ((map_eq_zero _).mp (congrArg Subtype.val h))
  map_one' := Units.ext (Subtype.ext (by simp))
  map_mul' _ _ := Units.ext (Subtype.ext (by simp))

theorem unitsToRep_bijective : Function.Bijective (unitsToRep (k := k) (Kb := Kb)) := by
  refine ⟨fun u v h ↦ Units.ext ((IsAlgClosure.equiv k Kb (AlgebraicClosure k)).injective
    (congrArg (fun z : (SeparableClosure k)ˣ ↦ ((z : SeparableClosure k) : AlgebraicClosure k)) h)),
    fun v ↦ ?_⟩
  refine ⟨Units.mk0 ((IsAlgClosure.equiv k Kb (AlgebraicClosure k)).symm (v : SeparableClosure k))
    fun h ↦ v.ne_zero (Subtype.ext ((map_eq_zero _).mp h)), Units.ext (Subtype.ext ?_)⟩
  exact (IsAlgClosure.equiv k Kb (AlgebraicClosure k)).apply_symm_apply _

variable (k Kb) in
/-- `G_k = Gal(AlgebraicClosure k / k) ≅ Gal(K̄/k)`. -/
def galClosureEquiv : Field.absoluteGaloisGroup k ≃* Gal(Kb/k) :=
  AlgEquiv.autCongr (IsAlgClosure.equiv k Kb (AlgebraicClosure k)).symm

omit [CharZero k] in
theorem continuous_galClosureEquiv : Continuous (galClosureEquiv k Kb) :=
  continuous_algEquiv_autCongr _

omit [CharZero k] in
theorem continuous_galClosureEquiv_symm : Continuous (galClosureEquiv k Kb).symm :=
  continuous_algEquiv_autCongr (IsAlgClosure.equiv k Kb (AlgebraicClosure k))

/-- `K̄ˣ`, identified with the coefficients of the Brauer group. -/
def toRep (u : Kbˣ) : unitsRep k :=
  (Additive.ofMul (unitsToRep u) : UnitsCoeff k)

theorem toRep_bijective : Function.Bijective (toRep (k := k) (Kb := Kb)) :=
  Additive.ofMul.bijective.comp unitsToRep_bijective

theorem toRep_one : toRep (k := k) (1 : Kbˣ) = 0 :=
  congrArg Additive.ofMul (map_one unitsToRep)

theorem toRep_mul (u v : Kbˣ) : toRep (k := k) (u * v) = toRep u + toRep v :=
  congrArg Additive.ofMul (map_mul unitsToRep u v)

/-- `toRep` commutes with the Galois actions. -/
theorem toRep_unitsAct (σ : Field.absoluteGaloisGroup k) (u : Kbˣ) :
    toRep (unitsAct (galClosureEquiv k Kb σ) u) = (unitsRep k).ρ σ (toRep u) := by
  apply Additive.toMul.injective
  refine Units.ext (Subtype.ext ?_)
  refine Eq.trans ?_ (coe_absoluteGaloisGroupRestrictEquiv_apply (K := k) σ
    ((unitsToRep u : (SeparableClosure k)ˣ) : SeparableClosure k)).symm
  exact (IsAlgClosure.equiv k Kb (AlgebraicClosure k)).apply_symm_apply _

/-- A locally constant two-cocycle in `K̄ˣ`, as a two-cocycle in the coefficients of the Brauer
group. -/
def toContZ2 : Additive (unitCocycles k Kb) →+ contZ2 (unitsRep k) where
  toFun c := ⟨fun p ↦ toRep
      ((c.toMul : Gal(Kb/k) × Gal(Kb/k) → Kbˣ)
        (galClosureEquiv k Kb p.1, galClosureEquiv k Kb p.2)), by
    refine ⟨((c.toMul.2.1.comp_continuous (f := fun p : Field.absoluteGaloisGroup k ×
      Field.absoluteGaloisGroup k ↦ (galClosureEquiv k Kb p.1, galClosureEquiv k Kb p.2))
      ((continuous_galClosureEquiv.comp continuous_fst).prodMk
        (continuous_galClosureEquiv.comp continuous_snd))).comp toRep).continuous, fun g h j ↦ ?_⟩
    have h1 := congrArg (toRep (k := k))
      (c.toMul.2.2 (galClosureEquiv k Kb g) (galClosureEquiv k Kb h) (galClosureEquiv k Kb j))
    rw [toRep_mul, toRep_mul, ← map_mul (galClosureEquiv k Kb), ← map_mul (galClosureEquiv k Kb),
      toRep_unitsAct] at h1
    rw [sub_add_eq_add_sub, h1]
    abel⟩
  map_zero' := Subtype.ext (funext fun p ↦ toRep_one)
  map_add' c d := Subtype.ext (funext fun p ↦ toRep_mul _ _)

omit [CharZero k] in
theorem continuous_unitsRep : Continuous
    fun p : Field.absoluteGaloisGroup k × unitsRep k ↦ (unitsRep k).ρ p.1 p.2 := by
  let := TopRep.distribMulAction (unitsRep k)
  exact continuous_smul (M := Field.absoluteGaloisGroup k) (X := unitsRep k)

/-- Coboundaries in `K̄ˣ` and in the coefficients of the Brauer group correspond. -/
theorem isUnitCoboundary_iff (c : Gal(Kb/k) × Gal(Kb/k) → Kbˣ) :
    IsUnitCoboundary c ↔ ∃ b : Field.absoluteGaloisGroup k → unitsRep k, Continuous b ∧
      ∀ g h, toRep (c (galClosureEquiv k Kb g, galClosureEquiv k Kb h)) =
        (unitsRep k).ρ g (b h) - b (g * h) + b g := by
  have h3 (a b c d : unitsRep k) : a = b - c + d ↔ a + c = b + d := by
    rw [sub_add_eq_add_sub, eq_sub_iff_add_eq]
  constructor
  · rintro ⟨b, hb, h⟩
    refine ⟨fun g ↦ toRep (b (galClosureEquiv k Kb g)),
      ((hb.comp_continuous continuous_galClosureEquiv).comp toRep).continuous, fun g j ↦ ?_⟩
    have h2 := congrArg (toRep (k := k)) (h (galClosureEquiv k Kb g) (galClosureEquiv k Kb j))
    rw [toRep_mul, toRep_mul, toRep_unitsAct, ← map_mul (galClosureEquiv k Kb)] at h2
    exact (h3 _ _ _ _).mpr h2
  · rintro ⟨b, hb, h⟩
    let e := Equiv.ofBijective _ (toRep_bijective (k := k) (Kb := Kb))
    have he (v) : toRep (e.symm v) = v := e.apply_symm_apply v
    let b' : Gal(Kb/k) → Kbˣ := fun g ↦ e.symm (b ((galClosureEquiv k Kb).symm g))
    have hb' (g : Field.absoluteGaloisGroup k) : toRep (b' (galClosureEquiv k Kb g)) = b g := by
      simp only [b', he, MulEquiv.symm_apply_apply]
    refine ⟨b', ((IsLocallyConstant.iff_continuous _).mpr
      (hb.comp continuous_galClosureEquiv_symm)).comp e.symm, fun g j ↦ ?_⟩
    apply (toRep_bijective (k := k)).1
    obtain ⟨g, rfl⟩ := (galClosureEquiv k Kb).surjective g
    obtain ⟨j, rfl⟩ := (galClosureEquiv k Kb).surjective j
    rw [toRep_mul, toRep_mul, toRep_unitsAct, ← map_mul (galClosureEquiv k Kb), hb', hb', hb']
    exact (h3 _ _ _ _).mp (h g j)

variable (k Kb) in
/-- **The Brauer group of a local field embeds in `ℚ/ℤ`**, in terms of cocycles: an additive map
from the locally constant two-cocycles of `Gal(K̄/k)` in `K̄ˣ` to `ℚ/ℤ` that vanishes exactly on
the coboundaries. It is the local invariant `brInv`. -/
theorem exists_unitCocycle_invariant [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] :
    ∃ I : Additive (unitCocycles k Kb) →+ AddCircle (1 : ℚ),
      ∀ c, I (Additive.ofMul c) = 0 ↔ IsUnitCoboundary (c : Gal(Kb/k) × Gal(Kb/k) → Kbˣ) := by
  let f : Br k →+ AddCircle (1 : ℚ) := AddMonoidHom.mk' (brInv k) (brInv_add k)
  refine ⟨(f.comp (cocycleClass₂ continuous_unitsRep).toAddMonoidHom).comp toContZ2, fun c ↦ ?_⟩
  have h1 : f (cocycleClass₂ continuous_unitsRep (toContZ2 (Additive.ofMul c))) = 0 ↔
      cocycleClass₂ continuous_unitsRep (toContZ2 (Additive.ofMul c)) = 0 :=
    map_eq_zero_iff f (brInv_bijective k).injective
  exact h1.trans ((cocycleClass₂_eq_zero_iff _ _).trans (isUnitCoboundary_iff _).symm)

end Units

end

end SectionConjecture.Standard
