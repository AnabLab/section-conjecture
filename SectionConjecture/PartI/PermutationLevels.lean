import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Topology.Algebra.Group.Basic

/-!
# The levels `P_j = p^n T ⋊ H` and the twisted permutation modules (draft §5)

Item P1 of the proof plan of Theorem 5.1 (#557, #705). In §5 of the draft (`splitglobal.tex`
l.297–318): "Choose `P = p^u T ⋊ H` […] We have `P_j = p^{u+j} T ⋊ H^{p^j}`. […] As a
permutation coefficient system, `ℚ_p[Γ/P_j]` is the product-set representation on
`T_n × Gal(L_j/K)`, by the affine action on the first factor and the regular action on the
second. In fact the stabilizer of `(0,1)` is `P_j`."

For a commutative group `T`, written multiplicatively as `T = Δ^{ab}` is, a group `G` acting on it
by `φ`, a natural number `m` and a subgroup `H ≤ G`:

* `affineLevel φ m H`: the subgroup `T^m ⋊ H` of `T ⋊ G`. For `m = p^n` and `H = H^{p^j}` this is
  `P_j = p^n T ⋊ H^{p^j}` of the draft, `n = u + j`.
* `affineLevelQuotientEquiv`: `(T ⋊ G) ⧸ (T^m ⋊ H) ≃ T/T^m × G/H`, `x ↦ (x.left, x.right)`. On
  the right `T ⋊ G` acts affinely on the first factor and by left translation on the second
  (`affineLevelQuotientEquiv_smul`), and the class of `1` corresponds to `(0, 1)`.
* `index_affineLevel`: `[T ⋊ G : T^m ⋊ H] = [T : T^m] · [G : H]`.
* `TwistedPerm π P A`: the permutation module `A[Γ/P]` of a group `𝒢` acting on `Γ/P` through
  `π : 𝒢 →* Γ`, twisted by a `𝒢`-module `A`: the functions `Γ/P → A` with
  `(g • f) x = g • f ((π g)⁻¹ • x)`. For `𝒢 = Π`, `Γ` and `P = P_j` as above and `A = ℚ_p(1)`
  this is `ℚ_p[Γ/P_j](1)` (l.315–316). The twist is a parameter: `A` is any `𝒢`-module.
-/

namespace SectionConjecture.PartI

section AffineLevel

variable {T G : Type*} [CommGroup T] [Group G] (φ : G →* MulAut T)

/-- An automorphism of `T` preserves the subgroup `T^m` of `m`-th powers. -/
theorem map_mem_powRange (ψ : MulAut T) (m : ℕ) {t : T}
    (ht : t ∈ (powMonoidHom m : T →* T).range) : ψ t ∈ (powMonoidHom m : T →* T).range := by
  obtain ⟨s, rfl⟩ := ht
  exact ⟨ψ s, by simp [map_pow]⟩

theorem map_mem_powRange_iff (ψ : MulAut T) (m : ℕ) {t : T} :
    ψ t ∈ (powMonoidHom m : T →* T).range ↔ t ∈ (powMonoidHom m : T →* T).range := by
  refine ⟨fun h => ?_, map_mem_powRange ψ m⟩
  simpa using map_mem_powRange ψ⁻¹ m h

/-- **The level `T^m ⋊ H`** of `T ⋊ G` (draft §5, splitglobal.tex l.297–306): the elements
`(t, h)` with `t` an `m`-th power and `h ∈ H`. For `T = T_p J_X`, `m = p^n` and `H = H^{p^j}` this
is the subgroup `P_j = p^n T ⋊ H^{p^j}`, `n = u + j`, of `Γ = T ⋊ G`. -/
def affineLevel (m : ℕ) (H : Subgroup G) : Subgroup (T ⋊[φ] G) where
  carrier := {x | x.left ∈ (powMonoidHom m : T →* T).range ∧ x.right ∈ H}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, H.mul_mem ha.2 hb.2⟩
    rw [SemidirectProduct.mul_left]
    exact Subgroup.mul_mem _ ha.1 (map_mem_powRange _ m hb.1)
  one_mem' := ⟨by simp, H.one_mem⟩
  inv_mem' {a} ha := by
    refine ⟨?_, by simpa using H.inv_mem ha.2⟩
    rw [SemidirectProduct.inv_left]
    exact map_mem_powRange _ m (Subgroup.inv_mem _ ha.1)

variable {φ}

@[simp]
theorem mem_affineLevel {m : ℕ} {H : Subgroup G} {x : T ⋊[φ] G} :
    x ∈ affineLevel φ m H ↔ x.left ∈ (powMonoidHom m : T →* T).range ∧ x.right ∈ H :=
  Iff.rfl

variable (φ)

/-- The coordinates of `x : T ⋊ G` modulo `T^m` and modulo `H`. -/
def affineLevelCoord (m : ℕ) (H : Subgroup G) (x : T ⋊[φ] G) :
    (T ⧸ (powMonoidHom m : T →* T).range) × (G ⧸ H) :=
  ((x.left : T ⧸ (powMonoidHom m : T →* T).range), (x.right : G ⧸ H))

theorem affineLevelCoord_eq_iff (m : ℕ) (H : Subgroup G) (a b : T ⋊[φ] G) :
    affineLevelCoord φ m H a = affineLevelCoord φ m H b ↔ a⁻¹ * b ∈ affineLevel φ m H := by
  simp only [affineLevelCoord, Prod.mk.injEq, QuotientGroup.eq, mem_affineLevel,
    SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.mul_right,
    SemidirectProduct.inv_right]
  rw [← map_mul, map_mem_powRange_iff]

/-- **`Γ/P_j` is the product set `T_n × G/H`** (draft §5, splitglobal.tex l.310–314): the map
`(T ⋊ G) ⧸ (T^m ⋊ H) ≃ T/T^m × G/H`, `x ↦ (x.left, x.right)`. The stabilizer of `(0, 1)` is
`T^m ⋊ H`, and `T ⋊ G` acts by the affine action on the first factor and by left translation
on the second (`affineLevelQuotientEquiv_smul`). -/
noncomputable def affineLevelQuotientEquiv (m : ℕ) (H : Subgroup G) :
    (T ⋊[φ] G) ⧸ affineLevel φ m H ≃ (T ⧸ (powMonoidHom m : T →* T).range) × (G ⧸ H) :=
  Equiv.ofBijective
    (Quotient.lift (affineLevelCoord φ m H) fun a b h =>
      (affineLevelCoord_eq_iff φ m H a b).2 (QuotientGroup.leftRel_apply.mp h))
    ⟨fun x y => by
      induction x using QuotientGroup.induction_on
      induction y using QuotientGroup.induction_on
      intro h
      exact QuotientGroup.eq.mpr ((affineLevelCoord_eq_iff φ m H _ _).1 h),
    fun ⟨t, g⟩ => by
      induction t using QuotientGroup.induction_on
      induction g using QuotientGroup.induction_on
      exact ⟨((⟨_, _⟩ : T ⋊[φ] G) : (T ⋊[φ] G) ⧸ affineLevel φ m H), rfl⟩⟩

@[simp]
theorem affineLevelQuotientEquiv_mk (m : ℕ) (H : Subgroup G) (x : T ⋊[φ] G) :
    affineLevelQuotientEquiv φ m H (x : (T ⋊[φ] G) ⧸ affineLevel φ m H) =
      ((x.left : T ⧸ (powMonoidHom m : T →* T).range), (x.right : G ⧸ H)) :=
  rfl

/-- The action of `T ⋊ G` on `T/T^m × G/H` through `affineLevelQuotientEquiv`: `(t, g)` sends
`(a, b)` to `(t · φ_g(a), g b)`, the affine action on the first factor and left translation on
the second (draft §5, splitglobal.tex l.310–313). -/
theorem affineLevelQuotientEquiv_smul (m : ℕ) (H : Subgroup G) (y x : T ⋊[φ] G) :
    affineLevelQuotientEquiv φ m H (y • (x : (T ⋊[φ] G) ⧸ affineLevel φ m H)) =
      (((y.left * φ y.right x.left : T) : T ⧸ (powMonoidHom m : T →* T).range),
        ((y.right * x.right : G) : G ⧸ H)) :=
  rfl

/-- **The index of `T^m ⋊ H`** (draft §5, eq:index, splitglobal.tex l.308–310):
`[T ⋊ G : T^m ⋊ H] = [T : T^m] · [G : H]`. -/
theorem index_affineLevel (m : ℕ) (H : Subgroup G) :
    (affineLevel φ m H).index = (powMonoidHom m : T →* T).range.index * H.index := by
  rw [Subgroup.index_eq_card, Nat.card_congr (affineLevelQuotientEquiv φ m H), Nat.card_prod,
    ← Subgroup.index_eq_card, ← Subgroup.index_eq_card]

end AffineLevel

section TwistedPerm

variable {𝒢 Γ : Type*} [Group 𝒢] [Group Γ]

/-- **The twisted permutation module `A[Γ/P]`** (draft §5, splitglobal.tex l.315–316): for a
group `𝒢` acting on `Γ/P` through `π : 𝒢 →* Γ` and a `𝒢`-module `A`, the functions `Γ/P → A`
with the diagonal action `(g • f) x = g • f ((π g)⁻¹ • x)`. For `𝒢 = Π`, `Γ = T ⋊ G`,
`P = P_j` and `A = ℚ_p(1)` this is `ℚ_p[Γ/P_j](1)`, and for `A = μ_{p^m}` its finite levels. By
`affineLevelQuotientEquiv` it is the twisted permutation module of `C_n` together with the field
extension `L_j/K`. -/
@[nolint unusedArguments]
def TwistedPerm (_π : 𝒢 →* Γ) (P : Subgroup Γ) (A : Type*) : Type _ := Γ ⧸ P → A

namespace TwistedPerm

variable (π : 𝒢 →* Γ) (P : Subgroup Γ) (A : Type*)

instance [AddCommGroup A] : AddCommGroup (TwistedPerm π P A) :=
  inferInstanceAs (AddCommGroup (Γ ⧸ P → A))

instance [TopologicalSpace A] : TopologicalSpace (TwistedPerm π P A) :=
  inferInstanceAs (TopologicalSpace (Γ ⧸ P → A))

/-- For finitely many cosets and discrete `A`, the module `A[Γ/P]` is discrete. -/
instance [TopologicalSpace A] [DiscreteTopology A] [Finite (Γ ⧸ P)] :
    DiscreteTopology (TwistedPerm π P A) :=
  inferInstanceAs (DiscreteTopology (Γ ⧸ P → A))

variable {π P A}

/-- The values of an element of `A[Γ/P]`. -/
def toFun (f : TwistedPerm π P A) : Γ ⧸ P → A := f

/-- The element of `A[Γ/P]` with given values. -/
def ofFun (f : Γ ⧸ P → A) : TwistedPerm π P A := f

@[simp]
theorem toFun_ofFun (f : Γ ⧸ P → A) : toFun (ofFun (π := π) f) = f :=
  rfl

@[simp]
theorem ofFun_toFun (f : TwistedPerm π P A) : ofFun (toFun f) = f :=
  rfl

@[ext]
theorem ext {f f' : TwistedPerm π P A} (h : ∀ x, toFun f x = toFun f' x) : f = f' :=
  funext h

section Action

variable [AddCommGroup A]

@[simp]
theorem toFun_add (f f' : TwistedPerm π P A) (x : Γ ⧸ P) :
    toFun (f + f') x = toFun f x + toFun f' x :=
  rfl

@[simp]
theorem toFun_zero (x : Γ ⧸ P) : toFun (0 : TwistedPerm π P A) x = 0 :=
  rfl

variable [DistribMulAction 𝒢 A]

instance : SMul 𝒢 (TwistedPerm π P A) where
  smul g f := ofFun fun x => g • toFun f ((π g)⁻¹ • x)

@[simp]
theorem toFun_smul (g : 𝒢) (f : TwistedPerm π P A) (x : Γ ⧸ P) :
    toFun (g • f) x = g • toFun f ((π g)⁻¹ • x) :=
  rfl

instance : DistribMulAction 𝒢 (TwistedPerm π P A) where
  one_smul f := by ext x; simp
  mul_smul g h f := by ext x; simp [mul_smul]
  smul_zero g := by ext x; simp
  smul_add g f f' := by ext x; simp

end Action

end TwistedPerm

end TwistedPerm

end SectionConjecture.PartI
