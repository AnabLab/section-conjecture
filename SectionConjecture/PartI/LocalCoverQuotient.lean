import SectionConjecture.PartI.LocalCoverTranslation

/-!
# Quotients of the local covers by groups of translations (#586)

Item L2 of the Theorem 5.1 work list (#557, #586), second part. The covers `Y_n`, `Z_n` and
`D_{χ,n}` of §4 (splitlocal.tex l.21–75, l.104–113) are quotients of a local cover
`C_N = X ×_{A,[N]} A` by a group `H ⊆ J[N]` of translations. There is no quotient construction
for schemes here, so, as for `GoodModels`, a quotient is a structure, and its existence is a goal
(stated separately); later steps take a quotient as a parameter.

* `Torsion 𝒥 Ω N = J[N](Ω)` and `translateT t`, the translation by `t ∈ J[N](Ω)`
  (`translateΩ` of `LocalCoverTranslation.lean`);
* `CoverQuotient 𝒥 z Ω N H`: a curve `curve` over `k` with `π : C_N → curve` such that `π_Ω` is
  invariant under the translations by `H`, and every morphism from `C_N` (over `k`), or from
  `(C_N)_Ω` (over `Ω`), invariant under `H` factors uniquely through `π`, resp. `π_Ω`;
* `CoverQuotient.lift`, `liftΩ`, `hom_ext`, `homΩ_ext`: the universal properties;
* `CoverQuotient.toCurve : curve → X_k` and the base points `basePoint`, `basePointΩ`;
* `CoverQuotient.deck q : Multiplicative J[N](Ω) →* Aut (curve_Ω)`: the translations descend to the
  quotient since `J[N]` is commutative, and `H` acts trivially (`deck_eq_one_of_mem`);
* `CoverQuotient.map q q' h hH : curve → curve'` for quotients at levels `N = N' d` with
  `d H ⊆ H'`, compatible with `π`, `toCurve` and the deck actions.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace SectionConjecture.LocalCover

variable {K : Type} [Field K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
  {k : Type} [Field k] [Algebra K k] (z : X.Point k) (Ω : Type) [Field Ω] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

local notation "sΩ" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))

/-! ### Torsion points and the translations by them -/

omit [Algebra k Ω] [IsScalarTower K k Ω] in
/-- `J[N](Ω)`: the `N`-torsion points of `J` over `Ω`, which act on `(C_N)_Ω` by translation. -/
abbrev Torsion (N : ℕ) : AddSubgroup ((ofTC 𝒥.J).Point Ω) :=
  AddSubgroup.torsionBy _ (N : ℤ)

variable {𝒥 Ω}

theorem Torsion.nsmul {N : ℕ} (t : Torsion 𝒥 Ω N) :
    N • (t : (ofTC 𝒥.J).Point Ω) = 0 :=
  AddSubgroup.torsionBy.nsmul_iff.mp t.2

variable (𝒥) in
/-- Multiplication by `d`, `J[N](Ω) → J[N'](Ω)` for `N = N' d`. -/
def torsionMap {N N' d : ℕ} (h : N = N' * d) : Torsion 𝒥 Ω N →+ Torsion 𝒥 Ω N' where
  toFun t := ⟨d • (t : (ofTC 𝒥.J).Point Ω), AddSubgroup.torsionBy.nsmul_iff.mpr (by
    rw [smul_smul, ← h]
    exact Torsion.nsmul t)⟩
  map_zero' := Subtype.ext (smul_zero d)
  map_add' s t := Subtype.ext (smul_add d (s : (ofTC 𝒥.J).Point Ω) t)

@[simp]
theorem coe_torsionMap {N N' d : ℕ} (h : N = N' * d) (t : Torsion 𝒥 Ω N) :
    (torsionMap 𝒥 h t : (ofTC 𝒥.J).Point Ω) = d • (t : (ofTC 𝒥.J).Point Ω) :=
  rfl

variable (𝒥) in
/-- Translation by `t ∈ J[N](Ω)` on `(C_N)_Ω`. -/
abbrev translateT {N : ℕ} (t : Torsion 𝒥 Ω N) :
    (baseChangeOver k Ω).obj (cover 𝒥 z N) ⟶ (baseChangeOver k Ω).obj (cover 𝒥 z N) :=
  translateΩ 𝒥 z Ω N t (Torsion.nsmul t)

@[reassoc]
theorem translateT_toCurve {N : ℕ} (t : Torsion 𝒥 Ω N) :
    translateT 𝒥 z t ≫ (baseChangeOver k Ω).map (toCurve 𝒥 z N) =
      (baseChangeOver k Ω).map (toCurve 𝒥 z N) :=
  translateΩ_toCurve 𝒥 _ _

theorem translateT_zero (N : ℕ) : translateT 𝒥 z (0 : Torsion 𝒥 Ω N) = 𝟙 _ :=
  translateΩ_zero 𝒥 N

@[reassoc]
theorem translateT_add {N : ℕ} (s t : Torsion 𝒥 Ω N) :
    translateT 𝒥 z s ≫ translateT 𝒥 z t = translateT 𝒥 z (s + t) :=
  translateΩ_add 𝒥 N _ _ _ _

@[reassoc]
theorem translateT_comm {N : ℕ} (s t : Torsion 𝒥 Ω N) :
    translateT 𝒥 z s ≫ translateT 𝒥 z t = translateT 𝒥 z t ≫ translateT 𝒥 z s :=
  translateΩ_comm 𝒥 N _ _ _ _

@[reassoc]
theorem translateT_map {N N' d : ℕ} (h : N = N' * d) (t : Torsion 𝒥 Ω N) :
    translateT 𝒥 z t ≫ (baseChangeOver k Ω).map (map 𝒥 z h) =
      (baseChangeOver k Ω).map (map 𝒥 z h) ≫ translateT 𝒥 z (torsionMap 𝒥 h t) :=
  translateΩ_map 𝒥 h _ _

/-! ### Points over `Ω` -/

omit [Algebra K k] in
variable (Ω) in
/-- The point `y_Ω ∈ W(Ω)` of a `k`-point `y ∈ W(k)`. -/
def pointΩ {W : Over (Spec (.of k))} (y : 𝟙_ (Over (Spec (.of k))) ⟶ W) :
    𝟙_ (Over (Spec (.of Ω))) ⟶ (baseChangeOver k Ω).obj W :=
  Over.homMk (pullback.lift (sΩ ≫ y.left) (𝟙 _) (by
    rw [Category.assoc, Over.w y, Category.id_comp]
    exact Category.comp_id _)) (pullback.lift_snd _ _ _)

/-! ### Quotients of a local cover -/

variable (𝒥 Ω) in
/-- **A quotient of the local cover `C_N` by a group `H ⊆ J[N](Ω)` of translations**
(splitlocal.tex l.21–75): a curve `C_N / H` over `k` with the quotient map `π : C_N → C_N / H`.
The translations by `H` act on `(C_N)_Ω`; `π_Ω` is invariant under them, and every invariant
morphism from `C_N` over `k`, or from `(C_N)_Ω` over `Ω`, factors uniquely through `π`, resp.
`π_Ω`. Such a quotient exists when `H` is stable under `Aut(Ω/k)` (a goal, stated separately);
later steps take it as a parameter. -/
structure CoverQuotient (N : ℕ) (H : AddSubgroup (Torsion 𝒥 Ω N)) where
  /-- The quotient curve `C_N / H` over `k`. -/
  curve : SmoothProjCurve k
  /-- The quotient map `C_N → C_N / H`. -/
  π : cover 𝒥 z N ⟶ curve.toOver
  /-- `π_Ω` is invariant under the translations by `H`. -/
  invariant : ∀ t ∈ H,
    translateT 𝒥 z t ≫ (baseChangeOver k Ω).map π = (baseChangeOver k Ω).map π
  /-- Morphisms from `C_N` over `k` which are invariant under `H` after base change to `Ω`
  factor uniquely through `π`. -/
  desc : ∀ {V : Over (Spec (.of k))} (f : cover 𝒥 z N ⟶ V),
    (∀ t ∈ H, translateT 𝒥 z t ≫ (baseChangeOver k Ω).map f = (baseChangeOver k Ω).map f) →
      ∃! g : curve.toOver ⟶ V, π ≫ g = f
  /-- Morphisms from `(C_N)_Ω` over `Ω` which are invariant under `H` factor uniquely through
  `π_Ω`. -/
  descΩ : ∀ {V : Over (Spec (.of Ω))} (f : (baseChangeOver k Ω).obj (cover 𝒥 z N) ⟶ V),
    (∀ t ∈ H, translateT 𝒥 z t ≫ f = f) →
      ∃! g : curve.baseChange Ω ⟶ V, (baseChangeOver k Ω).map π ≫ g = f

namespace CoverQuotient

variable {z} {N : ℕ} {H : AddSubgroup (Torsion 𝒥 Ω N)} (q : CoverQuotient 𝒥 z Ω N H)

@[reassoc]
theorem invariant_comp {V : Over (Spec (.of k))} (g : q.curve.toOver ⟶ V) {t : Torsion 𝒥 Ω N}
    (ht : t ∈ H) :
    translateT 𝒥 z t ≫ (baseChangeOver k Ω).map (q.π ≫ g) = (baseChangeOver k Ω).map (q.π ≫ g) := by
  rw [Functor.map_comp, ← Category.assoc, q.invariant t ht]

theorem invariantΩ_comp {V : Over (Spec (.of Ω))} (g : q.curve.baseChange Ω ⟶ V)
    {t : Torsion 𝒥 Ω N} (ht : t ∈ H) :
    translateT 𝒥 z t ≫ (baseChangeOver k Ω).map q.π ≫ g = (baseChangeOver k Ω).map q.π ≫ g := by
  rw [← Category.assoc, q.invariant t ht]

/-- Morphisms out of `C_N / H` are determined by their composite with `π`. -/
theorem hom_ext {V : Over (Spec (.of k))} {g₁ g₂ : q.curve.toOver ⟶ V}
    (h : q.π ≫ g₁ = q.π ≫ g₂) : g₁ = g₂ :=
  (q.desc _ fun _ ↦ q.invariant_comp g₁).unique rfl h.symm

/-- Morphisms out of `(C_N / H)_Ω` are determined by their composite with `π_Ω`. -/
theorem homΩ_ext {V : Over (Spec (.of Ω))} {g₁ g₂ : q.curve.baseChange Ω ⟶ V}
    (h : (baseChangeOver k Ω).map q.π ≫ g₁ = (baseChangeOver k Ω).map q.π ≫ g₂) : g₁ = g₂ :=
  (q.descΩ _ fun _ ↦ q.invariantΩ_comp g₁).unique rfl h.symm

/-- The morphism `C_N / H → V` induced by an invariant morphism `C_N → V`. -/
def lift {V : Over (Spec (.of k))} (f : cover 𝒥 z N ⟶ V)
    (hf : ∀ t ∈ H, translateT 𝒥 z t ≫ (baseChangeOver k Ω).map f = (baseChangeOver k Ω).map f) :
    q.curve.toOver ⟶ V :=
  (q.desc f hf).exists.choose

@[reassoc (attr := simp)]
theorem π_lift {V : Over (Spec (.of k))} (f : cover 𝒥 z N ⟶ V)
    (hf : ∀ t ∈ H, translateT 𝒥 z t ≫ (baseChangeOver k Ω).map f = (baseChangeOver k Ω).map f) :
    q.π ≫ q.lift f hf = f :=
  (q.desc f hf).exists.choose_spec

/-- The morphism `(C_N / H)_Ω → V` induced by an invariant morphism `(C_N)_Ω → V`. -/
def liftΩ {V : Over (Spec (.of Ω))} (f : (baseChangeOver k Ω).obj (cover 𝒥 z N) ⟶ V)
    (hf : ∀ t ∈ H, translateT 𝒥 z t ≫ f = f) : q.curve.baseChange Ω ⟶ V :=
  (q.descΩ f hf).exists.choose

@[reassoc (attr := simp)]
theorem π_liftΩ {V : Over (Spec (.of Ω))} (f : (baseChangeOver k Ω).obj (cover 𝒥 z N) ⟶ V)
    (hf : ∀ t ∈ H, translateT 𝒥 z t ≫ f = f) :
    (baseChangeOver k Ω).map q.π ≫ q.liftΩ f hf = f :=
  (q.descΩ f hf).exists.choose_spec

/-- The projection `C_N / H → X_k`. -/
def toCurve : q.curve.toOver ⟶ X.baseChange k :=
  q.lift (LocalCover.toCurve 𝒥 z N) fun t _ ↦ translateT_toCurve z t

@[reassoc (attr := simp)]
theorem π_toCurve : q.π ≫ q.toCurve = LocalCover.toCurve 𝒥 z N :=
  q.π_lift _ _

/-- The base point of `C_N / H`, the image of the base point of `C_N` over `z`. -/
def basePoint : 𝟙_ (Over (Spec (.of k))) ⟶ q.curve.toOver :=
  LocalCover.basePoint 𝒥 z N ≫ q.π

theorem basePoint_toCurve : q.basePoint ≫ q.toCurve = z := by
  rw [basePoint, Category.assoc, π_toCurve]
  exact LocalCover.basePoint_toCurve 𝒥 z N

/-- The base point of `C_N / H` over `Ω`. -/
def basePointΩ : q.curve.Point Ω :=
  pointΩ Ω q.basePoint

/-! ### The deck action -/

/-- The translation by `t ∈ J[N](Ω)` on `(C_N / H)_Ω`: it descends since `J[N]` is commutative. -/
def deckHom (t : Torsion 𝒥 Ω N) : q.curve.baseChange Ω ⟶ q.curve.baseChange Ω :=
  q.liftΩ (translateT 𝒥 z t ≫ (baseChangeOver k Ω).map q.π) fun s hs ↦ by
    rw [translateT_comm_assoc, q.invariant s hs]

@[reassoc (attr := simp)]
theorem π_deckHom (t : Torsion 𝒥 Ω N) :
    (baseChangeOver k Ω).map q.π ≫ q.deckHom t = translateT 𝒥 z t ≫ (baseChangeOver k Ω).map q.π :=
  q.π_liftΩ _ _

theorem deckHom_zero : q.deckHom 0 = 𝟙 _ :=
  q.homΩ_ext (by rw [π_deckHom, translateT_zero, Category.id_comp, Category.comp_id])

theorem deckHom_add (s t : Torsion 𝒥 Ω N) : q.deckHom (s + t) = q.deckHom s ≫ q.deckHom t :=
  q.homΩ_ext (by rw [π_deckHom, π_deckHom_assoc, π_deckHom, ← translateT_add_assoc])

/-- The translations by `H` act trivially on `(C_N / H)_Ω`. -/
theorem deckHom_of_mem {t : Torsion 𝒥 Ω N} (ht : t ∈ H) : q.deckHom t = 𝟙 _ :=
  q.homΩ_ext (by rw [π_deckHom, q.invariant t ht, Category.comp_id])

/-- The translation by `t` as an automorphism of `(C_N / H)_Ω`. -/
@[simps]
def deckIso (t : Torsion 𝒥 Ω N) : q.curve.baseChange Ω ≅ q.curve.baseChange Ω where
  hom := q.deckHom t
  inv := q.deckHom (-t)
  hom_inv_id := by rw [← deckHom_add, add_neg_cancel, deckHom_zero]
  inv_hom_id := by rw [← deckHom_add, neg_add_cancel, deckHom_zero]

/-- **The deck action** of `J[N](Ω)` on `(C_N / H)_Ω`. -/
def deck : Multiplicative (Torsion 𝒥 Ω N) →* Aut (q.curve.baseChange Ω) where
  toFun t := q.deckIso t.toAdd
  map_one' := Iso.ext q.deckHom_zero
  map_mul' s t := Iso.ext (by
    change q.deckHom (s.toAdd + t.toAdd) = q.deckHom t.toAdd ≫ q.deckHom s.toAdd
    rw [add_comm, deckHom_add])

@[simp]
theorem deck_hom (t : Multiplicative (Torsion 𝒥 Ω N)) : (q.deck t).hom = q.deckHom t.toAdd :=
  rfl

theorem deck_eq_one_of_mem {t : Torsion 𝒥 Ω N} (ht : t ∈ H) :
    q.deck (Multiplicative.ofAdd t) = 1 :=
  Iso.ext (q.deckHom_of_mem ht)

/-! ### Maps between quotients -/

variable {N' d : ℕ} {H' : AddSubgroup (Torsion 𝒥 Ω N')} (q' : CoverQuotient 𝒥 z Ω N' H')

/-- **The map `C_N / H → C_{N'} / H'`** induced by `C_N → C_{N'}`, `(x, u) ↦ (x, d u)`, for
`N = N' d` and `d H ⊆ H'`. For `d = 1` it is the map between quotients of one cover by
`H ⊆ H'`. -/
def map (h : N = N' * d) (hH : H.map (torsionMap 𝒥 h) ≤ H') : q.curve.toOver ⟶ q'.curve.toOver :=
  q.lift (LocalCover.map 𝒥 z h ≫ q'.π) fun t ht ↦ by
    rw [Functor.map_comp, translateT_map_assoc, q'.invariant _ (hH ⟨t, ht, rfl⟩)]

@[reassoc (attr := simp)]
theorem π_map (h : N = N' * d) (hH : H.map (torsionMap 𝒥 h) ≤ H') :
    q.π ≫ q.map q' h hH = LocalCover.map 𝒥 z h ≫ q'.π :=
  q.π_lift _ _

@[reassoc (attr := simp)]
theorem map_toCurve (h : N = N' * d) (hH : H.map (torsionMap 𝒥 h) ≤ H') :
    q.map q' h hH ≫ q'.toCurve = q.toCurve :=
  q.hom_ext (by rw [π_map_assoc, π_toCurve, π_toCurve, LocalCover.map_toCurve])

/-- The maps between quotients carry the translation by `t` to the translation by `d t`. -/
@[reassoc]
theorem deckHom_map (h : N = N' * d) (hH : H.map (torsionMap 𝒥 h) ≤ H') (t : Torsion 𝒥 Ω N) :
    q.deckHom t ≫ (baseChangeOver k Ω).map (q.map q' h hH) =
      (baseChangeOver k Ω).map (q.map q' h hH) ≫ q'.deckHom (torsionMap 𝒥 h t) :=
  q.homΩ_ext (by
    rw [π_deckHom_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp, π_map, Functor.map_comp,
      translateT_map_assoc, Category.assoc, π_deckHom])

end CoverQuotient

end SectionConjecture.LocalCover
