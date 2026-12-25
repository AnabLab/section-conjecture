import SectionConjecture.PartI.BoundedDifferent
import SectionConjecture.PartI.QuotientPullback
import SectionConjecture.PartI.SplitNear.DiskExtension
import SectionConjecture.PartI.SplitLocalStatements
import SectionConjecture.PartI.SplitNear.EtaleTower
import SectionConjecture.PartI.SplitNear.EtaleLift
import SectionConjecture.Standard.MultiplicativeTate

/-!
# The disk lifted to `Z_n` (#1593)

Draft §4, `splitlocal.tex` l.22–33, l.50–63 and l.240–271: the steps of the proof of
`SplitLocal.exists_disk_lift` in `SplitNearDisk.lean`, which imports this file. There the disk is
`Spec R[1/p]` with `R = O_E[[w]]`. Here `R[1/p]` is a parameter `D`, with a map
`i : O_E[[w]] → D` that identifies `D` with `R[1/p]`: it is injective, it is `O_E → E → D` on
constants, and its image generates `D` over `E`. The evaluations at `w = 0` and `w = c` are
`E`-algebra maps `D → ℂ_p` that take `R` into `O_{ℂ_p}`.

* `yTransition`, `zToY`: the maps `Y_n → Y_b` and `Z_n → Y_n` of quotients of local covers;
* `isPullback_zToY` (l.50–63): `Z_n = C_b ×_{Y_b} Y_n`;
* `exists_goodEtaleTower` (l.22–33): `Y_n → Y_b` extends to an étale map `𝒴_n → 𝒴_b` of good
  models;
* `exists_powerSeries_extension` (l.240–264, l.271–277): in positive genus, a point of `Y_b` over
  `R[1/p]` extends to `Spec R → 𝒴_b`;
* `exists_disk_lift_of_etale` (l.266–271): such a disk lifts along an étale map of good models,
  through a given point at `w = c`;
* `exists_value_zero_of_etale` (l.266–269): the value at `w = 0` of the lifted disk is then
  defined over `K'_0`;
* `exists_disk_lift_of_powerSeries` (proved): `SplitLocal.exists_disk_lift` for any such `D`. In
  genus zero the Jacobian is a point (`AV.isIso_sch_hom_of_dimNat_eq_zero`), so the local covers
  and their quotients are all `X` and `ρ` is an isomorphism.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace SectionConjecture

/-! ### Genus zero -/

namespace AV

/-- **An abelian variety of dimension zero is a point**: its structure morphism is an isomorphism.
The underlying scheme is integral of dimension zero, so it has a single point, and the zero
section is a surjective closed immersion into a reduced scheme. -/
theorem isIso_sch_hom_of_dimNat_eq_zero {K : Type} [Field K] (A : SAV.AbVar K)
    (hA : A.dimNat = 0) : IsIso A.sch.hom := by
  have hdim : A.dim = 0 := by
    have ht := A.toTC.finrank_tangentSpace_eq_dim
    have hn : Module.finrank K A.toTC.TangentSpace = 0 := by
      simpa only [SAV.AbVar.dimNat, ← ht, WithBot.unbotD_natCast, ENat.toNat_natCast] using hA
    change A.toTC.dim = 0
    rw [← ht, hn, Nat.cast_zero]
  have hB : topologicalKrullDim A.sch.left ≤ 0 := hdim.le
  have : IsIntegral A.sch.left := A.toTC.isIntegral
  have hgen (x : A.sch.left) : IsGenericPoint x Set.univ := by
    let C : TopologicalSpace.IrreducibleCloseds A.sch.left :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    let U : TopologicalSpace.IrreducibleCloseds A.sch.left :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
    have hC : IsMax C := Order.krullDim_nonpos_iff_forall_isMax.mp hB C
    exact (Set.subset_univ _).antisymm (hC (show C ≤ U from Set.subset_univ _))
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hs := A.toTC.zeroSection_comp_toOver_hom
  have : IsClosedImmersion A.toTC.zeroSection := isClosedImmersion_of_comp_eq_id _ _ hs
  have : Surjective A.toTC.zeroSection :=
    ⟨fun x ↦ ⟨IsLocalRing.closedPoint K, (hgen _).eq (hgen x)⟩⟩
  have : IsIso A.toTC.zeroSection := isIso_of_isClosedImmersion_of_surjective _
  have : IsIso (A.toTC.zeroSection ≫ A.sch.hom) := by
    rw [show A.toTC.zeroSection ≫ A.sch.hom = 𝟙 _ from hs]
    infer_instance
  exact IsIso.of_isIso_comp_left A.toTC.zeroSection A.sch.hom

end AV

namespace LocalCover

variable {k : Type} [Field k] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- In genus zero, any two morphisms to the Jacobian over `k` agree. -/
theorem hom_ext_jac_of_dimNat_eq_zero (h0 : (ofTC 𝒥.J).dimNat = 0) {Y : Over (Spec (.of k))}
    (f g : Y ⟶ (jac 𝒥 k).toOver) : f = g := by
  have : IsIso (ofTC 𝒥.J).sch.hom := AV.isIso_sch_hom_of_dimNat_eq_zero _ h0
  have : IsIso (jacSelfIso 𝒥).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (jacSelfIso 𝒥).hom))
  have : IsIso (jac 𝒥 k).toOver.hom := by
    rw [← Over.w (jacSelfIso 𝒥).hom]
    infer_instance
  ext
  rw [← cancel_mono (jac 𝒥 k).toOver.hom, Over.w f, Over.w g]

/-- **In genus zero the maps between local covers are isomorphisms**: the covers are all `X`. -/
theorem isIso_map_of_dimNat_eq_zero (h0 : (ofTC 𝒥.J).dimNat = 0) {N N' d : ℕ}
    (h : N = N' * d) : IsIso (map 𝒥 z h) := by
  have hJ : ∀ {Y : Over (Spec (.of k))} (f g : Y ⟶ (jac 𝒥 k).toOver), f = g :=
    fun f g ↦ hom_ext_jac_of_dimNat_eq_zero 𝒥 h0 f g
  let g : cover 𝒥 z N' ⟶ cover 𝒥 z N :=
    pullback.lift (toCurve 𝒥 z N') (toJac 𝒥 z N') (hJ _ _)
  have hg : g ≫ toCurve 𝒥 z N = toCurve 𝒥 z N' := pullback.lift_fst _ _ _
  refine ⟨g, hom_ext 𝒥 z ?_ (hJ _ _), hom_ext 𝒥 z ?_ (hJ _ _)⟩
  · rw [Category.assoc, hg, map_toCurve, Category.id_comp]
  · rw [Category.assoc, map_toCurve, hg, Category.id_comp]

/-- The quotient map of a local cover by a group of translations is an isomorphism when the
torsion points are trivial. -/
theorem CoverQuotient.isIso_π_of_subsingleton {Ω : Type} [Field Ω] [Algebra k Ω] {N : ℕ}
    {H : AddSubgroup (Torsion 𝒥 Ω N)} (q : CoverQuotient 𝒥 z Ω N H)
    [Subsingleton (Torsion 𝒥 Ω N)] : IsIso q.π := by
  have hf : ∀ t ∈ H, translateT 𝒥 z t ≫ (baseChangeOver k Ω).map (𝟙 (cover 𝒥 z N)) =
      (baseChangeOver k Ω).map (𝟙 (cover 𝒥 z N)) := fun t _ ↦ by
    rw [Subsingleton.elim t 0, translateT_zero, Category.id_comp]
  refine ⟨q.lift (𝟙 _) hf, q.π_lift _ hf, q.hom_ext ?_⟩
  rw [q.π_lift_assoc, Category.id_comp, Category.comp_id]

end LocalCover

namespace SplitLocal

open LocalCover CpExt

/-! ### The maps `Z_n → Y_n → Y_b` -/

section Maps

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O} {Ω : Type} [Field Ω] [Algebra k Ω]
  {V : ValuationSubring Ω} {hV : V.comap (algebraMap k Ω) = O} {p : ℕ} [Fact p.Prime]

/-- `p^n T` maps to zero in `T/p^nT`. -/
private theorem proj_pow_smul_self {A : Type} [AddCommGroup A] (n : ℕ)
    (y : TauCeti.TateModule p A) : TauCeti.TateModule.proj n ((p : ℤ_[p]) ^ n • y) = 0 := by
  rw [TauCeti.TateModule.proj_smul, map_pow, map_natCast, ← Nat.cast_pow,
    ZMod.natCast_self, zero_smul]

/-- **`Y_n → Y_b`** (splitlocal.tex l.24–27): the map of quotients induced by `C_n → C_b`,
`(x, u) ↦ (x, [p^{n-b}] u)`, which takes the image of `L` in `J[p^n]` to its image in `J[p^b]`. -/
def yTransition {b n : ℕ} (hbn : b ≤ n) (qYn : YQuotient 𝒥 z 𝒢 Ω hV p n)
    (qYb : YQuotient 𝒥 z 𝒢 Ω hV p b) : qYn.curve.toOver ⟶ qYb.curve.toOver :=
  qYn.map qYb (pow_mul_pow_sub p hbn).symm (by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, Subtype.ext ?_⟩
    rw [coe_torsionMap]
    exact TauCeti.TateModule.coe_proj_eq_pow_sub_nsmul t hbn)

/-- `C_n → Y_n → Y_b` is `C_n → C_b → Y_b`. -/
@[reassoc (attr := simp)]
theorem π_yTransition {b n : ℕ} (hbn : b ≤ n) (qYn : YQuotient 𝒥 z 𝒢 Ω hV p n)
    (qYb : YQuotient 𝒥 z 𝒢 Ω hV p b) :
    qYn.π ≫ yTransition hbn qYn qYb = map 𝒥 z (pow_mul_pow_sub p hbn).symm ≫ qYb.π :=
  CoverQuotient.π_map _ _ _ _

/-- **`Z_n → Y_n`** (splitlocal.tex l.55–63): the map of quotients of `C_n` induced by
`p^b L + p^n T ⊆ L + p^n T`. -/
def zToY {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (qYn : YQuotient 𝒥 z 𝒢 Ω hV p n) :
    qZ.curve.toOver ⟶ qYn.curve.toOver :=
  qZ.map qYn (mul_one _).symm (by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y, hyL, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    refine ⟨(p : ℤ_[p]) ^ b • y, Submodule.smul_mem _ _ hyL, Subtype.ext ?_⟩
    have hw : torsionPoint 𝒥 p n ((p : ℤ_[p]) ^ n • w) = 0 := proj_pow_smul_self n w
    rw [coe_torsionMap, one_smul, map_add, hw, add_zero])

/-- `C_n → Z_n → Y_n` is the quotient map `C_n → Y_n`. -/
@[reassoc (attr := simp)]
theorem π_zToY {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (qYn : YQuotient 𝒥 z 𝒢 Ω hV p n) :
    qZ.π ≫ zToY qZ qYn = qYn.π := by
  rw [zToY, CoverQuotient.π_map, LocalCover.map_one, Category.id_comp]

end Maps

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-! ### The steps -/

section Tower

variable {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- **`Z_n = C_b ×_{Y_b} Y_n`** (splitlocal.tex l.50–63): the square of `ρ : Z_n → C_b`,
`Z_n → Y_n`, `Y_n → Y_b` and `π_b : C_b → Y_b` is a pullback.

Proof: as quotients of `C_n` by subgroups of `J[p^n] = T/p^nT`, `C_b = C_n/p^bT`,
`Y_n = C_n/(L + p^nT)`, `Y_b = C_n/(L + p^bT)` and `Z_n = C_n/(p^bL + p^nT)`. Since `T/L = U` is
torsion free, `p^bT ∩ (L + p^nT) = p^bL + p^nT`; this is the draft's
`T_{b,n} ≃ T_b ×_{U/p^bU} U/p^nU`. For subgroups `H₁, H₂` of the abelian deck group, the map from
`C_n/(H₁ ∩ H₂)` to the fibre product of `C_n/H₁` and `C_n/H₂` over `C_n/(H₁ + H₂)` is a map of
finite étale covers of `C_n/(H₁ + H₂)` that is bijective on geometric fibres, hence an
isomorphism. The comparison map is defined over `k`, and it is an isomorphism after base change to
`ℂ_p`.

Proof: from `isPullback_of_coverQuotient` and `mem_subgroupOf_levelSubmodule`. -/
theorem isPullback_zToY (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {b n : ℕ} (hbn : b ≤ n) (qZ : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n)
    (ρ : qZ.curve.toOver ⟶ cover 𝒥 z (p ^ b))
    (hρ : qZ.π ≫ ρ = map 𝒥 z (pow_mul_pow_sub p hbn).symm)
    (qYb : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b)
    (qYn : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n) :
    IsPullback (zToY qZ qYn) ρ (yTransition hbn qYn qYb) qYb.π := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hL : ∀ (m : ℕ) (σ : ℂ_[p] ≃ₐ[k] ℂ_[p]),
      (subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) m).map
        (torsionGalois 𝒥 σ (p ^ m)) ≤
          subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) m := by
    rintro m σ _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨galoisTate 𝒥 p σ t,
      𝒢.jac.map_mem_connectedTate_padic p (comap_padicComplexInt p) σ ht,
      torsionPoint_galoisTate σ t⟩
  exact isPullback_of_coverQuotient (pow_pos hp n) (pow_mul_pow_sub p hbn).symm (hL n) (hL b)
    (fun _ ht h0 ↦ mem_subgroupOf_levelSubmodule hbn ht h0) (map_torsionMap_subgroupOf hbn _).ge
    qZ qYn qYb (π_zToY qZ qYn) hρ (π_yTransition hbn qYn qYb)

/-- **The good étale tower** (splitlocal.tex l.22–33): `Y_b` and `Y_n` have good models `𝒴_b`,
`𝒴_n` over `O_k` with an étale morphism `𝒴_n → 𝒴_b` whose generic fibre is `Y_n → Y_b`.

Proof in the draft: pushing out the finite flat division torsor `𝒞_n → 𝒳` (the pullback of
`[p^n]` on `𝒜` along `𝒳 → 𝒜`) by the finite étale quotient of `𝒜[p^n]` gives a finite étale cover
`𝒴_n → 𝒳` with generic fibre `Y_n → X`, since the `ℂ_p`-points of the connected part are the
image of `L`. It is smooth and proper over `O_k`, and its special fibre is geometrically connected
since its generic fibre is. Multiplication by `p^{n-b}` on the étale quotients gives `𝒴_n → 𝒴_b`,
a morphism of finite étale `𝒳`-schemes, hence étale.

Proof: from `exists_goodEtaleTower_of_comp_eq` (`SplitNear/EtaleTower.lean`) and `π_yTransition`. -/
theorem exists_goodEtaleTower (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {b n : ℕ} (hbn : b ≤ n) (qYb : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b)
    (qYn : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n) :
    ∃ (𝒴b : qYb.curve.GoodModel (placeSubring p (algebraMap k ℂ_[p])))
      (𝒴n : qYn.curve.GoodModel (placeSubring p (algebraMap k ℂ_[p])))
      (τ : 𝒴n.sch ⟶ 𝒴b.sch), Etale τ.left ∧
        𝒴n.generic.inv ≫ (genericFibre _).map τ ≫ 𝒴b.generic.hom = yTransition hbn qYn qYb := by
  exact exists_goodEtaleTower_of_comp_eq p 𝒥 z 𝒢 hbn qYb qYn _ (π_yTransition hbn qYn qYb)

omit [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
open MonoidalCategory in
/-- **The quotient curve has positive genus** (draft §4, splitlocal.tex l.23–30 and
l.118–123). Its projection to the original curve is surjective, and the composite with the
Abel–Jacobi embedding factors through its Jacobian. -/
theorem jacobian_dim_pos_of_quotient (hg : 0 < (ofTC 𝒥.J).dimNat)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) {b : ℕ}
    (qYb : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b)
    (𝒥Y : qYb.curve.AbelJacobiSystem) : 0 < 𝒥Y.J.dim := by
  by_contra! hY
  have hY₀ : (ofTC 𝒥Y.J).dimNat = 0 := by
    have hdim := 𝒥Y.J.finrank_tangentSpace_eq_dim
    have hn : Module.finrank k 𝒥Y.J.TangentSpace = 0 := by
      have h : (Module.finrank k 𝒥Y.J.TangentSpace : WithBot ℕ∞) ≤ 0 := hdim ▸ hY
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    change (𝒥Y.J.dim.unbotD 0).toNat = 0
    rw [← hdim, WithBot.unbotD_natCast, ENat.toNat_natCast, hn]
  have hg' : 0 < 𝒥.J.dim := by
    rw [← 𝒥.J.finrank_tangentSpace_eq_dim]
    have hn : 0 < Module.finrank k 𝒥.J.TangentSpace := by
      change 0 < (𝒥.J.dim.unbotD 0).toNat at hg
      rwa [← 𝒥.J.finrank_tangentSpace_eq_dim, WithBot.unbotD_natCast, ENat.toNat_natCast] at hg
    exact_mod_cast hn
  let e := curveSelfIso (X := qYb.curve)
  let π := e.hom ≫ qYb.toCurve
  let y : qYb.curve.Point k := qYb.basePoint ≫ e.inv
  have hy : y ≫ π = z := by
    simp [y, π, qYb.basePoint_toCurve]
  have hf := 𝒥Y.abelJacobi_pushforwardAt 𝒥 k π y
  let t := CartesianMonoidalCategory.toUnit (qYb.curve.baseChange k)
  have hc : 𝒥Y.abelJacobi k y = t ≫ η[(jac 𝒥Y k).toOver] :=
    hom_ext_jac_of_dimNat_eq_zero 𝒥Y hY₀ _ _
  rw [hc, Category.assoc, IsMonHom.one_hom, hy] at hf
  have : IsClosedImmersion (abelEmbedding 𝒥 z).left :=
    Standard.isClosedImmersion_abelJacobi 𝒥.toJacobianData hg' k z
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have hs : Surjective (qYb.π.left ≫ qYb.toCurve.left) := by
    rw [← Over.comp_left, qYb.π_toCurve]
    exact surjective_toCurve 𝒥 z (pow_pos (Fact.out : p.Prime).pos _)
  have hs₁ : Surjective qYb.toCurve.left := Surjective.of_comp qYb.π.left _
  have hsπ : Surjective π.left := by
    have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
    change Surjective (e.hom.left ≫ qYb.toCurve.left)
    infer_instance
  have hπ : π.left = t.left ≫ z.left := by
    apply (cancel_mono (abelEmbedding 𝒥 z).left).mp
    have hz := congrArg (fun f ↦ f.left) (basePoint_abelEmbedding 𝒥 z)
    rw [Over.comp_left] at hz
    rw [Category.assoc, hz]
    exact (congrArg (fun f ↦ f.left) hf).symm
  have : Surjective (t.left ≫ z.left) := hπ ▸ hsπ
  have : Surjective z.left := Surjective.of_comp t.left z.left
  have : Subsingleton (𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : Subsingleton (X.baseChange k).left := z.left.surjective.subsingleton
  have hd := topologicalKrullDim_zero_of_discreteTopology (X.baseChange k).left
  change topologicalKrullDim (X.baseChangeModel k).toOver.left ≤ 0 at hd
  rw [(X.baseChangeModel k).dim_eq_one] at hd
  exact (not_le_of_gt zero_lt_one) hd

/-- **The disk in `Y_b` extends over `R`** (splitlocal.tex l.240–264, with the argument of
l.271–277 and l.118–123). Let `E/k` be finite, `R = O_E[[w]]`, and let `D = R[1/p]`: an
`E`-algebra with an injective map `i : R → D`, which is `O_E → E → D` on constants and whose image
generates `D` over `E`. If `X` has positive genus, every point `y ∈ Y_b(D)` extends to
`Spec R → 𝒴_b`, for a good model `𝒴_b` of `Y_b` over `O_k`.

Proof: in the draft the disk is an `R`-point of the division model by construction, and its image
in `𝒴_b` is the extension (l.254, l.263). In general, `y` extends over the generic point of the
special fibre of `Spec R` by the valuative criterion, hence outside the closed point. Resolve the
rational map by point blowups (Stacks, Tag 0C5H). The exceptional curves are rational, and the
special fibre of `𝒴_b` is a smooth proper curve of the genus of `Y_b`, which is at least that of
`X` since `Y_b → X` is finite étale. So they have constant image, and the graph closure over the
normal surface `Spec R` is finite birational, hence trivial (l.273–277). In genus zero the
statement fails: the point `[p : w]` of `ℙ¹` does not extend.

Here we apply the regular local extension theorem on the good model of the Jacobian of `Y_b`.
The closed Abel embedding makes the extended map factor through the given model of `Y_b`. -/
theorem exists_powerSeries_extension (hg : 0 < (ofTC 𝒥.J).dimNat)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) {b : ℕ}
    (qYb : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b)
    (𝒴b : qYb.curve.GoodModel (placeSubring p (algebraMap k ℂ_[p])))
    (E : IntermediateField k ℂ_[p]) (hE : FiniteDimensional k E)
    {D : Type} [CommRing D] [Algebra E D] [Algebra k D] [IsScalarTower k E D]
    (i : PowerSeries (intSubring p E) →+* D) (hi : Function.Injective i)
    (hiC : ∀ a, i (PowerSeries.C a) = algebraMap E D a)
    (hgen : Algebra.adjoin E (Set.range i) = ⊤) (y : SAV.spec k D ⟶ qYb.curve.toOver) :
    ∃ δ : Spec (.of (PowerSeries (intSubring p E))) ⟶ 𝒴b.sch.left,
      Spec.map (CommRingCat.ofHom i) ≫ δ = y.left ≫ 𝒴b.generic.inv.left ≫ pullback.fst _ _ := by
  obtain ⟨𝒥Y⟩ := SmoothProjCurve.exists_abelJacobiSystem qYb.curve
  have hY := jacobian_dim_pos_of_quotient p 𝒥 z hg 𝒢 qYb 𝒥Y
  let zY : qYb.curve.Point k := qYb.basePoint ≫ (curveSelfIso (X := qYb.curve)).inv
  obtain ⟨g, hgi, he⟩ := exists_fraction_embedding (E := E) i hi hiC hgen
  exact exists_extension_of_positive_genus p 𝒥Y zY hY 𝒴b E hE i hi hiC g hgi he y

end Tower

section Lift

variable {Y Y' : SmoothProjCurve k} (𝒴 : Y.GoodModel (placeSubring p (algebraMap k ℂ_[p])))
  (𝒴' : Y'.GoodModel (placeSubring p (algebraMap k ℂ_[p]))) (τ : 𝒴.sch ⟶ 𝒴'.sch)
  {D : Type} [CommRing D]

/-- **The disk lifts along an étale map of good models, through `P`** (splitlocal.tex
l.266–271). Let `τ : 𝒴 → 𝒴'` be an étale morphism of good models over `O_k`, with generic fibre
`f : Y → Y'`. Let `E/k` be finite, `i : R = O_E[[w]] → D` a map to an `E`-algebra which is
`O_E → E → D` on constants, and `e₁ : D → ℂ_p` the evaluation at `w = c`, `‖c‖ < 1`: it maps `R`
into `O_{ℂ_p}`.
Let `y ∈ Y'(D)` extend to `δ : Spec R → 𝒴'`, and `P ∈ Y(K')`, `K' ⊆ E`, with `f(P) = y(c)`. Then
`y` lifts to `y' ∈ Y(D)` that extends to `Spec R → 𝒴` and has value `P` at `w = c`.

Proof in the draft: `P` extends to an `O_{K'}`-point of the proper `𝒴`. Its image in `𝒴'` is the
value of `δ` at `w = c`, so its reduction `r` lies over the closed point of `δ`, since `e₁` is
local on `R`. The complete local ring `R` is henselian with residue field `κ_E ⊇ κ_{K'}`, so `δ`
lifts along the étale `τ` to `δ' : Spec R → 𝒴` with closed point `r`; put `y' = δ'|_{Spec D}`. The
value of `δ'` at `w = c` and the extension of `P` are `O_{ℂ_p}`-points of `𝒴` over the same point
of `𝒴'`, with the same reduction `r`. They agree since `τ` is unramified.

Proof: from `exists_powerSeries_lift_of_etale` (`SplitNear/EtaleLift.lean`). -/
theorem exists_disk_lift_of_etale [Etale τ.left] (E : IntermediateField k ℂ_[p])
    (hE : FiniteDimensional k E) [Algebra E D] [Algebra k D] [IsScalarTower k E D]
    (i : PowerSeries (intSubring p E) →+* D) (hiC : ∀ a, i (PowerSeries.C a) = algebraMap E D a)
    {c : ℂ_[p]} (hc : ‖c‖ < 1) (e₁ : D →ₐ[E] ℂ_[p]) (he₁ : e₁ (i PowerSeries.X) = c)
    (he₁' : ∀ r, ‖e₁ (i r)‖ ≤ 1) (y : SAV.spec k D ⟶ Y'.toOver)
    (δ : Spec (.of (PowerSeries (intSubring p E))) ⟶ 𝒴'.sch.left)
    (hδ : Spec.map (CommRingCat.ofHom i) ≫ δ = y.left ≫ 𝒴'.generic.inv.left ≫ pullback.fst _ _)
    (K' : IntermediateField k ℂ_[p]) (hKE : K' ≤ E) (P : SAV.spec k K' ⟶ Y.toOver)
    (hP : SAV.specMap (e₁.restrictScalars k) ≫ y =
      SAV.specMap K'.val ≫ P ≫ 𝒴.generic.inv ≫ (genericFibre _).map τ ≫ 𝒴'.generic.hom) :
    ∃ (y' : SAV.spec k D ⟶ Y.toOver) (δ' : Spec (.of (PowerSeries (intSubring p E))) ⟶ 𝒴.sch.left),
      Spec.map (CommRingCat.ofHom i) ≫ δ' = y'.left ≫ 𝒴.generic.inv.left ≫ pullback.fst _ _ ∧
      y' ≫ 𝒴.generic.inv ≫ (genericFibre _).map τ ≫ 𝒴'.generic.hom = y ∧
      SAV.specMap (e₁.restrictScalars k) ≫ y' = SAV.specMap K'.val ≫ P := by
  -- `P` over `E` extends to `a : Spec O_E → 𝒴`
  have hPE : (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hKE).toRingHom) ≫
      𝒴.toModel P) ≫ 𝒴.sch.hom = Spec.map (CommRingCat.ofHom
        ((algebraMap k E).comp (algebraMap (placeSubring p (algebraMap k ℂ_[p])) k))) := by
    rw [Category.assoc, 𝒴.toModel_comp_hom, specMap_ofHom_comp]
    rfl
  obtain ⟨a, -, ha⟩ := exists_lift_of_valuationSubring 𝒴.sch (comap_intSubring p E) _ hPE
  -- the evaluation `ε : R → O_{ℂ_p}` at `w = c`
  set ε := evalInt p i e₁ he₁'
  have hε := residue_evalInt p i hiC e₁ he₁' (by rw [he₁]; exact hc)
  have hιE : (algebraMap (PadicComplexInt p) ℂ_[p]).comp
      (LocalCover.intSubringToPadicComplexInt p E) =
        E.val.toRingHom.comp (algebraMap (intSubring p E) E) := rfl
  -- the values of `δ` and of `τ ∘ a` over `O_{ℂ_p}` agree
  have hval : Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) ℂ_[p])) ≫
      Spec.map (CommRingCat.ofHom ε) = Spec.map (CommRingCat.ofHom e₁.toRingHom) ≫
        Spec.map (CommRingCat.ofHom i) :=
    specMap_ofHom_comp_eq (algebraMap_comp_evalInt p i e₁ he₁')
  have h : Spec.map (CommRingCat.ofHom ε) ≫ δ =
      Spec.map (CommRingCat.ofHom (LocalCover.intSubringToPadicComplexInt p E)) ≫ a ≫ τ.left := by
    apply hom_ext_of_valuationSubring 𝒴'.sch.hom (PadicComplexInt p)
    rw [reassoc_of% hval, hδ, specMap_ofHom_comp_eq_assoc hιE, reassoc_of% ha,
      specMap_ofHom_comp_assoc]
    change 𝒴'.toModel (SAV.specMap (e₁.restrictScalars k) ≫ y) =
      𝒴.toModel (SAV.specMap K'.val ≫ P) ≫ τ.left
    rw [hP, 𝒴'.toModel_specMap, SmoothProjCurve.GoodModel.toModel_map, 𝒴.toModel_specMap,
      Category.assoc]
  -- the lift of the disk
  obtain ⟨δ', hδ'τ, hδ'ε⟩ := exists_powerSeries_lift_of_etale p τ.left E hE ε hε δ a h
  have hg : (Spec.map (CommRingCat.ofHom i) ≫ δ') ≫ 𝒴.sch.hom = Spec.map (CommRingCat.ofHom
      ((algebraMap k D).comp (algebraMap (placeSubring p (algebraMap k ℂ_[p])) k))) := by
    rw [Category.assoc, ← Over.w τ, reassoc_of% hδ'τ, reassoc_of% hδ]
    exact 𝒴'.toModel_comp_hom y
  obtain ⟨y', hy'⟩ := 𝒴.exists_toModel_eq _ hg
  refine ⟨y', δ', hy'.symm, 𝒴'.toModel_injective ?_, 𝒴.toModel_injective ?_⟩
  · rw [SmoothProjCurve.GoodModel.toModel_map, hy', Category.assoc, hδ'τ]
    exact hδ
  · rw [𝒴.toModel_specMap, 𝒴.toModel_specMap, hy']
    change Spec.map (CommRingCat.ofHom e₁.toRingHom) ≫ Spec.map (CommRingCat.ofHom i) ≫ δ' = _
    rw [← reassoc_of% hval, hδ'ε, specMap_ofHom_comp_eq_assoc hιE, ha, specMap_ofHom_comp_assoc]
    rfl

/-- **The value at `w = 0` is defined over `K'_0`** (splitlocal.tex l.266–269; `K'_0` is the
maximal unramified subextension of `K'/k`, l.217). Let `τ : 𝒴 → 𝒴'` be an étale morphism of good
models over `O_k` with generic fibre `f : Y → Y'`, `i : R = O_E[[w]] → D` as in
`exists_disk_lift_of_etale`, and `e₀, e₁ : D → ℂ_p` the evaluations at `w = 0` and `w = c`,
`‖c‖ < 1`. Let `y' ∈ Y(D)` extend to `Spec R → 𝒴`, with `y'(c) = P ∈ Y(K')` for a finite `K'/k`,
and `f(y'(0)) = q ∈ Y'(K'_0)`. Then `y'(0)` is a point `Q ∈ Y(K'_0)`, and `f(Q) = q`.

Proof in the draft: the closed point of the extension of `y'` is the reduction `r` of `P`, since
`e₀` and `e₁` agree on `R` modulo the maximal ideal of `O_{ℂ_p}`. It is defined over
`κ_{K'} = κ_{K'_0}` and lies over the reduction of `q`. By étaleness of `τ`, the `O_{K'_0}`-point of
`𝒴'` extending `q` has a unique lift to `𝒴` with reduction `r`, over the henselian `O_{K'_0}`;
its generic point is `Q`. The values at `w = 0` of the two extensions are `O_{ℂ_p}`-points of `𝒴`
over the same point of `𝒴'`, with the same reduction `r`, so they agree since `τ` is unramified.

Proof: from `exists_lift_of_etale_of_residue` and
`CpExt.range_residueFieldToCp_subset_maxUnramified` (`SplitNear/EtaleLift.lean`). -/
theorem exists_value_zero_of_etale [Etale τ.left] (E : IntermediateField k ℂ_[p])
    [Algebra E D] [Algebra k D] [IsScalarTower k E D]
    (i : PowerSeries (intSubring p E) →+* D) (hiC : ∀ a, i (PowerSeries.C a) = algebraMap E D a)
    {c : ℂ_[p]} (hc : ‖c‖ < 1) (e₀ e₁ : D →ₐ[E] ℂ_[p]) (he₀ : e₀ (i PowerSeries.X) = 0)
    (he₀' : ∀ r, ‖e₀ (i r)‖ ≤ 1) (he₁ : e₁ (i PowerSeries.X) = c) (he₁' : ∀ r, ‖e₁ (i r)‖ ≤ 1)
    (y' : SAV.spec k D ⟶ Y.toOver) (δ' : Spec (.of (PowerSeries (intSubring p E))) ⟶ 𝒴.sch.left)
    (hδ' : Spec.map (CommRingCat.ofHom i) ≫ δ' = y'.left ≫ 𝒴.generic.inv.left ≫ pullback.fst _ _)
    (K' : IntermediateField k ℂ_[p]) (hK' : FiniteDimensional k K') (P : SAV.spec k K' ⟶ Y.toOver)
    (hP : SAV.specMap (e₁.restrictScalars k) ≫ y' = SAV.specMap K'.val ≫ P)
    (q : SAV.spec k (maxUnramified p k K') ⟶ Y'.toOver)
    (hq : SAV.specMap (e₀.restrictScalars k) ≫ y' ≫ 𝒴.generic.inv ≫ (genericFibre _).map τ ≫
      𝒴'.generic.hom = SAV.specMap (maxUnramified p k K').val ≫ q) :
    ∃ Q : SAV.spec k (maxUnramified p k K') ⟶ Y.toOver,
      Q ≫ 𝒴.generic.inv ≫ (genericFibre _).map τ ≫ 𝒴'.generic.hom = q ∧
      SAV.specMap (e₀.restrictScalars k) ≫ y' = SAV.specMap (maxUnramified p k K').val ≫ Q := by
  have hle : maxUnramified p k K' ≤ K' :=
    IntermediateField.adjoin_le_iff.mpr Set.inter_subset_left
  have hK₀ : FiniteDimensional k (maxUnramified p k K') :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      fun x y h => by ext; exact congrArg (fun w : K' => (w : ℂ_[p])) h
  -- `P` extends to `a : Spec O_{K'} → 𝒴`, and `q` to `qt : Spec O_{K'_0} → 𝒴'`
  obtain ⟨a, -, ha⟩ :=
    exists_lift_of_valuationSubring 𝒴.sch (comap_intSubring p K') _ (𝒴.toModel_comp_hom P)
  obtain ⟨qt, hqt, hqt'⟩ := exists_lift_of_valuationSubring 𝒴'.sch
    (comap_intSubring p (maxUnramified p k K')) _ (𝒴'.toModel_comp_hom q)
  -- the evaluations `ε₀, ε₁ : R → O_{ℂ_p}` at `w = 0` and `w = c`
  set ε₀ := evalInt p i e₀ he₀'
  set ε₁ := evalInt p i e₁ he₁'
  have hε₀ := residue_evalInt p i hiC e₀ he₀' (by rw [he₀, norm_zero]; exact one_pos)
  have hε₁ := residue_evalInt p i hiC e₁ he₁' (by rw [he₁]; exact hc)
  have hval₀ : Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) ℂ_[p])) ≫
      Spec.map (CommRingCat.ofHom ε₀) = Spec.map (CommRingCat.ofHom e₀.toRingHom) ≫
        Spec.map (CommRingCat.ofHom i) :=
    specMap_ofHom_comp_eq (algebraMap_comp_evalInt p i e₀ he₀')
  have hval₁ : Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) ℂ_[p])) ≫
      Spec.map (CommRingCat.ofHom ε₁) = Spec.map (CommRingCat.ofHom e₁.toRingHom) ≫
        Spec.map (CommRingCat.ofHom i) :=
    specMap_ofHom_comp_eq (algebraMap_comp_evalInt p i e₁ he₁')
  have hι' : (algebraMap (PadicComplexInt p) ℂ_[p]).comp
      (LocalCover.intSubringToPadicComplexInt p K') =
        K'.val.toRingHom.comp (algebraMap (intSubring p K') K') := rfl
  have hι₀ : (algebraMap (PadicComplexInt p) ℂ_[p]).comp
      (LocalCover.intSubringToPadicComplexInt p (maxUnramified p k K')) =
        (maxUnramified p k K').val.toRingHom.comp
          (algebraMap (intSubring p (maxUnramified p k K')) (maxUnramified p k K')) := rfl
  have hδ'' : Spec.map (CommRingCat.ofHom i) ≫ δ' = 𝒴.toModel y' := hδ'
  -- `y'(c) = P` over `O_{ℂ_p}`
  have h1 : Spec.map (CommRingCat.ofHom ε₁) ≫ δ' =
      Spec.map (CommRingCat.ofHom (LocalCover.intSubringToPadicComplexInt p K')) ≫ a := by
    apply hom_ext_of_valuationSubring 𝒴.sch.hom (PadicComplexInt p)
    rw [reassoc_of% hval₁, hδ'', specMap_ofHom_comp_eq_assoc hι', ha]
    change 𝒴.toModel (SAV.specMap (e₁.restrictScalars k) ≫ y') =
      𝒴.toModel (SAV.specMap K'.val ≫ P)
    rw [hP]
  -- `f(y'(0)) = q` over `O_{ℂ_p}`
  have h0 : (Spec.map (CommRingCat.ofHom ε₀) ≫ δ') ≫ τ.left =
      Spec.map (CommRingCat.ofHom
        (LocalCover.intSubringToPadicComplexInt p (maxUnramified p k K'))) ≫ qt := by
    rw [Category.assoc]
    apply hom_ext_of_valuationSubring 𝒴'.sch.hom (PadicComplexInt p)
    rw [reassoc_of% hval₀, reassoc_of% hδ'', ← SmoothProjCurve.GoodModel.toModel_map,
      specMap_ofHom_comp_eq_assoc hι₀, hqt']
    change 𝒴'.toModel (SAV.specMap (e₀.restrictScalars k) ≫ y' ≫ 𝒴.generic.inv ≫
      (genericFibre _).map τ ≫ 𝒴'.generic.hom) =
        𝒴'.toModel (SAV.specMap (maxUnramified p k K').val ≫ q)
    rw [hq]
  -- `y'(0)` and `y'(c)` have the same reduction
  have hred : Spec.map (CommRingCat.ofHom (IsLocalRing.residue _)) ≫
      Spec.map (CommRingCat.ofHom ε₀) ≫ δ' = Spec.map (CommRingCat.ofHom (IsLocalRing.residue _)) ≫
        Spec.map (CommRingCat.ofHom (LocalCover.intSubringToPadicComplexInt p K')) ≫ a := by
    rw [← h1, specMap_ofHom_comp_eq_assoc (RingHom.ext fun r => (hε₀ r).trans (hε₁ r).symm :
      (IsLocalRing.residue (PadicComplexInt p)).comp ε₀ =
        (IsLocalRing.residue (PadicComplexInt p)).comp ε₁)]
  -- the lift over `O_{K'_0}` and its generic point `Q`
  obtain ⟨Qt, hQtτ, hQt⟩ := exists_lift_of_etale_of_residue p τ.left hK₀
    (range_residueFieldToCp_subset_maxUnramified p K' hK') _ a hred qt h0
  have hgQ : (Spec.map (CommRingCat.ofHom
      (algebraMap (intSubring p (maxUnramified p k K')) (maxUnramified p k K'))) ≫ Qt) ≫
        𝒴.sch.hom = Spec.map (CommRingCat.ofHom ((algebraMap k (maxUnramified p k K')).comp
          (algebraMap (placeSubring p (algebraMap k ℂ_[p])) k))) := by
    rw [Category.assoc, ← Over.w τ, reassoc_of% hQtτ, hqt, specMap_ofHom_comp,
      algebraMap_comp_integralMap]
  obtain ⟨Q, hQ⟩ := 𝒴.exists_toModel_eq _ hgQ
  refine ⟨Q, 𝒴'.toModel_injective ?_, 𝒴.toModel_injective ?_⟩
  · rw [SmoothProjCurve.GoodModel.toModel_map, hQ, Category.assoc, hQtτ, hqt']
  · rw [𝒴.toModel_specMap, 𝒴.toModel_specMap, hQ, ← hδ'']
    change Spec.map (CommRingCat.ofHom e₀.toRingHom) ≫ Spec.map (CommRingCat.ofHom i) ≫ δ' = _
    rw [← reassoc_of% hval₀, hQt, specMap_ofHom_comp_eq_assoc hι₀]

end Lift

/-! ### The disk lifted to `Z_n` -/

variable {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- **The disk lifted to `Z_n`** (draft §4 l.266–271), for `R[1/p]` given as an `E`-algebra `D`
with a map `i : O_E[[w]] → D` as in `exists_powerSeries_extension`: this is
`SplitLocal.exists_disk_lift` for any such `D`.

Proof: in genus zero `ρ` is an isomorphism. Otherwise take the quotients `Y_b` and `Y_n`
(`exists_coverQuotient`; `L` is Galois stable), so that `Z_n = C_b ×_{Y_b} Y_n`
(`isPullback_zToY`), and the good étale tower `𝒴_n → 𝒴_b` (`exists_goodEtaleTower`). The image of
the disk in `Y_b` extends over `R` (`exists_powerSeries_extension`) and lifts to `Y_n` through the
image of `P` (`exists_disk_lift_of_etale`), with value at `w = 0` defined over `K'_0`
(`exists_value_zero_of_etale`). Together with `q` and the disk in `C_b`, these give `Q'` and `D'`
in the fibre product `Z_n`. -/
theorem exists_disk_lift_of_powerSeries
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) {b n : ℕ} (hbn : b ≤ n)
    (qZ : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n)
    (ρ : qZ.curve.toOver ⟶ cover 𝒥 z (p ^ b))
    (hρ : qZ.π ≫ ρ = map 𝒥 z (pow_mul_pow_sub p hbn).symm)
    (K' : IntermediateField k ℂ_[p]) (hK' : FiniteDimensional k K')
    (q : SAV.spec k (maxUnramified p k K') ⟶ cover 𝒥 z (p ^ b))
    (P : SAV.spec k K' ⟶ cover 𝒥 z (p ^ n))
    (E : IntermediateField k ℂ_[p]) (hE : FiniteDimensional k E) (hKE : K' ≤ E)
    {D : Type} [CommRing D] [Algebra E D] [Algebra k D] [IsScalarTower k E D]
    (i : PowerSeries (intSubring p E) →+* D) (hi : Function.Injective i)
    (hiC : ∀ a, i (PowerSeries.C a) = algebraMap E D a)
    (hgen : Algebra.adjoin E (Set.range i) = ⊤)
    {c : ℂ_[p]} (hc : ‖c‖ < 1) (e₀ e₁ : D →ₐ[E] ℂ_[p]) (he₀ : e₀ (i PowerSeries.X) = 0)
    (he₀' : ∀ r, ‖e₀ (i r)‖ ≤ 1) (he₁ : e₁ (i PowerSeries.X) = c) (he₁' : ∀ r, ‖e₁ (i r)‖ ≤ 1)
    (y : SAV.spec k D ⟶ cover 𝒥 z (p ^ b))
    (hy₀ : SAV.specMap (e₀.restrictScalars k) ≫ y = SAV.specMap (maxUnramified p k K').val ≫ q)
    (hy₁ : SAV.specMap (e₁.restrictScalars k) ≫ y =
      SAV.specMap K'.val ≫ P ≫ map 𝒥 z (pow_mul_pow_sub p hbn).symm) :
    ∃ (Q' : SAV.spec k (maxUnramified p k K') ⟶ qZ.curve.toOver)
      (y' : SAV.spec k D ⟶ qZ.curve.toOver),
      Q' ≫ ρ = q ∧ y' ≫ ρ = y ∧
      SAV.specMap (e₀.restrictScalars k) ≫ y' = SAV.specMap (maxUnramified p k K').val ≫ Q' ∧
      SAV.specMap (e₁.restrictScalars k) ≫ y' = SAV.specMap K'.val ≫ P ≫ qZ.π := by
  rcases Nat.eq_zero_or_pos (ofTC 𝒥.J).dimNat with h0 | hg
  · -- Genus zero: `ρ` is an isomorphism.
    have : Subsingleton ((ofTC 𝒥.J).Point ℂ_[p]) :=
      AV.subsingleton_point_of_dimNat_eq_zero (L := ℂ_[p]) _ h0
    have : IsIso qZ.π := qZ.isIso_π_of_subsingleton
    have : IsIso (map 𝒥 z (pow_mul_pow_sub p hbn).symm) := isIso_map_of_dimNat_eq_zero 𝒥 z h0 _
    have : IsIso ρ := by
      rw [show ρ = inv qZ.π ≫ map 𝒥 z (pow_mul_pow_sub p hbn).symm by
        rw [← hρ, IsIso.inv_hom_id_assoc]]
      infer_instance
    refine ⟨q ≫ inv ρ, y ≫ inv ρ, by simp, by simp, ?_, ?_⟩
    · rw [← Category.assoc, hy₀, Category.assoc]
    · rw [← Category.assoc, hy₁, ← hρ]
      simp
  -- Positive genus: the quotients `Y_b`, `Y_n` and the good étale tower.
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have hL : ∀ (m : ℕ) (σ : ℂ_[p] ≃ₐ[k] ℂ_[p]),
      (subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) m).map
        (torsionGalois 𝒥 σ (p ^ m)) ≤
          subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) m := by
    rintro m σ _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨galoisTate 𝒥 p σ t,
      𝒢.jac.map_mem_connectedTate_padic p (comap_padicComplexInt p) σ ht,
      torsionPoint_galoisTate σ t⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨qYb⟩ := exists_coverQuotient 𝒥 z (pow_pos hp b) _ (hL b)
  obtain ⟨qYn⟩ := exists_coverQuotient 𝒥 z (pow_pos hp n) _ (hL n)
  have hsq := isPullback_zToY p 𝒥 z 𝒢 hbn qZ ρ hρ qYb qYn
  obtain ⟨𝒴b, 𝒴n, τ, hτ, hτf⟩ := exists_goodEtaleTower p 𝒥 z 𝒢 hbn qYb qYn
  have := hτ
  -- The disk in `Y_b` extends over `R` and lifts to `Y_n`.
  obtain ⟨δ, hδ⟩ := exists_powerSeries_extension p 𝒥 z hg 𝒢 qYb 𝒴b E hE i hi hiC hgen
    (y ≫ qYb.π)
  have hP : SAV.specMap (e₁.restrictScalars k) ≫ y ≫ qYb.π = SAV.specMap K'.val ≫
      (P ≫ qYn.π) ≫ 𝒴n.generic.inv ≫ (genericFibre _).map τ ≫ 𝒴b.generic.hom := by
    rw [hτf, Category.assoc, π_yTransition, reassoc_of% hy₁]
  obtain ⟨y', δ', hδ', hy'f, hy'c⟩ := exists_disk_lift_of_etale p 𝒴n 𝒴b τ E hE i hiC hc e₁ he₁
    he₁' (y ≫ qYb.π) δ hδ K' hKE (P ≫ qYn.π) hP
  have hq : SAV.specMap (e₀.restrictScalars k) ≫ y' ≫ 𝒴n.generic.inv ≫ (genericFibre _).map τ ≫
      𝒴b.generic.hom = SAV.specMap (maxUnramified p k K').val ≫ q ≫ qYb.π := by
    rw [hy'f, reassoc_of% hy₀]
  obtain ⟨Q, hQf, hQ⟩ := exists_value_zero_of_etale p 𝒴n 𝒴b τ E i hiC hc e₀ e₁ he₀ he₀' he₁ he₁'
    y' δ' hδ' K' hK' (P ≫ qYn.π) hy'c (q ≫ qYb.π) hq
  rw [hτf] at hy'f hQf
  -- The points of the fibre product `Z_n = C_b ×_{Y_b} Y_n`.
  refine ⟨hsq.lift Q q hQf, hsq.lift y' y hy'f, hsq.lift_snd _ _ _, hsq.lift_snd _ _ _, ?_, ?_⟩
  · apply hsq.hom_ext
    · simp only [Category.assoc, IsPullback.lift_fst, hQ]
    · simp only [Category.assoc, IsPullback.lift_snd, hy₀]
  · apply hsq.hom_ext
    · simp only [Category.assoc, IsPullback.lift_fst, π_zToY, hy'c]
    · simp only [Category.assoc, IsPullback.lift_snd, hρ, hy₁]

end SplitLocal

end SectionConjecture
