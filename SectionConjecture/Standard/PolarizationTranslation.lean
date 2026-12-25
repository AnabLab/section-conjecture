import SectionConjecture.Standard.ThetaCommutator
import SectionConjecture.LogBound.Extension.Models
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DescChar
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.PicBridge
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Polar
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenyProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rigid
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Rep
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Tangent
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Instance
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Representation

/-!
# Translations of a line bundle on an abelian variety

Let `E` be an abelian variety over a field `K`, `L` a line bundle on `E`, and `Ω` an extension
field of `K`. The points `E(Ω)` act by translations on `E_Ω`, hence on the functions and the line
bundles of `E_Ω`. With the pullback of `L` to `E_Ω` they form a `TranslationSystem`
(`translationSystem`).

openai/math's line bundles on a scheme `X` are the elements of a commutative group `X.Line`, with
isomorphisms given by the discontinuous unit sections `X.Rawˣ`: `principalLine : X.Rawˣ →* X.Line`
sends a unit to the line bundle framed by it. Its kernel is the group of regular units, the
constants in our case. So `X.Rawˣ` and `X.Line` are the functions and the divisors of the
translation system. The theorem of the square comes from openai/math's `PolarEquation`.

Main results, for the commutator pairing `e_n` of the system (`TranslationSystem.weil`):
* `weil_ptMap`: it is functorial in `Ω`, which gives both the Galois action and the comparison
  between different fields;
* `exists_kills_of_weil_eq_zero`: for `K` of characteristic zero and some `L` (an ample one is
  used), one `m ≠ 0` kills every `n`-torsion point orthogonal to the `n`-torsion, for all `n` and
  all algebraically closed `Ω`. This uses descent along multiplication by `n`
  (`cls_eq_zero_of_invariant`) and the finiteness of the kernel of a polarization
  (`exists_kills_kernel`).
-/

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open SectionConjecture.LogBound.Vertical (base base_map)

namespace SectionConjecture.Standard.Theta

noncomputable section

variable {K : Type} [Field K] (E : AGp (Sp K)) (Ω : Type) [Field Ω] [Algebra K Ω]

/-- The structure morphism `Spec Ω → Spec K`. -/
abbrev bs : Sp Ω ⟶ Sp K := (base K Ω).hom

/-- The base change `E_Ω`. -/
abbrev bc : AGp (Sp Ω) := E.baseChange (bs (K := K) Ω)

/-- The projection `E_Ω → E`. -/
abbrev proj : (bc E Ω).alg.X ⟶ E.alg.X := (E.cart (bs (K := K) Ω)).alg.hom

/-- The structure morphism `E_Ω → Spec K`. -/
abbrev str : (bc E Ω).alg.X ⟶ Sp K := (bc E Ω).alg.π ≫ bs (K := K) Ω

/-- `E_Ω`-valued points of `E`, as endomorphisms of `E_Ω` over `Ω`. -/
abbrev cartE : Sec (bc E Ω) (bc E Ω).alg.π ≃+ Sec E (str E Ω) :=
  Sec.cart (E.cart (bs (K := K) Ω)) rfl

/-- The projection `E_Ω → E`, as an `E_Ω`-valued point. -/
def univ : Sec E (str E Ω) := cartE E Ω (Sec.identity _)

variable {Ω} in
/-- A point of `E` over `Ω`, as a constant `E_Ω`-valued point. -/
def cst : E.pt (base K Ω) →+ Sec E (str E Ω) :=
  (Sec.pull (bc E Ω).alg.π rfl).comp Sec.ofPt.toAddMonoidHom

variable {E Ω}

/-- The endomorphism of `E_Ω` over `Ω` given by an `E_Ω`-valued point. -/
def endo (y : Sec E (str E Ω)) : (bc E Ω).alg.X ⟶ (bc E Ω).alg.X := ((cartE E Ω).symm y).hom

@[reassoc (attr := simp)]
theorem endo_π (y : Sec E (str E Ω)) : endo y ≫ (bc E Ω).alg.π = (bc E Ω).alg.π :=
  ((cartE E Ω).symm y).over

@[reassoc (attr := simp)]
theorem endo_proj (y : Sec E (str E Ω)) : endo y ≫ proj E Ω = y.hom :=
  congrArg Sec.hom ((cartE E Ω).apply_symm_apply y)

theorem endo_str (y : Sec E (str E Ω)) : endo y ≫ str E Ω = str E Ω := endo_π_assoc ..

theorem univ_hom : (univ E Ω).hom = proj E Ω := Category.id_comp _

theorem cst_hom (a : E.pt (base K Ω)) : (cst E a).hom = (bc E Ω).alg.π ≫ a.val.hom := rfl

/-- Morphisms to `E_Ω` are determined by their projections. -/
theorem hom_ext_bc {X : Scheme} {f g : X ⟶ (bc E Ω).alg.X} (h : f ≫ proj E Ω = g ≫ proj E Ω)
    (h' : f ≫ (bc E Ω).alg.π = g ≫ (bc E Ω).alg.π) : f = g :=
  (E.cart (bs (K := K) Ω)).alg.pb.hom_ext h h'

@[simp] theorem pull_endo_univ (y : Sec E (str E Ω)) :
    Sec.pull (endo y) (endo_str y) (univ E Ω) = y :=
  Sec.ext (by rw [Sec.pull_hom, univ_hom, endo_proj])

@[simp] theorem pull_endo_cst (y : Sec E (str E Ω)) (a : E.pt (base K Ω)) :
    Sec.pull (endo y) (endo_str y) (cst E a) = cst E a :=
  Sec.ext (by rw [Sec.pull_hom, cst_hom, endo_π_assoc])

theorem endo_comp (y z : Sec E (str E Ω)) :
    endo y ≫ endo z = endo (Sec.pull (endo y) (endo_str y) z) :=
  hom_ext_bc (by simp) (by simp)

theorem endo_univ : endo (univ E Ω) = 𝟙 _ :=
  hom_ext_bc (by rw [endo_proj, univ_hom, Category.id_comp]) (by simp)

/-- Translation by a point of `E` over `Ω`. -/
def trans (a : E.pt (base K Ω)) : (bc E Ω).alg.X ⟶ (bc E Ω).alg.X := endo (univ E Ω + cst E a)

theorem trans_zero : trans (0 : E.pt (base K Ω)) = 𝟙 _ := by
  rw [trans, map_zero, add_zero, endo_univ]

theorem trans_add (a b : E.pt (base K Ω)) : trans (a + b) = trans a ≫ trans b := by
  rw [trans, trans, trans, endo_comp, map_add, map_add, pull_endo_univ, pull_endo_cst, add_assoc]

/-- Multiplication by `n` on `E_Ω`. -/
def mulN (E : AGp (Sp K)) (Ω : Type) [Field Ω] [Algebra K Ω] (n : ℕ) :
    (bc E Ω).alg.X ⟶ (bc E Ω).alg.X := endo (n • univ E Ω)

theorem trans_mulN (a : E.pt (base K Ω)) (n : ℕ) :
    trans a ≫ mulN E Ω n = mulN E Ω n ≫ trans (n • a) := by
  rw [trans, mulN, trans, endo_comp, endo_comp, map_nsmul, map_add, pull_endo_univ, pull_endo_univ,
    pull_endo_cst, map_nsmul, smul_add]

theorem mulN_def (n : ℕ) : mulN E Ω n = endo (n • univ E Ω) := rfl

theorem mulN_eq (n : ℕ) : mulN E Ω n = (AGp.Hom.alg (n • 𝟙 (bc E Ω))).hom := by
  rw [mulN, endo, map_nsmul, univ, AddEquiv.symm_apply_apply, Sec.nsmul_hom, Sec.identity_hom,
    Category.id_comp]

/-! ### Functoriality in the field -/

section Functoriality

variable {Ω' : Type} [Field Ω'] [Algebra K Ω'] {Ω'' : Type} [Field Ω''] [Algebra K Ω'']

/-- `Spec` of a `K`-embedding. -/
def spMap (φ : Ω →ₐ[K] Ω') : Sp Ω' ⟶ Sp Ω := (Sp.pt φ.toRingHom).hom

/-- The map on points given by a `K`-embedding. -/
abbrev ptMap (E : AGp (Sp K)) (φ : Ω →ₐ[K] Ω') : E.pt (base K Ω) →+ E.pt (base K Ω') :=
  E.map φ.toRingHom (base_map φ)

theorem ptMap_hom (φ : Ω →ₐ[K] Ω') (a : E.pt (base K Ω)) :
    (ptMap E φ a).val.hom = spMap φ ≫ a.val.hom := rfl

theorem spMap_bs (φ : Ω →ₐ[K] Ω') : spMap φ ≫ bs (K := K) Ω = bs Ω' :=
  congrArg Scheme.pt.hom (base_map φ)

/-- The projection `E_{Ω'} → E_Ω` along a `K`-embedding `Ω → Ω'`. -/
def bcMap (E : AGp (Sp K)) (φ : Ω →ₐ[K] Ω') : (bc E Ω').alg.X ⟶ (bc E Ω).alg.X :=
  (E.cart (bs (K := K) Ω)).alg.pb.lift (proj E Ω') ((bc E Ω').alg.π ≫ spMap φ) (by
    rw [Category.assoc, spMap_bs]
    exact (E.cart (bs (K := K) Ω')).alg.pb.w)

@[reassoc (attr := simp)]
theorem bcMap_proj (φ : Ω →ₐ[K] Ω') : bcMap E φ ≫ proj E Ω = proj E Ω' :=
  (E.cart (bs (K := K) Ω)).alg.pb.lift_fst ..

@[reassoc (attr := simp)]
theorem bcMap_π (φ : Ω →ₐ[K] Ω') :
    bcMap E φ ≫ (bc E Ω).alg.π = (bc E Ω').alg.π ≫ spMap φ :=
  (E.cart (bs (K := K) Ω)).alg.pb.lift_snd ..

theorem bcMap_trans (φ : Ω →ₐ[K] Ω') (a : E.pt (base K Ω)) :
    trans (ptMap E φ a) ≫ bcMap E φ = bcMap E φ ≫ trans a := by
  have hs : bcMap E φ ≫ str E Ω = str E Ω' := by
    rw [bcMap_π_assoc, spMap_bs]
  refine hom_ext_bc ?_ (by simp [trans])
  rw [Category.assoc, bcMap_proj, Category.assoc, trans, trans, endo_proj, endo_proj]
  change _ = (Sec.pull (bcMap E φ) hs (univ E Ω + cst E a)).hom
  congr 1
  rw [map_add]
  congr 1
  · exact Sec.ext (by rw [Sec.pull_hom, univ_hom, univ_hom, bcMap_proj])
  · exact Sec.ext (by rw [Sec.pull_hom, cst_hom, cst_hom, bcMap_π_assoc, ptMap_hom])

theorem spMap_comp (φ : Ω →ₐ[K] Ω') (ψ : Ω' →ₐ[K] Ω'') :
    spMap (ψ.comp φ) = spMap ψ ≫ spMap φ :=
  (congrArg Scheme.pt.hom (Sp.pt_map φ.toRingHom ψ.toRingHom)).symm

theorem bcMap_comp (φ : Ω →ₐ[K] Ω') (ψ : Ω' →ₐ[K] Ω'') :
    bcMap E (ψ.comp φ) = bcMap E ψ ≫ bcMap E φ :=
  hom_ext_bc (by simp) (by simp [spMap_comp])

theorem ptMap_comp (φ : Ω →ₐ[K] Ω') (ψ : Ω' →ₐ[K] Ω'') (a : E.pt (base K Ω)) :
    ptMap E (ψ.comp φ) a = ptMap E ψ (ptMap E φ a) :=
  AGp.pt.ext (Scheme.pt.ext (by simp only [ptMap_hom, spMap_comp, Category.assoc]))

end Functoriality

/-! ### Constants -/

variable (E Ω) in
/-- Constant functions on `E_Ω`. -/
def constU : Ωˣ →* (bc E Ω).alg.X.Rawˣ :=
  ((bc E Ω).alg.π.rawUnitMap.comp (Sp Ω).rawΓ).comp Sp.globalUnit.toMonoidHom

theorem rawUnitMap_constU {Ω' : Type} [Field Ω'] [Algebra K Ω'] (φ : Ω →ₐ[K] Ω') (c : Ωˣ) :
    (bcMap E φ).rawUnitMap (constU E Ω c) = constU E Ω' (Units.map (φ : Ω →* Ω') c) := by
  simp only [constU, MonoidHom.comp_apply, Scheme.Hom.rawUnitMap_comp, bcMap_π]
  rw [← Scheme.Hom.rawUnitMap_comp, Scheme.Hom.rawUnitMap_rawΓ]
  congr 2
  change (Sp.pt φ.toRingHom).hom.unitMap (Sp.globalUnit c) = _
  rw [← Scheme.pt.globalUnit_evalUnit, Scheme.pt.evalUnit_globalUnit, Sp.toRingHom_pt]
  rfl

theorem trans_constU (a : E.pt (base K Ω)) (c : Ωˣ) :
    (trans a).rawUnitMap (constU E Ω c) = constU E Ω c := by
  simp only [constU, MonoidHom.comp_apply, Scheme.Hom.rawUnitMap_comp, trans, endo_π]

variable (hE : E.AbVar)

include hE in
theorem appTop_bijective : Function.Bijective (bc E Ω).alg.π.appTop :=
  AGp.RigidTheory.appTop (hE.baseChange _)

include hE in
theorem constU_injective : Function.Injective (constU E Ω) := by
  intro c d h
  apply Sp.globalUnit.injective
  apply (Units.map_injective (f := (bc E Ω).alg.π.appTop.hom.toMonoidHom)
    (appTop_bijective (Ω := Ω) hE).injective)
  apply (bc E Ω).alg.X.rawΓ_injective
  change (bc E Ω).alg.X.rawΓ ((bc E Ω).alg.π.unitMap _) =
    (bc E Ω).alg.X.rawΓ ((bc E Ω).alg.π.unitMap _)
  rw [← Scheme.Hom.rawUnitMap_rawΓ, ← Scheme.Hom.rawUnitMap_rawΓ]
  exact h

theorem principalLine_rawΓ {X : Scheme.{0}} (u : Γ(X, ⊤)ˣ) : X.principalLine (X.rawΓ u) = 1 := by
  have h : (1 : X.Line).Reg (X.rawΓ u).val := fun x ↦ (X.toSpecΓ.regAt_spCoord u.val x).line
  exact h.eq_principalLine.symm

theorem principalLine_constU (c : Ωˣ) :
    (bc E Ω).alg.X.principalLine (constU E Ω c) = 1 := by
  have h : (Sp Ω).principalLine ((Sp Ω).rawΓ (Sp.globalUnit c)) = 1 :=
    principalLine_rawΓ _
  change (bc E Ω).alg.X.principalLine ((bc E Ω).alg.π.rawUnitMap _) = 1
  rw [Scheme.Hom.principal_rawUnitMap]
  exact (congrArg (bc E Ω).alg.π.lineMap h).trans (map_one _)

include hE in
theorem exists_constU {f : (bc E Ω).alg.X.Rawˣ} (hf : (bc E Ω).alg.X.principalLine f = 1) :
    ∃ c, constU E Ω c = f := by
  obtain ⟨v, hv⟩ := (bc E Ω).alg.π.exists_rawΓ (appTop_bijective hE) hf
  exact ⟨Sp.globalUnit.symm v, by simp [constU, hv]⟩

/-! ### The theorem of the square -/

/-- The biadditive class `(x + y)^* L - x^* L - y^* L`. -/
def polar (L : E.alg.X.Pic) {X : Scheme} {s : X ⟶ Sp K} (x y : Sec E s) : X.Pic :=
  (x + y).hom.picMap L - x.hom.picMap L - y.hom.picMap L

include hE in
theorem exists_polar (L : E.alg.X.Pic) :
    ∃ (D : AGp (Sp K)) (P : AGp.Bi E D) (f : E ⟶ D), AGp.IsDual E D P ∧ AGp.IsBi E D P ∧
      AGp.PolarEquation P L f := by
  obtain ⟨D, P, h⟩ := AGp.DualTheory.exists_dual hE
  obtain ⟨f, hf⟩ := AGp.DualTheory.polar h L
  exact ⟨D, P, f, h, h.bi, hf⟩

include hE in
theorem polar_add_right (L : E.alg.X.Pic) {X : Scheme} {s : X ⟶ Sp K} (x y z : Sec E s) :
    polar L x (y + z) = polar L x y + polar L x z := by
  obtain ⟨D, P, f, -, hP, hf⟩ := exists_polar hE L
  change _ - _ - _ = (_ - _ - _) + (_ - _ - _)
  rw [← hf x (y + z), ← hf x y, ← hf x z, map_add, hP.add_right]

include hE in
theorem polar_nsmul_left (L : E.alg.X.Pic) {X : Scheme} {s : X ⟶ Sp K} (n : ℕ) (x y : Sec E s) :
    polar L (n • x) y = n • polar L x y := by
  obtain ⟨D, P, f, -, hP, hf⟩ := exists_polar hE L
  change _ - _ - _ = n • (_ - _ - _)
  rw [← hf (n • x) y, ← hf x y, hP.nsmul_left]

theorem picMap_cst (L : E.alg.X.Pic) (a : E.pt (base K Ω)) : (cst E a).hom.picMap L = 0 := by
  have := (Sp Ω).pic_subsingleton
  rw [cst_hom, ← Scheme.Hom.picMap_picMap, Subsingleton.elim (a.val.hom.picMap L) 0, map_zero]

/-- The class of `t_a^* L_Ω - L_Ω`, pulled back along an endomorphism. -/
theorem polar_cst (L : E.alg.X.Pic) (y : Sec E (str E Ω)) (a : E.pt (base K Ω)) :
    (endo y ≫ trans a ≫ proj E Ω).picMap L - (endo y ≫ proj E Ω).picMap L =
      polar L y (cst E a) := by
  rw [trans, endo_proj, endo_proj, polar, picMap_cst, sub_zero]
  congr 3
  change (Sec.pull (endo y) (endo_str y) _).hom = _
  rw [map_add, pull_endo_univ, pull_endo_cst]

/-! ### The translation system -/

theorem comp_lineMap_apply {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (L : Z.Line) :
    f.lineMap (g.lineMap L) = (f ≫ g).lineMap L := by
  rw [Scheme.Hom.comp_lineMap]
  rfl

/-- The pullback of a line bundle on `E` to `E_Ω`. -/
def pullLine (L : E.alg.X.Line) (Ω : Type) [Field Ω] [Algebra K Ω] :
    Additive (bc E Ω).alg.X.Line :=
  .ofMul ((proj E Ω).lineMap L)

/-- Translation of line bundles. -/
def transLine (a : E.pt (base K Ω)) :
    Additive (bc E Ω).alg.X.Line →+ Additive (bc E Ω).alg.X.Line :=
  MonoidHom.toAdditive (trans a).lineMap

/-- Translation of functions. -/
def transUnit (a : E.pt (base K Ω)) :
    Additive (bc E Ω).alg.X.Rawˣ →+ Additive (bc E Ω).alg.X.Rawˣ :=
  MonoidHom.toAdditive (trans a).rawUnitMap

/-- The class of a line bundle on `E_Ω`. -/
abbrev cls : Additive (bc E Ω).alg.X.Line →+ (bc E Ω).alg.X.Pic := (bc E Ω).alg.X.picHom

theorem cls_pullLine (L : E.alg.X.Line) :
    cls (pullLine L Ω) = (univ E Ω).hom.picMap (E.alg.X.pic L) := by
  rw [univ_hom]
  rfl

theorem cls_transLine (L : E.alg.X.Line) (a : E.pt (base K Ω)) :
    cls (transLine a (pullLine L Ω)) = (univ E Ω + cst E a).hom.picMap (E.alg.X.pic L) := by
  rw [← endo_proj (univ E Ω + cst E a), ← Scheme.Hom.picMap_picMap]
  rfl

/-- The class of `t_a^* L_Ω - L_Ω` is the value of the biadditive class of `L` at `a`. -/
theorem cls_sub (L : E.alg.X.Line) (a : E.pt (base K Ω)) :
    cls (transLine a (pullLine L Ω) - pullLine L Ω) =
      polar (E.alg.X.pic L) (univ E Ω) (cst E a) := by
  rw [map_sub, cls_transLine, cls_pullLine, polar, picMap_cst, sub_zero]

theorem exists_principal {M : Additive (bc E Ω).alg.X.Line} (h : cls M = 0) :
    ∃ f : Additive (bc E Ω).alg.X.Rawˣ,
      MonoidHom.toAdditive (bc E Ω).alg.X.principalLine f = M := by
  obtain ⟨u, hu⟩ := Scheme.exists_principalLine (L := M.toMul) h
  exact ⟨.ofMul u, hu⟩

/-- The translation system of a line bundle on an abelian variety `E` over `K`, over an extension
field `Ω`: functions are the unit raw sections on `E_Ω`, divisors its line bundles. -/
def translationSystem (hE : E.AbVar) (L : E.alg.X.Line) (Ω : Type) [Field Ω] [Algebra K Ω] :
    TranslationSystem (E.pt (base K Ω)) (Additive (bc E Ω).alg.X.Rawˣ)
      (Additive (bc E Ω).alg.X.Line) (Additive Ωˣ) where
  t := transUnit
  td := transLine
  t_zero f := by
    change Additive.ofMul ((trans 0).rawUnitMap f.toMul) = f
    rw [trans_zero, Scheme.rawUnitMap_id]
    rfl
  t_add a b f := by
    change Additive.ofMul ((trans (a + b)).rawUnitMap f.toMul) =
      .ofMul ((trans a).rawUnitMap ((trans b).rawUnitMap f.toMul))
    rw [trans_add, Scheme.Hom.rawUnitMap_comp]
  td_zero f := by
    change Additive.ofMul ((trans 0).lineMap f.toMul) = f
    rw [trans_zero, Scheme.Hom.id_lineMap]
    rfl
  td_add a b f := by
    change Additive.ofMul ((trans (a + b)).lineMap f.toMul) =
      .ofMul ((trans a).lineMap ((trans b).lineMap f.toMul))
    rw [trans_add, comp_lineMap_apply]
  div := MonoidHom.toAdditive (bc E Ω).alg.X.principalLine
  div_t a f := Scheme.Hom.principal_rawUnitMap (trans a) f.toMul
  const := MonoidHom.toAdditive (constU E Ω)
  const_injective := constU_injective hE
  t_const a c := trans_constU a c.toMul
  div_const c := principalLine_constU c.toMul
  exists_const f hf := exists_constU hE hf
  M := pullLine L Ω
  square a b := by
    apply exists_principal
    have h := polar_add_right hE (E.alg.X.pic L) (univ E Ω) (cst E a) (cst E b)
    rw [← map_add, ← cls_sub, ← cls_sub, ← cls_sub, ← map_add] at h
    rw [← sub_eq_zero, ← map_sub] at h
    rw [← h]
    congr 1
    abel

/-! ### Pullback by multiplication by `n` -/

/-- Pullback of functions along multiplication by `n`. -/
def mulUnit (E : AGp (Sp K)) (Ω : Type) [Field Ω] [Algebra K Ω] (n : ℕ) :
    Additive (bc E Ω).alg.X.Rawˣ →+ Additive (bc E Ω).alg.X.Rawˣ :=
  MonoidHom.toAdditive (mulN E Ω n).rawUnitMap

/-- Pullback of line bundles along multiplication by `n`. -/
def mulLine (E : AGp (Sp K)) (Ω : Type) [Field Ω] [Algebra K Ω] (n : ℕ) :
    Additive (bc E Ω).alg.X.Line →+ Additive (bc E Ω).alg.X.Line :=
  MonoidHom.toAdditive (mulN E Ω n).lineMap

theorem transUnit_mulUnit (n : ℕ) (a : E.pt (base K Ω)) (f : Additive (bc E Ω).alg.X.Rawˣ) :
    transUnit a (mulUnit E Ω n f) = mulUnit E Ω n (transUnit (n • a) f) := by
  change Additive.ofMul ((trans a).rawUnitMap ((mulN E Ω n).rawUnitMap f.toMul)) =
    .ofMul ((mulN E Ω n).rawUnitMap ((trans (n • a)).rawUnitMap f.toMul))
  rw [Scheme.Hom.rawUnitMap_comp, Scheme.Hom.rawUnitMap_comp, trans_mulN]

theorem transLine_mulLine (n : ℕ) (a : E.pt (base K Ω)) (f : Additive (bc E Ω).alg.X.Line) :
    transLine a (mulLine E Ω n f) = mulLine E Ω n (transLine (n • a) f) := by
  change Additive.ofMul ((trans a).lineMap ((mulN E Ω n).lineMap f.toMul)) =
    .ofMul ((mulN E Ω n).lineMap ((trans (n • a)).lineMap f.toMul))
  rw [comp_lineMap_apply, comp_lineMap_apply, trans_mulN]

/-- `[n]^*` multiplies the class of `t_b^* L - L` by `n`. -/
theorem exists_mulLine (hE : E.AbVar) (L : E.alg.X.Line) (n : ℕ) (b : E.pt (base K Ω)) :
    ∃ f, (translationSystem hE L Ω).div f =
      mulLine E Ω n (transLine b (pullLine L Ω) - pullLine L Ω) -
        n • (transLine b (pullLine L Ω) - pullLine L Ω) := by
  apply exists_principal
  have h : cls (mulLine E Ω n (transLine b (pullLine L Ω) - pullLine L Ω)) =
      polar (E.alg.X.pic L) (n • univ E Ω) (cst E b) := by
    rw [← polar_cst, map_sub, map_sub, ← mulN_def, ← Scheme.Hom.picMap_picMap,
      ← Scheme.Hom.picMap_picMap, ← Scheme.Hom.picMap_picMap]
    rfl
  rw [map_sub, map_nsmul, h, cls_sub, polar_nsmul_left hE, sub_self]

/-- **Descent along multiplication by `n`.** If the pullback of a line bundle `M` along
multiplication by `n` is framed by a function invariant under the `n`-torsion points, then `M` is
trivial. -/
theorem cls_eq_zero_of_invariant [CharZero K] [IsAlgClosed Ω] (hE : E.AbVar) {n : ℕ} (hn : n ≠ 0)
    {M : Additive (bc E Ω).alg.X.Line} {g : Additive (bc E Ω).alg.X.Rawˣ}
    (hg : MonoidHom.toAdditive (bc E Ω).alg.X.principalLine g = mulLine E Ω n M)
    (hinv : ∀ a : E.pt (base K Ω), n • a = 0 → transUnit a g = g) : cls M = 0 := by
  have hB : (bc E Ω).AbVar := hE.baseChange _
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let f : bc E Ω ⟶ bc E Ω := n • 𝟙 _
  have hf : AGp.Isogeny f := AGp.DualTheory.mul hB n hn
  have := hf.flat
  have := hf.surj
  let i := Limits.kernel.ι f
  have hi : AGp.IsKernel i f := AGp.isKernel_ι f
  have ht : (bc E Ω).alg.X.principalLine g.toMul = f.alg.hom.lineMap M.toMul := by
    rw [← mulN_eq]
    exact hg
  obtain ⟨c, hc⟩ := AGp.DescChar.exists_translates hB hi.comp ht
  suffices hc1 : c = 1 by
    subst hc1
    exact AGp.DescChar.eq_zero hi ⟨M.toMul, g.toMul, rfl, ht, hc⟩
  have : Etale f.alg.hom := AGp.IsogenyTheory.etale_mul hB.smooth n (by
    have h : IsUnit ((n : Ω)) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
    have h' := h.map (Sp.global (R := Ω)).toRingHom
    rwa [map_natCast] at h')
  have : Etale (Limits.kernel f).alg.π := MorphismProperty.of_isPullback hi.pb this
  have : IsReduced (Limits.kernel f).alg.X := Smooth.isReduced (Limits.kernel f).alg.π
  have hval : c.val - 1 = 0 := by
    rw [← AlgebraicGeometry.basicOpen_eq_bot_iff]
    by_contra hne
    obtain ⟨p, hp⟩ := (Limits.kernel f).alg.π.exists_geom_of_locallyClosed
      (Sp.pt (RingHom.id Ω)) (Set.nonempty_iff_ne_empty.mpr fun h ↦ hne (SetLike.coe_injective h))
      ((Limits.kernel f).alg.X.basicOpen (c.val - 1)).isOpen.isLocallyClosed
    have hp' : IsUnit (p.val.evalΓ (c.val - 1)) := (p.val.support_basicOpen_iff_evalΓ _).mp hp
    let s₀ : Sp Ω ⟶ Sp Ω := (Sp.pt (RingHom.id Ω)).hom
    have hs₀ : s₀ = 𝟙 _ := Sp.map_id
    have hs : s₀ ≫ bs (K := K) Ω = bs Ω := by rw [hs₀, Category.id_comp]
    let k : Sec (Limits.kernel f) s₀ := ⟨p.val.hom, congrArg Scheme.pt.hom p.property⟩
    let y : Sec (bc E Ω) s₀ := Sec.map i k
    have hy : n • y = 0 := by
      have h := (hi.exact_sec y).mpr ⟨k, rfl⟩
      rwa [Sec.map_nsmulHom, Sec.map_id] at h
    let a : E.pt (base K Ω) := Sec.toPt (Sec.cart (E.cart (bs (K := K) Ω)) hs y)
    have ha : n • a = 0 := by
      change n • Sec.toPt (Sec.cart _ hs y) = 0
      rw [← map_nsmul, ← map_nsmul, hy, map_zero, map_zero]
    have hz : (0 : Sec (bc E Ω) s₀).hom ≫ str E Ω = bs Ω := by
      rw [← Category.assoc, Sec.over, hs]
    have htr : (0 + y).hom = (0 : Sec (bc E Ω) s₀).hom ≫ trans a := by
      refine hom_ext_bc ?_ ?_
      · rw [Category.assoc, trans, endo_proj]
        change (Sec.cart (E.cart (bs (K := K) Ω)) hs (0 + y)).hom =
          (Sec.pull (0 : Sec (bc E Ω) s₀).hom hz (univ E Ω + cst E a)).hom
        congr 1
        rw [map_add, map_add]
        congr 1
        refine Sec.ext ?_
        rw [Sec.pull_hom, cst_hom, ← Category.assoc, Sec.over]
        exact ((congrArg (· ≫ a.val.hom) hs₀).trans (Category.id_comp _)).symm
      · rw [Category.assoc, trans, endo_π, Sec.over, Sec.over]
    have h1 := hc 0 k
    rw [htr, ← Scheme.Hom.rawUnitMap_comp, show (trans a).rawUnitMap g.toMul = g.toMul from
      congrArg Additive.toMul (hinv a ha), div_self', Scheme.Hom.rawUnitMap_rawΓ] at h1
    have h2 : k.hom.unitMap c = 1 := (Sp Ω).rawΓ_injective (h1.symm.trans (map_one _).symm)
    have h3 : p.val.evalUnit c = 1 := by
      rw [Scheme.pt.evalUnit_def, show p.val.hom.unitMap c = 1 from h2, map_one]
    refine hp'.ne_zero ?_
    rw [map_sub, map_one, ← Scheme.pt.val_evalUnit, h3, Units.val_one, sub_self]
  exact Units.ext (sub_eq_zero.mp hval)

/-- **The kernel of a polarization is finite**, in the form that is used: for an ample line bundle
`L`, some `m ≠ 0` kills all points `b`, over all fields, for which `t_b^* L` is isomorphic to `L`
(D. Mumford, *Abelian Varieties*, §6, Application 1). -/
theorem exists_kills_kernel (hE : E.AbVar) :
    ∃ (L : E.alg.X.Line) (m : ℕ), m ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [Algebra K Ω]
      (b : E.pt (base K Ω)), cls (transLine b (pullLine L Ω) - pullLine L Ω) = 0 → m • b = 0 := by
  obtain ⟨L, hL⟩ := hE.ample_exists
  obtain ⟨D, P, f, hD, hP, hf⟩ := exists_polar hE (E.alg.X.pic L)
  have hfin : IsFinite f.alg.hom := AGp.PolarEquation.finite hf hP hE hL
  have hiso : AGp.Isogeny f :=
    AGp.IsogenyTheory.of_finite hE hD.right f hfin (AGp.DualTheory.dim hD).le
  obtain ⟨m, g, hm, hfg, -⟩ := AGp.IsogenyTheory.quasiInv hiso
  refine ⟨L, m, hm, fun Ω _ _ b hb ↦ ?_⟩
  let d := D.cart (bs (K := K) Ω)
  let y : Sec (D.baseChange (bs (K := K) Ω)) (𝟙 (Sp Ω)) :=
    (Sec.cart d (Category.id_comp _)).symm (Sec.ofPt (f.pt _ b))
  have hy : (P.base (E.cart (bs (K := K) Ω)) d).row y = 0 := by
    rw [AGp.Bi.row, AGp.Bi.eval_base _ _ _ rfl]
    rw [cls_sub, polar, ← hf (univ E Ω) (cst E b)] at hb
    rw [← hb]
    congr 1
    refine Sec.ext ?_
    have h : y.hom ≫ d.alg.hom = (Sec.ofPt (f.pt _ b)).hom :=
      congrArg Sec.hom ((Sec.cart d (Category.id_comp _)).apply_symm_apply (Sec.ofPt (f.pt _ b)))
    rw [Sec.cart_hom, Sec.res_hom, Category.assoc, h, ← Sec.map_ofPt, Sec.map_hom, Sec.map_hom,
      cst_hom, Category.assoc]
    rfl
  have hy0 : y = 0 := AGp.DualTheory.base_row_injective hD (E.cart (bs (K := K) Ω)) d
    (hy.trans ((hP.base _ _).row_zero).symm)
  have hb0 : f.pt _ b = 0 := by
    apply Sec.ofPt.injective
    apply (Sec.cart d (Category.id_comp _)).symm.injective
    rw [map_zero, map_zero]
    exact hy0
  have h := AGp.congr_pt hfg b
  rw [AGp.comp_pt, AddMonoidHom.comp_apply, hb0, map_zero] at h
  simpa using h.symm

/-- **Nondegeneracy of the pairing of an ample line bundle**, up to its kernel: some `m ≠ 0` kills
every `n`-torsion point orthogonal to the `n`-torsion, for all `n ≠ 0`. -/
theorem exists_kills_of_weil_eq_zero [CharZero K] (hE : E.AbVar) :
    ∃ (L : E.alg.X.Line) (m : ℕ), m ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
      (n : ℕ), n ≠ 0 → (∀ x : E.pt (base K Ω), ∃ y, n • y = x) →
      ∀ b : E.pt (base K Ω), n • b = 0 →
        (∀ a, n • a = 0 → (translationSystem hE L Ω).weil n a b = 0) → m • b = 0 := by
  obtain ⟨L, m, hm, h⟩ := exists_kills_kernel hE
  refine ⟨L, m, hm, fun Ω _ _ _ n hn hdiv b hb hab ↦ h Ω b ?_⟩
  obtain ⟨g, hg, hinv⟩ := TranslationSystem.exists_invariant_frame
    (S := translationSystem hE L Ω) (mulUnit E Ω n) (mulLine E Ω n)
    (fun f ↦ Scheme.Hom.principal_rawUnitMap (mulN E Ω n) f.toMul) (transUnit_mulUnit n)
    (transLine_mulLine n) (exists_mulLine hE L n) hdiv hb hab
  exact cls_eq_zero_of_invariant hE hn hg hinv

/-! ### Change of field -/

section Functoriality

variable {Ω' : Type} [Field Ω'] [Algebra K Ω']

/-- Pullback of functions along `E_{Ω'} → E_Ω`. -/
def mapUnit (E : AGp (Sp K)) (φ : Ω →ₐ[K] Ω') :
    Additive (bc E Ω).alg.X.Rawˣ →+ Additive (bc E Ω').alg.X.Rawˣ :=
  MonoidHom.toAdditive (bcMap E φ).rawUnitMap

/-- Pullback of line bundles along `E_{Ω'} → E_Ω`. -/
def mapLine (E : AGp (Sp K)) (φ : Ω →ₐ[K] Ω') :
    Additive (bc E Ω).alg.X.Line →+ Additive (bc E Ω').alg.X.Line :=
  MonoidHom.toAdditive (bcMap E φ).lineMap

/-- The map on constants. -/
def mapConst (φ : Ω →ₐ[K] Ω') : Additive Ωˣ →+ Additive Ω'ˣ :=
  MonoidHom.toAdditive (Units.map (φ : Ω →* Ω'))

theorem mapUnit_transUnit (φ : Ω →ₐ[K] Ω') (a : E.pt (base K Ω))
    (f : Additive (bc E Ω).alg.X.Rawˣ) :
    mapUnit E φ (transUnit a f) = transUnit (ptMap E φ a) (mapUnit E φ f) := by
  change Additive.ofMul ((bcMap E φ).rawUnitMap ((trans a).rawUnitMap f.toMul)) =
    .ofMul ((trans _).rawUnitMap ((bcMap E φ).rawUnitMap f.toMul))
  rw [Scheme.Hom.rawUnitMap_comp, Scheme.Hom.rawUnitMap_comp, bcMap_trans]

theorem mapLine_transLine (φ : Ω →ₐ[K] Ω') (a : E.pt (base K Ω))
    (f : Additive (bc E Ω).alg.X.Line) :
    mapLine E φ (transLine a f) = transLine (ptMap E φ a) (mapLine E φ f) := by
  change Additive.ofMul ((bcMap E φ).lineMap ((trans a).lineMap f.toMul)) =
    .ofMul ((trans _).lineMap ((bcMap E φ).lineMap f.toMul))
  rw [comp_lineMap_apply, comp_lineMap_apply, bcMap_trans]

theorem mapLine_pullLine (φ : Ω →ₐ[K] Ω') (L : E.alg.X.Line) :
    mapLine E φ (pullLine L Ω) = pullLine L Ω' := by
  change Additive.ofMul ((bcMap E φ).lineMap ((proj E Ω).lineMap L)) = _
  rw [comp_lineMap_apply, bcMap_proj]
  rfl

theorem mapUnit_comp {Ω'' : Type} [Field Ω''] [Algebra K Ω''] (φ : Ω →ₐ[K] Ω') (ψ : Ω' →ₐ[K] Ω'')
    (f : Additive (bc E Ω).alg.X.Rawˣ) :
    mapUnit E (ψ.comp φ) f = mapUnit E ψ (mapUnit E φ f) := by
  change Additive.ofMul ((bcMap E (ψ.comp φ)).rawUnitMap f.toMul) =
    .ofMul ((bcMap E ψ).rawUnitMap ((bcMap E φ).rawUnitMap f.toMul))
  rw [Scheme.Hom.rawUnitMap_comp, bcMap_comp]

/-- The commutator pairing of a line bundle over `K` commutes with `K`-embeddings of fields; in
particular it is Galois-equivariant. -/
theorem weil_ptMap (hE : E.AbVar) (L : E.alg.X.Line) (φ : Ω →ₐ[K] Ω') {n : ℕ}
    {a b : E.pt (base K Ω)} (ha : n • a = 0) (hb : n • b = 0) :
    (translationSystem hE L Ω').weil n (ptMap E φ a) (ptMap E φ b) =
      mapConst φ ((translationSystem hE L Ω).weil n a b) :=
  TranslationSystem.weil_map (S := translationSystem hE L Ω) (S' := translationSystem hE L Ω')
    (ptMap E φ) (mapUnit E φ) (mapLine E φ) (mapConst φ) (fun c ↦ rawUnitMap_constU φ c.toMul)
    (fun f ↦ Scheme.Hom.principal_rawUnitMap (bcMap E φ) f.toMul) (mapUnit_transUnit φ)
    (mapLine_transLine φ) (mapLine_pullLine φ L) ha hb

end Functoriality

end

end SectionConjecture.Standard.Theta
