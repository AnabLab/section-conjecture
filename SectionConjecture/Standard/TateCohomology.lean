import Mathlib.LinearAlgebra.Dual.Defs
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Kummer
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Tate
import OAI.NumberTheory.ShaAV.Statement.Points
import OAI.NumberTheory.Transcendence.Deep.Et.Along
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.MixedTate.AV.LineExt
import OAI.NumberTheory.Transcendence.Proofs.PeriodComparison
import SectionConjecture.AbelianVarieties.Tate
import SectionConjecture.Inputs.LogBound.Tate
import SectionConjecture.LogBound.Extension.Models

/-!
# Semisimplicity of the dual Tate module from degree-one cohomology

For the semisimplicity used in Proposition 11.1 (`eq:matrix`), apply the assembled
Mumford–Tate theorem to one smooth projective scheme in degree one.

* Identify the single summand in the Betti coordinates and pull invariant
  complements back to étale cohomology.
* Compare the two Tate modules on geometric points. The pullback of a division
  torsor along a semilinear automorphism acts contragrediently on the Kummer map.
* The Kummer embedding suffices to obtain invariant complements in the dual Tate
  module. Torsion descends to the relative algebraic closure, and annihilators
  transfer complements from the dual back to the original action.
-/

section

open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open scoped BigOperators

namespace SectionConjecture.Standard

local instance primeFact (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩

private theorem complementary_of_intertwines {k Γ V X : Type*}
    [Field k] [Monoid Γ] [AddCommGroup V] [Module k V] [AddCommGroup X] [Module k X]
    (ρ : Representation k Γ X) (hρ : ρ.IsSemisimpleRepresentation)
    (s : Γ → V →ₗ[k] V) (c : V ≃ₗ[k] X) (hc : ∀ τ v, ρ τ (c v) = c (s τ v))
    (W : Submodule k V) (hW : ∀ τ v, v ∈ W → s τ v ∈ W) :
    ∃ W' : Submodule k V, IsCompl W W' ∧ ∀ τ v, v ∈ W' → s τ v ∈ W' := by
  let W₀ : Subrepresentation ρ :=
    { toSubmodule := W.map c.toLinearMap
      apply_mem_toSubmodule := by
        intro τ x hx
        obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
        refine Submodule.mem_map.mpr ⟨s τ v, hW τ v hv, ?_⟩
        exact (hc τ v).symm }
  obtain ⟨Q, hQ⟩ := exists_isCompl W₀
  have hQ' : IsCompl W₀.toSubmodule Q.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule (disjoint_iff.mp hQ.disjoint)),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule (codisjoint_iff.mp hQ.codisjoint))⟩
  have he : W₀.toSubmodule.map c.symm.toLinearMap = W := by
    change (W.map c.toLinearMap).map c.symm.toLinearMap = W
    rw [← Submodule.map_comp]
    simp
  refine ⟨Q.toSubmodule.map c.symm.toLinearMap, he ▸ Submodule.isCompl_map c.symm hQ', ?_⟩
  intro τ v hv
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
  refine ⟨ρ τ x, Q.apply_mem_toSubmodule τ hx, ?_⟩
  change c.symm (ρ τ x) = s τ (c.symm x)
  apply c.injective
  rw [c.apply_symm_apply, ← hc, c.apply_symm_apply]

/-- On the base change of a smooth projective scheme over a number field,
the arithmetic degree-one étale cohomology action admits invariant complements. -/
theorem exists_semisimple_geometric_pullET {K : Type} [Field K] [NumberField K]
    (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (Z : SchFT L)
    (f : Z.X ⟶ Y.X) (pb : IsPullback f Z.π Y.π (Sp.map (algebraMap K L))) (p : Nat.Primes) :
    ∃ (g : Gal(L/K) → (Z.X ⟶ Z.X))
      (hg : ∀ τ, g τ ≫ Z.π = Z.π ≫ Sp.map (τ : Gal(L/K)).toRingHom),
      (∀ τ, g τ ≫ f = f) ∧
        ∀ W : Submodule ℚ_[p] ((Cell.single Z).ET p 1),
          (∀ τ v, v ∈ W → (Cell.Along.single _ (g τ) (hg τ)).pullET p 1 v ∈ W) →
          ∃ W' : Submodule ℚ_[p] ((Cell.single Z).ET p 1), IsCompl W W' ∧
            ∀ τ v, v ∈ W' → (Cell.Along.single _ (g τ) (hg τ)).pullET p 1 v ∈ W' := by
  classical
  let hMT := Claim.Theorem.assembled
  let cK := hMT.field K (IntermediateField.fg_top_iff.mpr inferInstance)
  obtain ⟨s⟩ := cK.embeds
  obtain ⟨t, ht⟩ := cK.extends_closure s L
  obtain ⟨m, ⟨r⟩⟩ := hMT.frames.fin (Cell.single Y) s 1
  obtain ⟨_, _, _, hall⟩ := cK.everywhere s Unit (fun _ ↦ Fin m) (fun _ ↦ Y)
    (fun _ ↦ hs) (fun _ ↦ hp) (fun _ ↦ 1) (fun _ ↦ r)
  obtain ⟨ρ, σ, hrep, hσ, hsucc⟩ := hall L t ht p
  obtain ⟨_, hrep'⟩ := hrep ()
  obtain ⟨b, _, hmat⟩ := hrep' Z f pb
  choose g hg hgf hmatrix using hmat
  refine ⟨g, hg, hgf, ?_⟩
  let d : (Σ _ : Unit, Fin m) ≃ Fin m := Equiv.uniqueSigma (fun _ : Unit ↦ Fin m)
  let c := b.equivFun.trans (LinearEquiv.funCongrLeft ℚ_[p] ℚ_[p] d)
  let T (τ : Gal(L/K)) := (Cell.Along.single _ (g τ) (hg τ)).pullET p 1
  apply complementary_of_intertwines (Groups.toRep σ) hsucc.2.1 T c
  intro τ v
  funext ⟨u, j⟩
  cases u
  change ((σ τ).val *ᵥ (fun I : Σ _ : Unit, Fin m ↦ b.equivFun v I.2)) ⟨(), j⟩ =
    b.equivFun (T τ v) j
  calc
    _ = ((ρ () τ).val *ᵥ b.equivFun v) j := by
      rw [hσ]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_unique,
        Matrix.blockDiagonal'_apply_eq]
    _ = _ := by
      rw [hmatrix]
      exact congrFun (LinearMap.toMatrix_mulVec_repr b b (T τ) v) j

end SectionConjecture.Standard

end

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

noncomputable section

variable {F L : Type} [Field F] [Field L] [Algebra F L]
  {A : AGp (Sp F)} {G : AGp (Sp L)}

/-- The action on rational points of a base change corresponding to a semilinear scheme
map over `Sp.map τ.toRingHom`. The point action uses the inverse on the coefficient field. -/
def Cart.galoisRatPt (a : Cart (Sp.map (algebraMap F L)) G A) (τ : Gal(L/F)) :
    G.ratPt →+ G.ratPt :=
  let e : G.ratPt ≃+ A.pt (Sp.pt (algebraMap F L)) :=
    a.pt (by rw [Sp.map_pt, Sp.toRingHom_pt]; rfl)
  let f := A.map τ.symm.toRingHom (s := Sp.pt (algebraMap F L)) (s' := Sp.pt (algebraMap F L))
    (by rw [Sp.pt_map]; exact congrArg Sp.pt (RingHom.ext τ.symm.commutes))
  e.symm.toAddMonoidHom.comp (f.comp e.toAddMonoidHom)

/-- A semilinear map over a Galois automorphism and over the original group commutes with
multiplication by natural numbers. It sends each rational translation to that by the
corresponding point under the inverse coefficient action. -/
theorem Cart.comm_galoisMultiplication_translation (a : Cart (Sp.map (algebraMap F L)) G A)
    (τ : Gal(L/F)) (g : G.alg.X ⟶ G.alg.X)
    (hg : g ≫ G.alg.π = G.alg.π ≫ Sp.map τ.toRingHom)
    (hgf : g ≫ a.alg.hom = a.alg.hom) :
    (∀ n : ℕ, (n : G.End).alg.hom ≫ g = g ≫ (n : G.End).alg.hom) ∧
      ∀ x : G.ratPt, (G.ratTranslation x).hom ≫ g =
        g ≫ (G.ratTranslation (a.galoisRatPt τ x)).hom := by
  let u := Sp.map (algebraMap F L)
  let v := Sp.map τ.toRingHom
  have hvu : v ≫ u = u := by
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext τ.commutes)
  have hv {R : Type} [CommRing R] (s : (Sp L).pt R) : u.pt (v.pt s) = u.pt s := by
    rw [← Scheme.pt.pt_comp, hvu]
  let ρ {R : Type} [CommRing R] (s : (Sp L).pt R) : G.pt s →+ G.pt (v.pt s) :=
    (a.pt (hv s)).symm.toAddMonoidHom.comp (a.pt rfl).toAddMonoidHom
  have hρcomp {R : Type} [CommRing R] (s : (Sp L).pt R) (x : G.pt s) :
      a.pt (hv s) (ρ s x) = a.pt rfl x := (a.pt (hv s)).apply_symm_apply _
  have hρval {R : Type} [CommRing R] (s : (Sp L).pt R) (x : G.pt s) :
      (ρ s x).val = g.pt x.val := by
    refine Scheme.pt.ext (a.alg.pb.hom_ext ?_ ?_)
    · change (a.alg.hom.pt (ρ s x).val).hom = (a.alg.hom.pt (g.pt x.val)).hom
      rw [← Scheme.pt.pt_comp, hgf]
      exact congrArg (fun y : A.pt (u.pt s) ↦ y.val.hom) (hρcomp s x)
    · change (G.alg.π.pt (ρ s x).val).hom = (G.alg.π.pt (g.pt x.val)).hom
      rw [AGp.pt.property, ← Scheme.pt.pt_comp, hg, Scheme.pt.pt_comp, AGp.pt.property]
  let e : G.ratPt ≃+ A.pt (Sp.pt (algebraMap F L)) :=
    a.pt (by rw [Sp.map_pt, Sp.toRingHom_pt]; rfl)
  have hσval (x : G.ratPt) : (e (a.galoisRatPt τ x)).val = (e x).val.map τ.symm.toRingHom := by
    have ht : (Sp.pt (algebraMap F L)).map τ.symm.toRingHom = Sp.pt (algebraMap F L) := by
      rw [Sp.pt_map]
      exact congrArg Sp.pt (RingHom.ext τ.symm.commutes)
    change (e (e.symm (A.map τ.symm.toRingHom ht (e x)))).val = _
    rw [e.apply_symm_apply, val_map]
  have hrat {R : Type} [CommRing R] (s : (Sp L).pt R) (x : G.ratPt) :
      ρ s (G.ratMap s x) = G.ratMap (v.pt s) (a.galoisRatPt τ x) := by
    apply (a.pt (hv s)).injective
    rw [hρcomp]
    apply AGp.pt.ext
    rw [a.pt_val, a.pt_val, val_ratMap, val_ratMap, Scheme.pt.pt_map, Scheme.pt.pt_map]
    change (e x).val.map s.toRingHom = (e (a.galoisRatPt τ x)).val.map (v.pt s).toRingHom
    have hcomp : (v.pt s).toRingHom.comp τ.symm.toRingHom = s.toRingHom := by
      change ((Sp.map τ.toRingHom).pt s).toRingHom.comp τ.symm.toRingHom = _
      rw [Sp.map_pt, Sp.toRingHom_pt]
      exact RingHom.ext fun y ↦ congrArg s.toRingHom (τ.apply_symm_apply y)
    rw [hσval, Scheme.pt.map_map, hcomp]
  constructor
  · intro n
    apply Scheme.Hom.ext_pt
    intro R _ x
    let s := G.alg.π.pt x
    let y : G.pt s := G.mkPt x rfl
    change ((n : G.End).alg.hom ≫ g).pt y.val = (g ≫ (n : G.End).alg.hom).pt y.val
    rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, alg_val, ← hρval, ← hρval, alg_val]
    simp only [natCast_pt, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, map_nsmul]
  · intro x
    apply Scheme.Hom.ext_pt
    intro R _ z
    let s := G.alg.π.pt z
    let y : G.pt s := G.mkPt z rfl
    change ((G.ratTranslation x).hom ≫ g).pt y.val =
      (g ≫ (G.ratTranslation (a.galoisRatPt τ x)).hom).pt y.val
    rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, pt_ratTranslation, ← hρval, ← hρval,
      pt_ratTranslation, map_add, hrat]

end
end OAI.NumberTheory.Transcendence.AGp

end

section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Deep Et Module
open OAI.AlgebraicGeometry.FunctionFieldBSD FFPoly
open scoped TensorProduct

namespace SectionConjecture.Standard

noncomputable section

variable {ℓ : ℕ} [Fact ℓ.Prime] {L : Type} [Field L] [IsAlgClosed L]
  {G : AGp (Sp L)} (hl : (ℓ : L) ≠ 0) (hG : G.Good)

local notation "t" => Tate.tower G.ratPt ℓ
local notation "D" => Dual ℤ_[ℓ] (Tate.T G.ratPt ℓ)

include hl hG in
private theorem tate_proj_surjective (n : ℕ) : Function.Surjective ((t).proj n) :=
  Tate.proj_surjective _ _ (surj_smul hG _ hl) _

private def reduceCharacter (χ : D) (n : ℕ) :
    {f : Tate.T G.ratPt ℓ →+ ZMod (ℓ ^ n) // ((t).proj n).toAddMonoidHom.ker ≤ f.ker} :=
  ⟨((ATower.base ℓ).proj n ∘ₗ ATower.baseLift ℓ ∘ₗ χ).toAddMonoidHom, by
    intro x hx
    obtain ⟨y, rfl⟩ := Tate.strict _ _ n x hx
    rw [AddMonoidHom.mem_ker, map_nsmul]
    exact (ATower.base ℓ).kill n _⟩

private def divisionCharacter (χ : D) (n : ℕ) : t n →+ ZMod (ℓ ^ n) :=
  AddMonoidHom.liftOfSurjective _ (tate_proj_surjective hl hG n) (reduceCharacter χ n)

private theorem divisionCharacter_apply (χ : D) (n : ℕ) (x : Tate.T G.ratPt ℓ) :
    divisionCharacter hl hG χ n (x n) = ATower.baseLift ℓ (χ x) n :=
  congrArg (fun u => u.val x)
    ((AddMonoidHom.liftOfSurjective _ (tate_proj_surjective hl hG n)).symm_apply_apply
      (reduceCharacter χ n))

include hl in
omit [IsAlgClosed L] [Fact ℓ.Prime] in
private theorem division_order_ne_zero (n : ℕ) : ((ℓ ^ n : ℕ) : L) ≠ 0 := by
  rw [Nat.cast_pow]
  exact pow_ne_zero _ hl

private theorem integralDivisionClass_apply (χ : D) (n : ℕ) :
    Kummer.integral hl hG χ n =
      (division hG (division_order_ne_zero hl n)).cl (divisionCharacter hl hG χ n) := rfl

private theorem integralDivisionClass_pull (g : G.alg.X ⟶ G.alg.X) (σ : G.ratPt →+ G.ratPt)
    (hsmul : ∀ n : ℕ, (n : G.End).alg.hom ≫ g = g ≫ (n : G.End).alg.hom)
    (htr : ∀ x : G.ratPt,
      (G.ratTranslation x).hom ≫ g = g ≫ (G.ratTranslation (σ x)).hom)
    (χ : D) :
    Kummer.integral hl hG ((Tate.towerMap ℓ σ).lim.dualMap χ) =
      pullZ ℓ 1 g (Kummer.integral hl hG χ) := by
  apply ATower.Lim.ext
  intro n
  let u := Tate.towerMap ℓ σ
  let C := division hG (division_order_ne_zero hl n)
  change Kummer.integral hl hG (u.lim.dualMap χ) n =
    (pull _ g).H 1 (Kummer.integral hl hG χ n)
  rw [integralDivisionClass_apply, integralDivisionClass_apply]
  rw [← Deck.cl_pull C C (u.f n) g g (hsmul _) (fun x ↦ htr x)]
  congr 1
  apply AddMonoidHom.ext
  rintro x
  obtain ⟨x, rfl⟩ := tate_proj_surjective hl hG n x
  rw [ATower.proj_apply, divisionCharacter_apply]
  exact (divisionCharacter_apply hl hG χ n (u.lim x)).symm

omit [IsAlgClosed L] in
private theorem tate_isBaseChange : IsBaseChange ℚ_[ℓ] (t).toRat := TensorProduct.isBaseChange ..

private def dualTateBaseChange :
    (ℚ_[ℓ] ⊗[ℤ_[ℓ]] D) ≃ₗ[ℚ_[ℓ]] Dual ℚ_[ℓ] (Tate.V G.ratPt ℓ) :=
  have := Tate.finiteT _ _ (finite_torsion hG (Sp.pt (.id L)) hl)
  have := Tate.freeT _ _ (finite_torsion hG (Sp.pt (.id L)) hl)
  (tate_isBaseChange (ℓ := ℓ) (G := G)).toDualBaseChange

private theorem dualTateBaseChange_tmul (q : ℚ_[ℓ]) (χ : D) (x : Tate.T G.ratPt ℓ) :
    dualTateBaseChange hl hG (q ⊗ₜ χ) ((t).toRat x) = q * algebraMap ℤ_[ℓ] ℚ_[ℓ] (χ x) := by
  have := Tate.finiteT _ _ (finite_torsion hG (Sp.pt (.id L)) hl)
  have := Tate.freeT _ _ (finite_torsion hG (Sp.pt (.id L)) hl)
  exact IsBaseChange.toDualBaseChange_tmul (tate_isBaseChange (ℓ := ℓ) (G := G)) ..

include hl hG in
/-- Division torsors embed the rational dual Tate module into étale `H¹`, equivariantly
for scheme maps compatible with multiplication and translations. -/
theorem exists_equivariant_kummer_embedding :
    ∃ j : Dual ℚ_[ℓ] (Tate.V G.ratPt ℓ) →ₗ[ℚ_[ℓ]] cohomQ G.alg.X ℓ 1,
      Function.Injective j ∧
        ∀ (g : G.alg.X ⟶ G.alg.X) (σ : G.ratPt →+ G.ratPt),
          (∀ n : ℕ, (n : G.End).alg.hom ≫ g = g ≫ (n : G.End).alg.hom) →
          (∀ x : G.ratPt,
            (G.ratTranslation x).hom ≫ g = g ≫ (G.ratTranslation (σ x)).hom) →
          ∀ χ, j ((Tate.map ℓ σ).dualMap χ) = pullQ ℓ 1 g (j χ) := by
  let e := dualTateBaseChange hl hG
  refine ⟨Kummer.rational hl hG, Kummer.rational_inj hl hG, ?_⟩
  intro g σ hsmul htr χ
  have hj (q : ℚ_[ℓ]) (ψ : D) :
      Kummer.rational hl hG (e (q ⊗ₜ ψ)) = q ⊗ₜ Kummer.integral hl hG ψ := by
    change (Kummer.integral hl hG).baseChange ℚ_[ℓ] (e.symm (e (q ⊗ₜ ψ))) = _
    rw [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
  obtain ⟨χ, rfl⟩ := e.surjective χ
  induction χ using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul q χ =>
    have he : (Tate.map ℓ σ).dualMap (e (q ⊗ₜ χ)) =
        e (q ⊗ₜ (Tate.towerMap ℓ σ).lim.dualMap χ) := by
      apply LinearMap.ext
      intro x
      obtain ⟨r, x, rfl⟩ := ATower.exists_smul_toRat _ x
      rw [map_smul, map_smul, LinearMap.dualMap_apply, Tate.map_toRat]
      dsimp only [e]
      rw [dualTateBaseChange_tmul, dualTateBaseChange_tmul]
      rfl
    rw [he, hj, hj, integralDivisionClass_pull hl hG g σ hsmul htr]
    exact (ATower.Hom.rat_tmul ..).symm

end
end SectionConjecture.Standard

end

section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Deep
open OAI.AlgebraicGeometry.FunctionFieldBSD

open scoped TensorProduct

namespace SectionConjecture.Standard

section

open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.NumberTheory.Transcendence.Modularity

private noncomputable def tateModuleIntegralEquiv (G : Type*) [AddCommGroup G] (ℓ : ℕ) [Fact ℓ.Prime] :
    TauCeti.TateModule ℓ G ≃ₗ[ℤ_[ℓ]] Tate.T G ℓ where
  toFun x :=
    { val := fun n ↦ ⟨TauCeti.TateModule.proj n x,
        AddSubgroup.torsionBy.nsmul_iff.mp (TauCeti.TateModule.proj n x).property⟩
      compat := fun h ↦
        Subtype.ext (TauCeti.TateModule.coe_proj_eq_pow_sub_nsmul x h).symm }
  invFun x := TauCeti.TateModule.mk
    (fun n ↦ ⟨x n, AddSubgroup.torsionBy.nsmul_iff.mpr (x n).property⟩)
    (fun n ↦ Subtype.ext (by
      have hn : n.succ - n = 1 := by omega
      simpa only [Tate.down_val, TauCeti.tateModuleTransition_apply, hn, pow_one] using
        congrArg Subtype.val (x.compat (Nat.le_succ n))))
  left_inv x := TauCeti.TateModule.ext fun n ↦ rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    apply (Tate.limEquiv G ℓ).injective
    rw [map_smul]
    apply TateModule.ext
    intro n
    rw [TateModule.smul_ev]
    change (TauCeti.TateModule.proj n (a • x) : G) =
      (PadicInt.toZModPow n a).val • (TauCeti.TateModule.proj n x : G)
    rw [TauCeti.TateModule.proj_smul, TauCeti.TateModule.coe_zmod_smul]

/-- The rationalizations of the TauCeti and OAI Tate modules on the same abelian group
are linearly equivalent by identification of their compatible torsion points. -/
noncomputable def tateModuleRatEquiv (G : Type*) [AddCommGroup G] (ℓ : ℕ) [Fact ℓ.Prime] :
    (ℚ_[ℓ] ⊗[ℤ_[ℓ]] TauCeti.TateModule ℓ G) ≃ₗ[ℚ_[ℓ]] Tate.V G ℓ :=
  (tateModuleIntegralEquiv G ℓ).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _

/-- The Tate module comparison intertwines the maps induced by an additive homomorphism. -/
theorem tateModuleRatEquiv_map {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (ℓ : ℕ) [Fact ℓ.Prime] (f : G →+ H) :
    (tateModuleRatEquiv H ℓ).toLinearMap.comp
      ((TauCeti.TateModule.mapLinearMap f).baseChange ℚ_[ℓ]) =
      (Tate.map ℓ f).comp (tateModuleRatEquiv G ℓ).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro q x
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
    tateModuleRatEquiv, LinearEquiv.baseChange_tmul, Tate.map_tmul]
  rfl

end

noncomputable section

variable {F L : Type} [Field F] [Field L] [Algebra F L]

attribute [local implicit_reducible] SFT.forget in
/-- Compatibility of arithmetic pullback with the single-scheme cohomology used for
the Kummer map in the proof of Faltings semisimplicity. -/
theorem singleETX_pull {S : Scheme.{0}} {u : S ⟶ S} {X : SFT S}
    (f : X.X ⟶ X.X) (hf : f ≫ X.π = X.π ≫ u)
    (ℓ : ℕ) [Fact ℓ.Prime] (x : (Cell.single X).ET ℓ 1) :
    Cell.singleETX (SFT.forget S) ℓ 1 X ((Cell.Along.single u f hf).pullET ℓ 1 x) =
      Et.pullQ ℓ 1 f (Cell.singleETX (SFT.forget S) ℓ 1 X x) := by
  have eq := Cell.Along.singleEtTowerX_pullEtTower ℓ 1 f hf
  have r := congrArg ATower.Hom.rat eq
  rw [ATower.Hom.comp_rat, ATower.Hom.comp_rat] at r
  exact DFunLike.congr_fun r x

open LogBound.FixedField LogBound.Vertical

/-- Change from the rational Tate module on the geometric group scheme to the module
on the original abelian variety. The point identification intertwines the two actions. -/
theorem exists_equivariant_tateEquiv {P : Type} [AddCommGroup P] {A : SAV.AbVar F}
    (ℓ : ℕ) [Fact ℓ.Prime] (e : P ≃+ A.Point L)
    (ρ : Gal(L/F) → (P →+ P))
    (hρ : ∀ τ x, e (ρ τ x) = A.map τ.symm.toAlgHom (e x)) :
    ∃ E : Tate.V P ℓ ≃ₗ[ℚ_[ℓ]] V A L ℓ, ∀ (τ : Gal(L/F)) x,
      E (Tate.map ℓ (ρ τ) x) = linear A L ℓ (A.map τ.symm.toAlgHom) (E x) := by
  let f := Tate.map ℓ e.toAddMonoidHom
  let g := Tate.map ℓ e.symm.toAddMonoidHom
  have inv {P Q : Type} [AddCommGroup P] [AddCommGroup Q] (a : P ≃+ Q) :
      (Tate.map ℓ a.toAddMonoidHom).comp (Tate.map ℓ a.symm.toAddMonoidHom) = LinearMap.id := by
    rw [← Tate.map_comp, show a.toAddMonoidHom.comp a.symm.toAddMonoidHom = AddMonoidHom.id Q
      from AddMonoidHom.ext fun x => a.apply_symm_apply x, Tate.map_id]
  let i : Tate.V P ℓ ≃ₗ[ℚ_[ℓ]] Tate.V (A.Point L) ℓ :=
    LinearEquiv.ofLinearMap f g (inv e) (inv e.symm)
  let d := tateModuleRatEquiv (A.Point L) ℓ
  refine ⟨i.trans d.symm, fun τ x ↦ ?_⟩
  apply d.injective
  change d (d.symm (f (Tate.map ℓ (ρ τ) x))) =
    d (linear A L ℓ (A.map τ.symm.toAlgHom) (d.symm (f x)))
  have hn := LinearMap.congr_fun (tateModuleRatEquiv_map ℓ (A.map τ.symm.toAlgHom))
    (d.symm (f x))
  rw [d.apply_symm_apply]
  refine Eq.trans ?_ hn.symm
  change _ = Tate.map ℓ (A.map τ.symm.toAlgHom) (d (d.symm (f x)))
  rw [d.apply_symm_apply]
  exact Tate.map_comm ℓ (hρ τ) x

/-- The arithmetic automorphism of the original points is inverse to the
semilinear action of a scheme automorphism over the corresponding map on fields. -/
theorem exists_action_equiv (A : SAV.AbVar F) {G : AGp (Sp L)}
    (a : AGp.Cart (Sp.map (algebraMap F L)) G (model A)) (ℓ : ℕ) [Fact ℓ.Prime] :
    let e : G.ratPt ≃+ (model A).pt (base F L) :=
      a.pt (by rw [Sp.map_pt, Sp.toRingHom_pt]; rfl)
    let ρ (τ : Gal(L/F)) := e.symm.toAddMonoidHom.comp
      (((model A).map τ.symm.toRingHom (base_map τ.symm.toAlgHom)).comp e.toAddMonoidHom)
    ∃ E : Tate.V G.ratPt ℓ ≃ₗ[ℚ_[ℓ]] V A L ℓ, ∀ (τ : Gal(L/F)) x,
      E (Tate.map ℓ (ρ τ) x) = linear A L ℓ (A.map τ.symm.toAlgHom) (E x) := by
  intro e ρ
  refine exists_equivariant_tateEquiv ℓ (e.trans (points A L).symm) ρ ?_
  intro τ x
  change (points A L).symm
    (e (e.symm ((model A).map _ (base_map τ.symm.toAlgHom) (e x)))) = _
  rw [e.apply_symm_apply]
  exact points_symm A τ.symm.toAlgHom (e x)

end
end SectionConjecture.Standard

end

section

namespace SectionConjecture.LogBound.FixedField

open SAV TauCeti
open scoped TensorProduct

variable {F L K : Type} [Field F] [CharZero F] [Field L] [Field K] [Algebra F L] [Algebra F K]

/-- Every automorphism of the relative algebraic closure extends to the larger algebraically
closed field. This compares the two conventions for the Galois action in (11.4) (`eq:matrix`). -/
theorem surjective_restrict_algebraicClosure [IsAlgClosed K] :
    Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := K) (algebraicClosure F K)) := by
  intro σ
  let D := algebraicClosure F K
  have hD : Algebra.trdeg F D < Cardinal.aleph0 := by
    rw [trdeg_eq_zero]
    exact Cardinal.aleph0_pos
  obtain ⟨τ, hτ⟩ := OAI.NumberTheory.Transcendence.Fields.exists_extend
    (D.val.comp σ.toAlgHom) (.inl hD)
  refine ⟨τ, AlgEquiv.ext fun x ↦ Subtype.ext ?_⟩
  exact (AlgEquiv.restrictNormal_commutes τ D x).trans (hτ x)

/-- Torsion descends from an overfield to an algebraically closed field, and the unique
descents of the torsion coordinates are compatible with the transition maps. -/
noncomputable def integralTateEquivOfAlgClosed [IsAlgClosed L] (A : AbVar F)
    (ℓ : ℕ) [Fact ℓ.Prime] (i : L →ₐ[F] K) :
    TateModule ℓ (A.Point L) ≃ₗ[ℤ_[ℓ]] TateModule ℓ (A.Point K) := by
  classical
  refine LinearEquiv.ofBijective (TateModule.mapLinearMap (A.map i)) ⟨?_, ?_⟩
  · intro x y he
    refine TateModule.ext fun n ↦ Subtype.ext (A.map_injective i ?_)
    exact congrArg (fun z : TateModule ℓ (A.Point K) ↦ (TateModule.proj n z).val) he
  · intro x
    have hex (n : ℕ) : ∃ y : TateModuleLevel ℓ (A.Point L) n,
        A.map i y.val = (TateModule.proj n x).val := by
      obtain ⟨y, hy, hy'⟩ := PowAPI.desc A (pow_pos (Fact.out : ℓ.Prime).pos n) i
        (TateModule.proj n x).val
        (AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n x).property)
      exact ⟨⟨y, AddSubgroup.torsionBy.nsmul_iff.mpr hy⟩, hy'⟩
    choose y hy using hex
    have hyc (n : ℕ) : tateModuleTransition ℓ (A.Point L) n (y (n + 1)) = y n := by
      apply Subtype.ext
      apply A.map_injective i
      change A.map i (ℓ • (y (n + 1)).val) = A.map i (y n).val
      rw [map_nsmul, hy (n + 1), hy n]
      exact congrArg Subtype.val (TateModule.proj_succ x n)
    exact ⟨TateModule.mk y hyc, TateModule.ext fun n ↦ Subtype.ext (hy n)⟩

/-- Extending an algebraically closed field does not change the rational Tate module
in (11.4) (`eq:matrix`). -/
noncomputable def tateEquivOfAlgClosed [IsAlgClosed L] (A : AbVar F)
    (ℓ : ℕ) [Fact ℓ.Prime] (i : L →ₐ[F] K) : V A L ℓ ≃ₗ[ℚ_[ℓ]] V A K ℓ :=
  (integralTateEquivOfAlgClosed A ℓ i).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _

/-- The extension isomorphism on rational Tate modules intertwines compatible
automorphisms of the fields. -/
theorem tateEquivOfAlgClosed_intertwines [IsAlgClosed L] (A : AbVar F)
    (ℓ : ℕ) [Fact ℓ.Prime] (i : L →ₐ[F] K) (σ : L ≃ₐ[F] L) (τ : K ≃ₐ[F] K)
    (h : i.comp σ.toAlgHom = τ.toAlgHom.comp i) (x : V A L ℓ) :
    tateEquivOfAlgClosed A ℓ i (linear A L ℓ (A.map σ.toAlgHom) x) =
      linear A K ℓ (A.map τ.toAlgHom) (tateEquivOfAlgClosed A ℓ i x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    change r ⊗ₜ[ℤ_[ℓ]]
      (TateModule.mapLinearMap (A.map i) (TateModule.mapLinearMap (A.map σ.toAlgHom) x)) =
        r ⊗ₜ[ℤ_[ℓ]]
          (TateModule.mapLinearMap (A.map τ.toAlgHom) (TateModule.mapLinearMap (A.map i) x))
    apply congrArg (fun y ↦ r ⊗ₜ[ℤ_[ℓ]] y)
    refine TateModule.ext fun n ↦ Subtype.ext ?_
    change A.map i (A.map σ.toAlgHom (TateModule.proj n x).val) =
      A.map τ.toAlgHom (A.map i (TateModule.proj n x).val)
    rw [← A.map_comp, ← A.map_comp, h]

/-- Over any algebraically closed overfield, the rational Tate representation is obtained
from the relative algebraic closure by restriction of automorphisms. -/
theorem exists_tateEquiv_restrict_algebraicClosure [IsAlgClosed K] (A : AbVar F)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    let D := algebraicClosure F K
    ∃ e : V A D ℓ ≃ₗ[ℚ_[ℓ]] V A K ℓ, ∀ (σ : K ≃ₐ[F] K) (x : V A D ℓ),
      e (linear A D ℓ (A.map (AlgEquiv.restrictNormalHom D σ).toAlgHom) x) =
        linear A K ℓ (A.map σ.toAlgHom) (e x) := by
  intro D
  have : IsAlgClosed D := IsAlgClosure.isAlgClosed F
  refine ⟨tateEquivOfAlgClosed A ℓ D.val, fun σ x ↦
    tateEquivOfAlgClosed_intertwines A ℓ D.val _ σ ?_ x⟩
  exact AlgHom.ext fun y ↦ AlgEquiv.restrictNormal_commutes σ D y

/-- Stable complements for the dual rational Tate representation over the relative algebraic
closure give stable complements over the larger algebraically closed field. The dual action
is given by precomposition, and stability under the whole group also covers its inverses. -/
theorem stable_dual_complements_of_algebraicClosure [IsAlgClosed K] (A : AbVar F)
    (ℓ : ℕ) [Fact ℓ.Prime]
    (h : let D := algebraicClosure F K
      ∀ U : Submodule ℚ_[ℓ] (Module.Dual ℚ_[ℓ] (V A D ℓ)),
        (∀ (σ : D ≃ₐ[F] D) x, x ∈ U → (linear A D ℓ (A.map σ.toAlgHom)).dualMap x ∈ U) →
          ∃ W, IsCompl U W ∧ ∀ (σ : D ≃ₐ[F] D) x, x ∈ W →
            (linear A D ℓ (A.map σ.toAlgHom)).dualMap x ∈ W)
    (U : Submodule ℚ_[ℓ] (Module.Dual ℚ_[ℓ] (V A K ℓ)))
    (hU : ∀ (σ : K ≃ₐ[F] K) x, x ∈ U → (linear A K ℓ (A.map σ.toAlgHom)).dualMap x ∈ U) :
    ∃ W, IsCompl U W ∧ ∀ (σ : K ≃ₐ[F] K) x, x ∈ W →
      (linear A K ℓ (A.map σ.toAlgHom)).dualMap x ∈ W := by
  let D := algebraicClosure F K
  obtain ⟨e, he⟩ := exists_tateEquiv_restrict_algebraicClosure (K := K) A ℓ
  let E := e.dualMap
  let Q := Submodule.orderIsoMapComap E
  have hE (σ : K ≃ₐ[F] K) (x : Module.Dual ℚ_[ℓ] (V A K ℓ)) :
      E ((linear A K ℓ (A.map σ.toAlgHom)).dualMap x) =
        (linear A D ℓ (A.map (AlgEquiv.restrictNormalHom D σ).toAlgHom)).dualMap (E x) := by
    apply LinearMap.ext
    intro z
    exact congrArg x (he σ z).symm
  have hQU : ∀ (σ : D ≃ₐ[F] D) x, x ∈ Q U →
      (linear A D ℓ (A.map σ.toAlgHom)).dualMap x ∈ Q U := by
    intro σ x hx
    obtain ⟨τ, rfl⟩ := surjective_restrict_algebraicClosure (F := F) (K := K) σ
    change x ∈ U.map E.toLinearMap at hx
    obtain ⟨y, hy, rfl⟩ := hx
    change (linear A D ℓ (A.map (AlgEquiv.restrictNormalHom D τ).toAlgHom)).dualMap (E y) ∈
      U.map E.toLinearMap
    rw [← hE]
    exact ⟨_, hU τ y hy, rfl⟩
  obtain ⟨W, hW, hWstab⟩ := h (Q U) hQU
  refine ⟨Q.symm W, Q.isCompl_iff.mpr (by rw [Q.apply_symm_apply]; exact hW), ?_⟩
  intro σ x hx
  change E x ∈ W at hx
  change E ((linear A K ℓ (A.map σ.toAlgHom)).dualMap x) ∈ W
  rw [hE]
  exact hWstab _ _ hx

end SectionConjecture.LogBound.FixedField

end

section

namespace SectionConjecture.Standard

/-- Invariant complements for the transposed action give semisimplicity over the algebra
of the original action. This transfers the dual cohomological semisimplicity to the module
used in (11.4) (`eq:matrix`). -/
theorem isSemisimpleModule_adjoin_of_dual_invariant_complements
    {k V G : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : G → Module.End k V)
    (h : ∀ S : Submodule k (Module.Dual k V),
      (∀ g x, x ∈ S → (ρ g).dualMap x ∈ S) →
        ∃ T : Submodule k (Module.Dual k V),
          IsCompl S T ∧ (∀ g x, x ∈ T → (ρ g).dualMap x ∈ T)) :
    IsSemisimpleModule (Algebra.adjoin k (Set.range ρ)) V := by
  let A := Algebra.adjoin k (Set.range ρ)
  change IsSemisimpleModule A V
  rw [isSemisimpleModule_iff, complementedLattice_iff]
  intro P
  let S := P.restrictScalars k
  have hS (g : G) (x : Module.Dual k V) (hx : x ∈ S.dualAnnihilator) :
      (ρ g).dualMap x ∈ S.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator] at hx ⊢
    intro v hv
    let a : A := ⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩
    exact hx (a • v) (P.smul_mem a hv)
  obtain ⟨T, hST, hT⟩ := h S.dualAnnihilator hS
  let U := T.dualCoannihilator
  have hU (f : Module.End k V) (hf : f ∈ A) : ∀ v ∈ U, f v ∈ U := by
    refine Algebra.adjoin_induction (p := fun f _ ↦ ∀ v ∈ U, f v ∈ U) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨g, rfl⟩ v hv
      exact (Submodule.mem_dualCoannihilator _).mpr fun x hx ↦
        (Submodule.mem_dualCoannihilator v).mp hv _ (hT g x hx)
    · intro a v hv
      rw [Module.algebraMap_end_apply]
      exact U.smul_mem a hv
    · intro f g _ _ hf hg v hv
      exact U.add_mem (hf v hv) (hg v hv)
    · intro f g _ _ hf hg v hv
      exact hf (g v) (hg v hv)
  let Q : Submodule A V :=
    { carrier := U
      zero_mem' := U.zero_mem
      add_mem' := U.add_mem
      smul_mem' := fun f v hv ↦ hU f.val f.property v hv }
  refine ⟨Q, (Submodule.isCompl_restrictScalars_iff k).mp ?_⟩
  change IsCompl S U
  let e := Subspace.orderIsoFiniteDimensional (K := k) (V := V)
  have he : IsCompl (e S) (OrderDual.toDual T) := hST.dual
  have hc := e.symm.isCompl he
  rwa [e.symm_apply_apply] at hc

end SectionConjecture.Standard

end

section

namespace SectionConjecture.Standard

/-- An equivariant embedding pulls invariant complements back to the source.
This is the subrepresentation step for the Kummer map used in (11.4) (`eq:matrix`). -/
theorem invariant_complements_of_injective {k V W G : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : G → Module.End k V) (σ : G → Module.End k W)
    (j : V →ₗ[k] W) (hj : Function.Injective j) (he : ∀ g x, j (ρ g x) = σ g (j x))
    (h : ∀ S : Submodule k W, (∀ g x, x ∈ S → σ g x ∈ S) →
      ∃ T : Submodule k W, IsCompl S T ∧ (∀ g x, x ∈ T → σ g x ∈ T))
    (S : Submodule k V) (hs : ∀ g x, x ∈ S → ρ g x ∈ S) :
    ∃ T : Submodule k V, IsCompl S T ∧ (∀ g x, x ∈ T → ρ g x ∈ T) := by
  obtain ⟨T, hc, ht⟩ := h (S.map j) (by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨ρ g x, hs g x hx, he g x⟩)
  refine ⟨T.comap j, ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩, ?_⟩
  · intro x hx hx'
    apply hj
    rw [map_zero]
    exact Submodule.disjoint_def.mp hc.disjoint (j x) (Submodule.mem_map_of_mem hx) hx'
  · refine eq_top_iff.mpr fun x _ ↦ ?_
    have hm : j x ∈ S.map j ⊔ T := by rw [codisjoint_iff.mp hc.codisjoint]; trivial
    obtain ⟨_, ⟨z, hz, rfl⟩, w, hw, hzw⟩ := Submodule.mem_sup.mp hm
    refine Submodule.mem_sup.mpr ⟨z, hz, x - z, ?_, add_sub_cancel ..⟩
    rw [Submodule.mem_comap, map_sub, ← hzw, add_sub_cancel_left]
    exact hw
  · intro g x hx
    rw [Submodule.mem_comap, he]
    exact ht g _ hx

end SectionConjecture.Standard

end

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.Standard

open LogBound.FixedField LogBound.Vertical

attribute [local implicit_reducible] SFT.forget in
set_option maxHeartbeats 400000 in
/-- The subrepresentation of degree-one cohomology on the dual rational Tate module.
A semilinear scheme automorphism over `τ` induces the inverse action on geometric
points, hence pullback acts by precomposition with `τ⁻¹`. -/
theorem dual_tate_invariant_complements {F L : Type} [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsAlgClosure F L] (A : SAV.AbVar F)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (S : Submodule ℚ_[ℓ] (Module.Dual ℚ_[ℓ] (V A L ℓ)))
    (hs : ∀ (σ : Gal(L/F)) x, x ∈ S → (linear A L ℓ (A.map σ.toAlgHom)).dualMap x ∈ S) :
    ∃ T, IsCompl S T ∧ ∀ (σ : Gal(L/F)) x, x ∈ T →
      (linear A L ℓ (A.map σ.toAlgHom)).dualMap x ∈ T := by
  let G := (model A).baseChange (Sp.map (algebraMap F L))
  let a : AGp.Cart (Sp.map (algebraMap F L)) G (model A) :=
    (model A).cart (Sp.map (algebraMap F L))
  have hG : G.Good := (model_abVar A).toGood.baseChange _
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  obtain ⟨g, hg, hgf, hstable⟩ :=
    exists_semisimple_geometric_pullET (model A).alg (model_abVar A).toGood.smooth
      (model_abVar A).projective L G.alg a.alg.hom a.alg.pb ⟨ℓ, hℓ.out⟩
  obtain ⟨E, hE⟩ := exists_action_equiv A a ℓ
  obtain ⟨j, hj, hj'⟩ := exists_equivariant_kummer_embedding
    (show (ℓ : L) ≠ 0 from Nat.cast_ne_zero.mpr hℓ.out.ne_zero) hG
  let b : (Cell.single G.alg).ET ℓ 1 ≃ₗ[ℚ_[ℓ]] Et.cohomQ G.alg.X ℓ 1 :=
    Cell.singleETX (SFT.forget (Sp L)) ℓ 1 G.alg
  let i := b.symm.toLinearMap ∘ₗ j ∘ₗ E.dualMap.toLinearMap
  have hi : Function.Injective i := b.symm.injective.comp (hj.comp E.dualMap.injective)
  let ρ (τ : Gal(L/F)) := (linear A L ℓ (A.map τ.symm.toAlgHom)).dualMap
  let π (τ : Gal(L/F)) := (Cell.Along.single _ (g τ) (hg τ)).pullET ℓ 1
  have he (τ : Gal(L/F)) (x : Module.Dual ℚ_[ℓ] (V A L ℓ)) : i (ρ τ x) = π τ (i x) := by
    obtain ⟨hm, ht⟩ := a.comm_galoisMultiplication_translation τ (g τ) (hg τ) (hgf τ)
    have hχ : E.dualMap (ρ τ x) = (Tate.map ℓ (a.galoisRatPt τ)).dualMap (E.dualMap x) := by
      exact LinearMap.ext fun t ↦ congrArg x (hE τ t).symm
    apply b.injective
    refine Eq.trans ?_ (singleETX_pull (g τ) (hg τ) ℓ (i x)).symm
    change b (b.symm (j (E.dualMap (ρ τ x)))) =
      Et.pullQ ℓ 1 (g τ) (b (b.symm (j (E.dualMap x))))
    rw [b.apply_symm_apply, b.apply_symm_apply, hχ, hj' _ _ hm ht]
  obtain ⟨T, hc, hT⟩ := invariant_complements_of_injective ρ π i hi he hstable S
    (fun τ ↦ hs τ.symm)
  exact ⟨T, hc, fun σ ↦ hT σ.symm⟩

end SectionConjecture.Standard
