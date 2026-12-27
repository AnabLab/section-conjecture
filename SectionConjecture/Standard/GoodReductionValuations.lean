import SectionConjecture.Foundations.CpExtensions
import SectionConjecture.AbelianVarieties.SpecialResidue
import SectionConjecture.Standard.ConnectedEtale
import SectionConjecture.Standard.WeilPairing
import SectionConjecture.Curves.Places
import SectionConjecture.Foundations.AbelJacobiSystem
import SectionConjecture.Foundations.AbVarBridge
import SectionConjecture.Foundations.IntSubringDVR
import SectionConjecture.Standard.NeronOggShafarevich
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Valuations of function fields over `ℂ_p` and their residue fields (S1 of Lemma 4.1, #870)

The language of S1 of the plan for Lemma 4.1 (`lem:splitgood`, #716 and #868). The draft's §3
(`metrodisks.tex`) computes the stable reduction of a cyclic cover `D` of a curve with good
reduction through type-II points: valuations of the function field of `D` over `ℂ_p` and their
residue fields. S1 itself, which turns such valuations into good reduction of the Jacobian, is
`exists_goodModel_specialFibre_splitting` (`Standard/CompactTypeJacobian.lean`), proved by normal
models.

* `residueAlgebra hw`: `κ(w)` as an algebra over `κ = 𝒪_{ℂ_p}/𝔪`, for `w` over `𝒪_{ℂ_p}`.
* `funFieldPRank hF p`: the `p`-rank of a function field `F` over an algebraically closed field,
  the `ℤ_p`-rank of `T_p Pic⁰(F)`. It is the same invariant as `GoodModel.pRank`.
* `IsDefinedOver E F_E w hw`: `e(w|_{F_E} | E) = 1`, and `κ(w)` is generated over `κ` by
  `κ(w|_{F_E})`.
* `tateCongr`: Tate modules of isomorphic groups.

Searched Mathlib, TauCeti and OAI: TauCeti has stable models over DVRs
(`Curves/StableReduction`), but none has Jacobians of semistable curves, Néron models or
skeleta of analytic curves.
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory IsLocalRing TauCeti TauCeti.AlgebraicGeometry CpExt
open OAI.NumberTheory.Transcendence

variable {p : ℕ} [Fact p.Prime]

/-! ### Residue fields over `𝔽̄_p` -/

section Residue

variable {F : Type} [Field F] [Algebra ℂ_[p] F]

/-- `κ = 𝒪_{ℂ_p}/𝔪` is algebraically closed, since `ℂ_p` is. -/
instance isAlgClosed_residueField_padicComplexInt :
    IsAlgClosed (ResidueField (PadicComplexInt p)) :=
  (Deep.aic_val (PadicComplexInt p)).residueField

/-- `𝒪_{ℂ_p} → w` is local for `w` over `𝒪_{ℂ_p}`. -/
theorem isLocalHom_integralMap {w : ValuationSubring F}
    (hw : w.comap (algebraMap ℂ_[p] F) = PadicComplexInt p) :
    IsLocalHom (integralMap hw) :=
  (RZ.local_iff (algebraMap ℂ_[p] F) (integralMap hw) (fun _ => rfl)).mpr hw

/-- **`κ(w)` as an algebra over `κ = 𝒪_{ℂ_p}/𝔪`**, for a valuation subring `w` of `F` lying over
`𝒪_{ℂ_p}`. -/
abbrev residueAlgebra {w : ValuationSubring F}
    (hw : w.comap (algebraMap ℂ_[p] F) = PadicComplexInt p) :
    Algebra (ResidueField (PadicComplexInt p)) (ResidueField w) :=
  haveI := isLocalHom_integralMap hw
  (ResidueField.map (integralMap hw)).toAlgebra

end Residue

/-! ### The `p`-rank of a function field -/

section PRank

variable {κ L : Type} [Field κ] [IsAlgClosed κ] [Field L] [Algebra κ L]

variable (p) in
/-- **The `p`-rank of a function field** `L` over an algebraically closed field `κ`: the
`ℤ_p`-rank of the Tate module of `Pic⁰(L) = J(κ)`, `J` the Jacobian of the curve with function
field `L`. When `p = char κ` this is the `f` with `J[p](κ) ≅ (ℤ/p)^f`. It is the invariant
`GoodModel.pRank` of the special fibre, computed on the function field. -/
def funFieldPRank (hL : TauCeti.IsFunctionField κ L) : ℕ :=
  Module.finrank ℤ_[p] (TateModule p (WeilPairing.Pic0 hL))

end PRank

/-! ### Valuations defined over a finite extension -/

section DefinedOver

variable {k : Type} [Field k] [Algebra k ℂ_[p]] {E : IntermediateField k ℂ_[p]}
  {FE : Type} [Field FE] [Algebra E FE]
  {F : Type} [Field F] [Algebra ℂ_[p] F] [Algebra FE F] [IsScalarTower E FE F]

variable (E FE) in
/-- **`w` is defined over `E`**, for a valuation subring `w` of `F = Frac(F_E ⊗_E ℂ_p)` lying
over `𝒪_{ℂ_p}`, with restriction `w' = w ∩ F_E`:
* `e(w'|E) = 1`: every value of `w` on `F_Eˣ` is a value on `Eˣ`;
* `κ(w)` is generated, as a field over `κ = 𝒪_{ℂ_p}/𝔪`, by the residues of `w'`.

For the Gauss point of a disk `D(c, r)` with `c ∈ O_E` and `r ∈ ‖Eˣ‖` both hold. They make the
inertia group of `E` fix `w` and act trivially on `κ(w)`.

`E` acts on `F` through `ℂ_p` (Mathlib's `Algebra E F` for an intermediate field `E` of `ℂ_p`),
and `[IsScalarTower E FE F]` says that `F_E → F` is compatible with it. There is deliberately no
`[Algebra E F]` binder: it would be a second, unconstrained action next to Mathlib's (#1141). -/
def IsDefinedOver (w : ValuationSubring F)
    (hw : w.comap (algebraMap ℂ_[p] F) = PadicComplexInt p) : Prop :=
  (∀ x : FE, x ≠ 0 → ∃ c : E,
    w.valuation (algebraMap FE F x) = w.valuation (algebraMap E F c)) ∧
  letI := residueAlgebra hw
  IntermediateField.adjoin (ResidueField (PadicComplexInt p))
    {y : ResidueField w | ∃ x : FE, ∃ hx : algebraMap FE F x ∈ w,
      residue w ⟨algebraMap FE F x, hx⟩ = y} = ⊤

end DefinedOver

/-! ### Tate modules of isomorphic groups -/

section TateLemmas

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

variable (p) in
/-- An isomorphism of groups induces an isomorphism of Tate modules. -/
def tateCongr (e : A ≃+ B) : TateModule p A ≃ₗ[ℤ_[p]] TateModule p B where
  toLinearMap := TateModule.mapLinearMap e.toAddMonoidHom
  invFun := TateModule.map e.symm.toAddMonoidHom
  left_inv x := by
    change (TateModule.map _).comp (TateModule.map _) x = x
    rw [← TateModule.map_comp]
    ext n
    exact congrArg Subtype.val (congrArg (TateModule.proj n) (show _ = x from
      (DFunLike.congr_fun (show TateModule.map (p := p) (e.symm.toAddMonoidHom.comp
        e.toAddMonoidHom) = AddMonoidHom.id _ by
          rw [show e.symm.toAddMonoidHom.comp e.toAddMonoidHom = AddMonoidHom.id A from
            AddMonoidHom.ext e.symm_apply_apply, TateModule.map_id]) x)))
  right_inv y := by
    change (TateModule.map _).comp (TateModule.map _) y = y
    rw [← TateModule.map_comp,
      show e.toAddMonoidHom.comp e.symm.toAddMonoidHom = AddMonoidHom.id B from
        AddMonoidHom.ext e.apply_symm_apply, TateModule.map_id]
    rfl

end TateLemmas

/-! ### `O_{ℂ_p}` over `O_E` -/

/-- `O_{ℂ_p}` lies over `O_E`, for `E ⊆ ℂ_p`. -/
theorem comap_padicComplexInt_intSubring {k : Type} [Field k] [Algebra k ℂ_[p]]
    (E : IntermediateField k ℂ_[p]) :
    (PadicComplexInt p).comap (algebraMap E ℂ_[p]) = intSubring p E :=
  rfl

end SectionConjecture.Standard
