import SectionConjecture.Foundations.CpExtensions
import SectionConjecture.AbelianVarieties.SpecialResidue
import SectionConjecture.Standard.ConnectedEtale
import SectionConjecture.Standard.WeilPairing
import SectionConjecture.Curves.Places
import SectionConjecture.Foundations.AbelJacobiSystem
import SectionConjecture.Foundations.AbVarBridge
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Good reduction of a Jacobian, read off from valuations (S1 of Lemma 4.1, #870)

Step S1 of the plan for Lemma 4.1 (`lem:splitgood`, #716 and #868). The draft's §3
(`metrodisks.tex`) computes the stable reduction of a cyclic cover `D` of a curve with good
reduction through type-II points: valuations of the function field of `D` over `ℂ_p` and their
residue fields. This file states the model-free standard result that turns such valuations into
good reduction of the Jacobian:

if distinct valuations `w_1, …, w_r` of the function field `F` of `D` over `ℂ_p`, extending the
valuation of `ℂ_p`, have residue fields that are function fields over `κ = 𝔽̄_p` and
`Σ g(κ(w_i)) = g(D)`, then `J_D` has potentially good reduction, and the geometric points of its
special fibre are `∏ Pic⁰(κ(w_i))`. If the `w_i` are defined over a finite extension `E ⊆ ℂ_p`
of a discretely valued `k` (`IsDefinedOver`), the good reduction holds over `O_E`. Lemma 4.1(i)
needs this form: one `E'` for all levels `n`.

* `residueAlgebra hw`: `κ(w)` as an algebra over `κ = 𝒪_{ℂ_p}/𝔪`, for `w` over `𝒪_{ℂ_p}`.
* `funFieldPRank hF p`: the `p`-rank of a function field `F` over an algebraically closed field,
  the `ℤ_p`-rank of `T_p Pic⁰(F)`. It is the same invariant as `GoodModel.pRank`.
* `IsDefinedOver E F_E w hw`: `e(w|_{F_E} | E) = 1`, and `κ(w)` is generated over `κ` by
  `κ(w|_{F_E})`.
* `exists_goodModel_of_valuations` (S1): the standard result.
* `exists_goodModel_pRank_eq_sum`: its `p`-rank form, proved from S1.
* `tateCongr`, `tatePi`: Tate modules of isomorphic groups and of finite products.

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
  {F : Type} [Field F] [Algebra ℂ_[p] F] [Algebra FE F] [Algebra E F]
  [IsScalarTower E FE F] [IsScalarTower E ℂ_[p] F]

variable (E FE) in
/-- **`w` is defined over `E`**, for a valuation subring `w` of `F = Frac(F_E ⊗_E ℂ_p)` lying
over `𝒪_{ℂ_p}`, with restriction `w' = w ∩ F_E`:
* `e(w'|E) = 1`: every value of `w` on `F_Eˣ` is a value on `Eˣ`;
* `κ(w)` is generated, as a field over `κ = 𝒪_{ℂ_p}/𝔪`, by the residues of `w'`.

For the Gauss point of a disk `D(c, r)` with `c ∈ O_E` and `r ∈ ‖Eˣ‖` both hold. They make the
inertia group of `E` fix `w` and act trivially on `κ(w)`. -/
def IsDefinedOver (w : ValuationSubring F)
    (hw : w.comap (algebraMap ℂ_[p] F) = PadicComplexInt p) : Prop :=
  (∀ x : FE, x ≠ 0 → ∃ c : E,
    w.valuation (algebraMap FE F x) = w.valuation (algebraMap E F c)) ∧
  letI := residueAlgebra hw
  IntermediateField.adjoin (ResidueField (PadicComplexInt p))
    {y : ResidueField w | ∃ x : FE, ∃ hx : algebraMap FE F x ∈ w,
      residue w ⟨algebraMap FE F x, hx⟩ = y} = ⊤

end DefinedOver

/-! ### Tate modules of isomorphic groups and of finite products -/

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

variable {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]

variable (p) in
/-- The levels of the Tate module of a product, from those of the factors. -/
def tatePiLevel (y : ∀ i, TateModule p (M i)) (n : ℕ) : TateModuleLevel p (∀ i, M i) n :=
  ⟨fun i ↦ (TateModule.proj n (y i) : M i), AddSubgroup.torsionBy.nsmul_iff.mpr <| funext fun i ↦
    AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n (y i)).2⟩

variable (p) in
/-- **The Tate module of a product** is the product of the Tate modules. -/
def tatePi : TateModule p (∀ i, M i) ≃ₗ[ℤ_[p]] ∀ i, TateModule p (M i) where
  toLinearMap := LinearMap.pi fun i ↦ TateModule.mapLinearMap (Pi.evalAddMonoidHom M i)
  invFun y := TateModule.mk (tatePiLevel p y) fun n ↦ by
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (TateModule.proj_succ (y i) n)
  left_inv x := by
    ext n
    rfl
  right_inv y := by
    funext i
    ext n
    rfl

end TateLemmas

/-! ### S1 -/

/-- `O_{ℂ_p}` lies over `O_E`, for `E ⊆ ℂ_p`. -/
theorem comap_padicComplexInt_intSubring {k : Type} [Field k] [Algebra k ℂ_[p]]
    (E : IntermediateField k ℂ_[p]) :
    (PadicComplexInt p).comap (algebraMap E ℂ_[p]) = intSubring p E :=
  rfl

section S1

variable {k : Type} [Field k] [Algebra k ℂ_[p]]
  (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
  (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E]
  (D : SmoothProjCurve E) (𝒥 : D.AbelJacobiSystem)
  {FE : Type} [Field FE] [Algebra E FE] (hFE : IsCurveFunctionField E FE)
  (η : SAV.spec E FE ⟶ D.toOver) (hη : Flat η.left ∧ Mono η.left)
  {F : Type} [Field F] [Algebra ℂ_[p] F] [Algebra FE F] [Algebra E F]
  [IsScalarTower E FE F] [IsScalarTower E ℂ_[p] F]
  (hF : IsCurveFunctionField ℂ_[p] F)
  (hgen : IntermediateField.adjoin ℂ_[p] (Set.range (algebraMap FE F)) = ⊤)
  {ι : Type} [Fintype ι] (w : ι → ValuationSubring F) (hinj : Function.Injective w)
  (hw : ∀ i, (w i).comap (algebraMap ℂ_[p] F) = PadicComplexInt p)
  (hκ : ∀ i, letI := residueAlgebra (hw i)
    TauCeti.IsFunctionField (ResidueField (PadicComplexInt p)) (ResidueField (w i)))
  (hgenus : ∑ i, (letI := residueAlgebra (hw i)
    TauCeti.genus (ResidueField (PadicComplexInt p)) (ResidueField (w i))) =
      TauCeti.genus ℂ_[p] F)
  (hdef : ∀ i, IsDefinedOver E FE (w i) (hw i))

include hk hFE η hη hF hgen hinj hgenus hdef in
/-- **Standard result.** (S1 of Lemma 4.1.) Let `k ⊆ ℂ_p` be discretely valued, `D` a curve over
a finite extension `E ⊆ ℂ_p` of `k` with function field `F_E`, and `F` its function field over
`ℂ_p` (generated by `F_E` and `ℂ_p`). Let `w_1, …, w_r` be distinct valuation subrings of `F`
over `𝒪_{ℂ_p}` whose residue fields are function fields over `κ = 𝒪_{ℂ_p}/𝔪 = 𝔽̄_p`, with
`Σ g(κ(w_i)) = g(F)`, each defined over `E` (`IsDefinedOver`). Then the Jacobian `J_D` (of a
coherent Abel–Jacobi system) has a good model `𝒜` over `O_E`, and the points of its special fibre
over `κ` are `∏ Pic⁰(κ(w_i))`.

Proof in the literature. Over `ℂ_p` the `w_i` are type-II points of the analytification of `D`.
By the genus formula `g(D) = b₁(Γ) + Σ_x g(x)`, every point of positive genus is among them, and
the skeleton `Γ` of a semistable vertex set containing them is a tree: M. Baker, S. Payne,
J. Rabinoff, *On the structure of non-archimedean analytic curves*, Contemp. Math. 605 (2013),
Theorem 4.22 and Remarks 4.17–4.18; S. Bosch, W. Lütkebohmert, *Stable reduction and
uniformization of abelian varieties I*, Math. Ann. 270 (1985), §5. The corresponding semistable
model, over the ring of integers of a finite extension, has a special fibre of compact type whose
components have function fields the `κ(w_i)` (and genus `0` for the others). So `Pic⁰` of the
special fibre is `∏ J_{κ(w_i)}`, an abelian variety, and `J_D` has good reduction with that
special fibre: S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, §9.2
Example 8 and §9.5 Theorem 4. Finally, the two conditions of `IsDefinedOver` make the inertia
group of `E` fix each `w_i` and act trivially on `κ(w_i)`. So it acts trivially on
`T_ℓ J_D = T_ℓ ∏ J_{κ(w_i)}` for `ℓ ≠ p`, and `J_D` already has good reduction over `O_E` (a
discrete valuation ring, by `hk`): J.-P. Serre, J. Tate, *Good reduction of abelian varieties*,
Ann. of Math. 88 (1968), §1 Theorem 1; A. Grothendieck, SGA 7 I, Exposé IX, Théorème 2.2.9. -/
theorem exists_goodModel_of_valuations :
    ∃ 𝒜 : (ofTC 𝒥.J).GoodModel (intSubring p E),
      Nonempty (𝒜.PointOf (residueMap (comap_padicComplexInt_intSubring E)) ≃+
        ((i : ι) → (letI := residueAlgebra (hw i); WeilPairing.Pic0 (hκ i)))) := by
  sorry

include hk hFE η hη hF hgen hinj hgenus hdef in
/-- **S1, `p`-rank form**: the special fibre of the good model of `J_D` over `O_E` has `p`-rank
`Σ_i pRank(κ(w_i))`. From `exists_goodModel_of_valuations`, since Tate modules turn the product
into a product and the Tate module of the special fibre is free of rank the `p`-rank. -/
theorem exists_goodModel_pRank_eq_sum :
    ∃ 𝒜 : (ofTC 𝒥.J).GoodModel (intSubring p E),
      𝒜.pRank p = ∑ i, (letI := residueAlgebra (hw i); funFieldPRank p (hκ i)) := by
  obtain ⟨𝒜, ⟨e⟩⟩ := exists_goodModel_of_valuations hk E D 𝒥 hFE η hη hF hgen w hinj hw hκ
    hgenus hdef
  refine ⟨𝒜, ?_⟩
  classical
  have hfree := free_specialTate 𝒜 (comap_padicComplexInt_intSubring E) p
  have hfin := finite_specialTate 𝒜 (comap_padicComplexInt_intSubring E) p
  let T : ι → Type := fun i ↦
    letI := residueAlgebra (hw i); TateModule p (WeilPairing.Pic0 (hκ i))
  let f : 𝒜.SpecialTate (comap_padicComplexInt_intSubring E) p ≃ₗ[ℤ_[p]] ∀ i, T i :=
    (tateCongr p e).trans (tatePi p)
  have : Module.Free ℤ_[p] (∀ i, T i) := Module.Free.of_equiv f
  have hfin_i (i : ι) : Module.Finite ℤ_[p] (T i) :=
    have : Module.Finite ℤ_[p] (∀ i, T i) := Module.Finite.equiv f
    Module.Finite.of_surjective (LinearMap.proj (R := ℤ_[p]) (φ := T) i) fun x ↦
      ⟨LinearMap.single ℤ_[p] T i x, by simp⟩
  have hfree_i (i : ι) : Module.Free ℤ_[p] (T i) := by
    have : Module.IsTorsionFree ℤ_[p] (T i) :=
      Function.Injective.moduleIsTorsionFree (LinearMap.single ℤ_[p] T i)
        (fun x y h ↦ by simpa using congr_fun h i) (fun c x ↦ map_smul _ c x)
    exact Module.free_of_finite_type_torsion_free'
  rw [← finrank_specialTate 𝒜 (comap_padicComplexInt_intSubring E) p, f.finrank_eq,
    Module.finrank_pi_fintype]
  rfl

end S1

end SectionConjecture.Standard
