import SectionConjecture.PartI.SplitLocalStatements
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Standard.GoodReductionValuations
import SectionConjecture.Standard.MultiplicativeTate

/-! # The multiplicative part of the Tate module under base change (draft §4) -/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry

namespace SectionConjecture.SplitPieces

/-- A linear map into a torsion-free module vanishing on a submodule already
vanishes on any larger submodule of the same rank. -/
private theorem eq_zero_of_finrank_le {R V W : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [Module.IsTorsionFree R W]
    {S T : Submodule R V} [Module.Finite R T] (hle : S ≤ T)
    (hr : Module.finrank R T ≤ Module.finrank R S) (f : V →ₗ[R] W)
    (hf : ∀ x ∈ S, f x = 0) : ∀ x ∈ T, f x = 0 := by
  let g := f.domRestrict T
  let i : S →ₗ[R] g.ker := (Submodule.inclusion hle).codRestrict g.ker fun x ↦
    LinearMap.mem_ker.mpr (hf x x.property)
  have hi : Function.Injective i := fun x y h ↦
    Subtype.ext (congrArg (fun z : g.ker ↦ (z.val : V)) h)
  have hker := LinearMap.finrank_le_finrank_of_injective hi
  have hd := g.ker.finrank_quotient_add_finrank
  rw [g.quotKerEquivRange.finrank_eq] at hd
  intro x hx
  by_contra h
  have hp : 0 < Module.finrank R g.range := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨g ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩, fun he ↦ h (congrArg Subtype.val he)⟩
  omega

/-- The multiplicative Tate submodule admits no larger submodule of the same rank.
Apply the rank argument to each of the cyclotomic eigenvalue equations separately. -/
theorem le_multTate_of_finrank_le {k Ω : Type} [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] (A : SAV.AbVar k) (V : ValuationSubring Ω) (p : ℕ) [Fact p.Prime]
    {T : Submodule ℤ_[p] (TateModule p (A.Point Ω))}
    (hle : Standard.multTate A V p ≤ T)
    (hr : Module.finrank ℤ_[p] T ≤ Module.finrank ℤ_[p] (Standard.multTate A V p)) :
    T ≤ Standard.multTate A V p := by
  obtain ⟨_, hc⟩ := AV.tate_card A Ω p
  have := TateModule.finite_of_natCard hc
  have := TateModule.free_of_natCard hc
  intro t ht
  apply Standard.mem_multTate.mpr
  intro σ hσ
  let f : Module.End ℤ_[p] (TateModule p (A.Point Ω)) :=
    TateModule.mapLinearMap (A.map σ.toAlgHom) -
      (Standard.cycloChar k Ω p σ : ℤ_[p]) • LinearMap.id
  exact sub_eq_zero.mp (eq_zero_of_finrank_le hle hr f
    (fun _ hx ↦ sub_eq_zero.mpr (Standard.mem_multTate.mp hx σ hσ)) t ht)

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- The Tate module of a Jacobian is identified with that of its base change
(splitlocal.tex l.99–103 and l.115–117). -/
def baseChangeTateEquiv (K : IntermediateField k ℂ_[p]) {X : SmoothProjCurve k}
    (𝒥 : X.AbelJacobiSystem) :
    SplitLocal.tate (𝒥.baseChange K) ℂ_[p] p ≃ₗ[ℤ_[p]] SplitLocal.tate 𝒥 ℂ_[p] p :=
  Standard.tateCongr p (AV.baseChangePointEquiv (k := K) (ofTC 𝒥.J) ℂ_[p])

/-- The Tate module identification intertwines the action of automorphisms fixing the new
base field (splitlocal.tex l.115–117). -/
theorem baseChangeTateEquiv_galoisTate (K : IntermediateField k ℂ_[p]) {X : SmoothProjCurve k}
    (𝒥 : X.AbelJacobiSystem) (σ : ℂ_[p] ≃ₐ[K] ℂ_[p])
    (t : SplitLocal.tate (𝒥.baseChange K) ℂ_[p] p) :
    baseChangeTateEquiv p K 𝒥 (SplitLocal.galoisTate (𝒥.baseChange K) p σ t) =
      SplitLocal.galoisTate 𝒥 p (σ.restrictScalars k) (baseChangeTateEquiv p K 𝒥 t) := by
  let A := ofTC 𝒥.J
  let e := AV.baseChangePointEquiv (k := K) A ℂ_[p]
  change TateModule p ((A.baseChange K).Point ℂ_[p]) at t
  have he : e.toAddMonoidHom.comp ((A.baseChange K).map σ.toAlgHom) =
      (A.map (σ.restrictScalars k).toAlgHom).comp e.toAddMonoidHom :=
    AddMonoidHom.ext fun x ↦ AV.baseChangePointEquiv_map A ℂ_[p] σ.toAlgHom x
  change ((TateModule.map e.toAddMonoidHom).comp
      (TateModule.map ((A.baseChange K).map σ.toAlgHom))) t =
    ((TateModule.map (A.map (σ.restrictScalars k).toAlgHom)).comp
      (TateModule.map e.toAddMonoidHom)) t
  rw [← TateModule.map_comp, ← TateModule.map_comp, he]

private theorem geomInertia_restrictScalars (K : IntermediateField k ℂ_[p])
    (V : ValuationSubring ℂ_[p]) {σ : ℂ_[p] ≃ₐ[K] ℂ_[p]}
    (hσ : σ ∈ Standard.geomInertia K V) : σ.restrictScalars k ∈ Standard.geomInertia k V := by
  let r : (ℂ_[p] ≃ₐ[K] ℂ_[p]) →* (ℂ_[p] ≃ₐ[k] ℂ_[p]) := AlgEquiv.restrictScalarsHom k
  have hn : (Standard.geomInertia k V).Normal := Subgroup.normalClosure_normal
  let : ((Standard.geomInertia k V).comap r).Normal := hn.comap r
  have hr : Standard.geomInertia K V ≤ (Standard.geomInertia k V).comap r := by
    apply Subgroup.normalClosure_le_normal
    intro τ hτ
    change r τ ∈ Standard.geomInertia k V
    apply Subgroup.le_normalClosure
    exact Standard.mem_inertiaSubgroup_map_iff.mpr
      ((Standard.mem_inertiaSubgroup_map_iff (τ := τ)).mp hτ)
  exact hr hσ

/-- The multiplicative Tate submodule is contained in the multiplicative Tate submodule after
base change, because inertia restricts to inertia (splitlocal.tex l.115–117). -/
theorem mem_multTate_baseChange (K : IntermediateField k ℂ_[p]) {X : SmoothProjCurve k}
    (𝒥 : X.AbelJacobiSystem) {t : SplitLocal.tate (𝒥.baseChange K) ℂ_[p] p}
    (ht : baseChangeTateEquiv p K 𝒥 t ∈ Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p) :
    t ∈ Standard.multTate (ofTC (𝒥.baseChange K).J) (PadicComplexInt p) p := by
  rw [Standard.mem_multTate] at ht ⊢
  intro σ hσ
  change SplitLocal.galoisTate (𝒥.baseChange K) p σ t = _
  apply (baseChangeTateEquiv p K 𝒥).injective
  rw [baseChangeTateEquiv_galoisTate, map_smul]
  exact ht (σ.restrictScalars k) (geomInertia_restrictScalars p K (PadicComplexInt p) hσ)

end SectionConjecture.SplitPieces
