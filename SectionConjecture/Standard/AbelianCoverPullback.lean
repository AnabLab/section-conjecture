import SectionConjecture.PartI.LocalCoverCurve
import SectionConjecture.Standard.LocalCoverField
import SectionConjecture.Standard.ModelMorphism

/-!
# The covers `C_n` over `K̄` are pullbacks of `[p^n]` by the Abel map

Draft §5, splitglobal.tex l.9–12: "It chooses covers `C_n` with geometric deck group `J_X[p^n]`."
Over `K̄` the cover `C_n → X` of a splitting `f` (`coverField f p n`) is the maximal abelian
étale cover of `X_{K̄}` of exponent `p^n`, and that cover is the pullback of `[p^n] : J → J` by
the Abel map at any point `x₀ ∈ X(K̄)` (`LocalCover.cover`). This identification is used for the
tower `CoverTower` of Theorem 5.1 (`CoverTower.nonempty`).

The proof embeds `K̄` in `Ω`. Then `C_{K̄}` is a model of `K̄ · coverField f p n`
(`baseChangeGenericPoint`), and this field is the fixed field of `Δ_n`, since
`f(G_K)Δ_n ∩ Δ = Δ_n` (`coverSubgroup_inf_ker`). The pullback is a model of the same field
(`exists_genericPoint_localCover`), and two models of one field are isomorphic
(`exists_unique_model_hom`).
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory IntermediateField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- **`K̄ · coverField f p n` is the fixed field of `Δ_n`**, for any algebraically closed field of
constants `k ⊆ Ω` (draft §5, splitglobal.tex l.9–12). An automorphism fixing `k` and
`coverField f p n` is geometric and lies in `coverSubgroup f p n`, so in `Δ_n`, since
`f(G_K)Δ_n ∩ Δ = Δ_n` (`coverSubgroup_inf_ker`); the converse inclusion holds since
`Δ_n ⊆ coverSubgroup f p n`. -/
theorem adjoin_coverField_eq [CharZero K] (hF : IsCurveFunctionField K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k (Ω F)]
    [IsScalarTower K k (Ω F)] :
    IntermediateField.adjoin k (coverField f p n : Set (Ω F)) =
      geometricAbelianField K F k p n := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let L := coverField f p n
  let B := IntermediateField.adjoin k (L : Set (Ω F))
  change B = _
  set D := (abelianLevel K F p n).comap (QuotientGroup.mk' (inertiaKernel K F))
  set H := (coverSubgroup f p n).comap (QuotientGroup.mk' (inertiaKernel K F))
  have hDH : D ≤ H := Subgroup.comap_mono (abelianLevel_le_coverSubgroup f p n)
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
    (IntermediateField.adjoin_le_iff.mpr ?_)
  · intro x hx
    exact IntermediateField.subset_adjoin k _ (IntermediateField.fixedField_le hDH hx)
  · intro y hy
    have hFB (x : F) : algebraMap F (Ω F) x ∈ B :=
      IntermediateField.subset_adjoin k _ (L.algebraMap_mem x)
    let B' : IntermediateField F (Ω F) := B.toSubfield.toIntermediateField hFB
    have hHcl : IsClosed (H : Set Gal(Ω F / F)) :=
      (Subgroup.isClosed_of_isOpen _
        (isOpen_coverSubgroup hF f hcont hres p n hab)).preimage QuotientGroup.continuous_mk
    have hfixL : L.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHcl⟩
    -- `σ(k)` is all of `K̄ ⊆ Ω`.
    have hKbar (c : Ω F) (hc : c ∈ Kbar K F) : c ∈ Set.range (algebraMap k (Ω F)) := by
      have hci : IsIntegral k c :=
        ((mem_algebraicClosure_iff.mp hc).tower_top (L := k)).isIntegral
      have : FiniteDimensional k k⟮c⟯ := IntermediateField.adjoin.finiteDimensional hci
      have hc' : c ∈ k⟮c⟯ := IntermediateField.mem_adjoin_simple_self k c
      rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic k⟮c⟯] at hc'
      exact IntermediateField.mem_bot.mp hc'
    have hfix : B'.fixingSubgroup ≤ D := by
      intro g hg
      have hgB (z : Ω F) (hz : z ∈ B) : g z = z :=
        (IntermediateField.mem_fixingSubgroup_iff B' g).mp hg z hz
      have hgH : g ∈ H := by
        rw [← hfixL]
        exact (IntermediateField.mem_fixingSubgroup_iff L g).mpr fun x hx ↦
          hgB x (IntermediateField.subset_adjoin k _ hx)
      have hres1 : res K F g = 1 := by
        refine AlgEquiv.ext fun c ↦ Subtype.ext ?_
        rw [res_apply_coe, AlgEquiv.one_apply]
        obtain ⟨a, ha⟩ := hKbar c c.2
        rw [← ha]
        exact hgB _ (B.algebraMap_mem a)
      change QuotientGroup.mk g ∈ abelianLevel K F p n
      rw [← coverSubgroup_inf_ker f hres p n hab]
      refine ⟨hgH, ?_⟩
      change pi1Res K F (QuotientGroup.mk g) = 1
      rw [pi1Res, QuotientGroup.lift_mk]
      exact hres1
    have hyB' : y ∈ B' := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup B']
      exact (IntermediateField.mem_fixedField_iff _ _).mpr fun g hg ↦
        (IntermediateField.mem_fixedField_iff _ _).mp hy g (hfix hg)
    exact hyB'

/-- **Standard result.** Let `f` be a splitting of the geometrically pro-`p` abelian quotient of
`π₁(X)`, multiplicative modulo `Δ_n = abelianLevel K F p n`, `X` a model of `F` with a coherent
Abel–Jacobi system `𝒥`, `C` a model of `coverField f p n` and `π : C → X` the map of models.
Then for every `x₀ ∈ X(K̄)` the base change `C_{K̄} → X_{K̄}` is isomorphic, over `X_{K̄}`, to the
pullback `X_{K̄} ×_{J,[p^n]} J` of multiplication by `p^n` by the Abel map at `x₀`
(draft §5, splitglobal.tex l.9–12).

Proof. The geometric group `Δ = ker pi1Res` is `π₁(X_{K̄})`, the Galois group of the maximal
extension of `F K̄` unramified at every place: inertia acts trivially on `K̄`. Since `f` is
multiplicative modulo `Δ_n` and splits `pi1Res`, `f(G_K)Δ_n ∩ Δ = Δ_n`
(`coverSubgroup_inf_ker`), so the function field of `C_{K̄}` is the fixed field of `Δ_n`, and
`C_{K̄} → X_{K̄}` is the connected finite étale Galois cover with group `Δ/Δ_n = Δ^{ab}/p^n`,
of degree `p^{2gn}`. The pullback of `[p^n]` by the Abel map is a connected finite étale Galois
cover of `X_{K̄}` with group `J[p^n] ≅ (ℤ/p^n)^{2g}`, abelian of exponent `p^n`, so it corresponds
to an open normal subgroup containing `Δ_n` of the same index, that is to `Δ_n`. Two connected
finite étale covers of `X_{K̄}` with the same subgroup are isomorphic over `X_{K̄}`
(A. Grothendieck, SGA 1, Exposé V, Proposition 8.2, for the Galois description of `π₁` of a
normal curve). The pullback statement is S. Lang, *Abelian varieties*, Interscience, 1959,
Chapter VI, Theorem 3, and J.-P. Serre, *Algebraic groups and class fields*, Springer, 1988,
Chapter VI, Proposition 9: every abelian étale cover of `X_{K̄}` of exponent dividing `p^n`
is a pullback of `[p^n]` by the Abel map, and the pullback is connected because the Abel map
induces `π₁(X_{K̄})^{ab} ≅ π₁(J_{K̄})`. For `g = 0` both covers are `X_{K̄}` itself. -/
theorem exists_iso_cover_of_coverField [CharZero K] (hF : IsCurveFunctionField K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (𝒥 : X.AbelJacobiSystem) (C : SmoothProjCurve K)
    (ηC : SAV.spec K (coverField f p n) ⟶ C.toOver) (hηC : Flat ηC.left ∧ Mono ηC.left)
    (π : C.toOver ⟶ X.toOver)
    (hπ : ηC ≫ π = SAV.specMap (IsScalarTower.toAlgHom K F (coverField f p n)) ≫ ηX)
    (x₀ : X.Point (AlgebraicClosure K)) :
    ∃ e : C.baseChange (AlgebraicClosure K) ≅ LocalCover.cover 𝒥 x₀ (p ^ n),
      e.hom ≫ LocalCover.toCurve 𝒥 x₀ (p ^ n) =
        (baseChangeOver K (AlgebraicClosure K)).map π := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let k := AlgebraicClosure K
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  let σ : k →ₐ[K] Ω F := IsAlgClosed.lift
  let : Algebra k (Ω F) := σ.toAlgebra
  have : IsScalarTower K k (Ω F) := IsScalarTower.of_algebraMap_eq fun a ↦ (σ.commutes a).symm
  let L := coverField f p n
  have hL : IsCurveFunctionField K L := isCurveFunctionField_coverField hF f hcont hres p n hab
  have : IsScalarTower K L (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let jL := IsScalarTower.toAlgHom K L (Ω F)
  let jF := IsScalarTower.toAlgHom K F (Ω F)
  let B := constantCompositum k jL
  let M := geometricAbelianField K F k p n
  -- The Galois-theoretic step: `K̄ · L` is the fixed field of `Δ_n`.
  have hEq : B = M := by
    refine Eq.trans ?_ (adjoin_coverField_eq hF f hcont hres p n hab k)
    show IntermediateField.adjoin k (Set.range jL) = _
    congr 1
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  -- The models over `k` and their generic points.
  let Ck := C.baseChangeModel k
  let Xk := X.baseChangeModel k
  let ηCk : SAV.spec k B ⟶ Ck.toOver := baseChangeGenericPoint k jL ηC
  let ηXk : SAV.spec k (constantCompositum k jF) ⟶ Xk.toOver := baseChangeGenericPoint k jF ηX
  have hCk : Flat ηCk.left ∧ Mono ηCk.left := baseChangeGenericPoint_flat_mono k hL jL ηC hηC
  have hXk : Flat ηXk.left ∧ Mono ηXk.left := baseChangeGenericPoint_flat_mono k hF jF ηX hηX
  obtain ⟨P, ⟨eP⟩⟩ := LocalCover.exists_smoothProjCurve 𝒥 x₀ (pow_pos (Fact.out : p.Prime).pos n)
  obtain ⟨ηP, hPf, hPm, hPc⟩ := exists_genericPoint_localCover hF X ηX hηX 𝒥 k x₀ p n P eP
  have hP : Flat ηP.left ∧ Mono ηP.left := ⟨hPf, hPm⟩
  -- Two models of the same field are isomorphic.
  let ι : M →ₐ[k] B := (IntermediateField.equivOfEq hEq.symm).toAlgHom
  let ι' : B →ₐ[k] M := (IntermediateField.equivOfEq hEq).toAlgHom
  obtain ⟨m, hm, -⟩ := exists_unique_model_hom Ck P ηCk hCk ηP hP ι
  obtain ⟨m', hm', -⟩ := exists_unique_model_hom P Ck ηP hP ηCk hCk ι'
  obtain ⟨_, -, huC⟩ := exists_unique_model_hom Ck Ck ηCk hCk ηCk hCk (AlgHom.id k B)
  obtain ⟨_, -, huP⟩ := exists_unique_model_hom P P ηP hP ηP hP (AlgHom.id k M)
  have hιι' : ι.comp ι' = AlgHom.id k B := AlgHom.ext fun _ ↦ Subtype.ext rfl
  have hι'ι : ι'.comp ι = AlgHom.id k M := AlgHom.ext fun _ ↦ Subtype.ext rfl
  let i : Ck.toOver ≅ P.toOver :=
    { hom := m
      inv := m'
      hom_inv_id := (huC _ (by
          beta_reduce
          rw [reassoc_of% hm, hm', ← Category.assoc, ← SAV.specMap_comp, hιι'])).trans
        (huC _ (by beta_reduce; rw [SAV.specMap_id, Category.comp_id, Category.id_comp])).symm
      inv_hom_id := (huP _ (by
          beta_reduce
          rw [reassoc_of% hm', hm, ← Category.assoc, ← SAV.specMap_comp, hι'ι])).trans
        (huP _ (by beta_reduce; rw [SAV.specMap_id, Category.comp_id, Category.id_comp])).symm }
  refine ⟨i ≪≫ eP, ?_⟩
  -- Both maps to `X_k` are determined by their generic points.
  have hFL := constantCompositum_mono k (i := IsScalarTower.toAlgHom K F L) (j := jL) (j₀ := jF)
    fun _ ↦ rfl
  obtain ⟨_, -, huX⟩ :=
    exists_unique_model_hom Ck Xk ηCk hCk ηXk hXk (IntermediateField.inclusion hFL)
  refine (huX _ ?_).trans (huX _ ?_).symm
  · beta_reduce
    change ηCk ≫ m ≫ eP.hom ≫ LocalCover.toCurve 𝒥 x₀ (p ^ n) = _
    rw [reassoc_of% hm, hPc, ← Category.assoc, ← SAV.specMap_comp]
    rfl
  · beta_reduce
    exact baseChangeGenericPoint_comp k (IsScalarTower.toAlgHom K F L) jL jF (fun _ ↦ rfl) ηC π
      ηX hπ

end SectionConjecture.Standard
