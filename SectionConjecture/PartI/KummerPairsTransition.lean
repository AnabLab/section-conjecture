import SectionConjecture.PartI.KummerPairsPush
import SectionConjecture.PartI.CoverTransition
import SectionConjecture.PartI.AbelPushforward

/-!
# Global Kummer pairs along the transition maps

Ingredients of `IsGlobalKummerPair.push_transition` (`KummerComparison.lean`; draft §5,
splitglobal.tex l.170–172: "The classes are compatible by Jacobian norm since the permutation
pushforward on geometric degree one is precisely the Kummer norm"). For `n ≤ n'` the function
field `K̄ · F_n` of `C_{n,K̄}` lies in the function field `K̄ · F_{n'}` of `C_{n',K̄}`
(`coverGeomField_mono`). A witness `(a, D)` of a global Kummer pair at the level `n'` gives one
at the level `n` by the norm `N` from `K̄ · F_{n'}` to `K̄ · F_n`:

* `abelSum_coverAbel_divisorNorm`: **the norm of divisors is the Jacobian norm** on degree-zero
  divisors: `Σ N D = π_* (Σ D)` for the transition map `π : C_{n'} → C_n`. The centre of a place
  of `K̄ · F_{n'}` maps to the centre of the place below it (`tensorCentre_comp_restrict`), and
  `π_*` is compatible with the Abel–Jacobi maps (`homPoint_pushforward_abelValue`), up to the
  change of base point, which degree-zero divisors do not see (`abelSum_divisorNorm`);
* `hasShapiroKummer_normU`: **the Kummer character of `N a` is the transfer**, which is the
  Shapiro character of the pushforward of `v` (`hasKummer_norm`, `levelShapiro_push`).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry SAV TauCeti Standard.GeometricTower IntermediateField
open scoped TensorProduct Semidirect

/-! ### Rational points of base changes -/

/-- **Every `L`-point of `X_L` comes from a `K`-morphism `Spec L → X`**: `P` is the rational
point (`SmoothProjCurve.rationalPointOfSpec`) of its composite with the projection `X_L → X`. -/
theorem SmoothProjCurve.exists_rationalPointOfSpec_eq {K L : Type} [Field K] [Field L]
    [Algebra K L] (X : SmoothProjCurve K) (P : X.Point L) :
    ∃ q : SAV.spec K L ⟶ X.toOver, X.rationalPointOfSpec q = P := by
  refine ⟨Over.homMk (P.left ≫ Limits.pullback.fst X.toOver.hom
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))) ?_, ?_⟩
  · change (P.left ≫ Limits.pullback.fst X.toOver.hom _) ≫ X.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K L))
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, point_left_snd]
    exact Category.id_comp _
  · ext1
    apply Limits.pullback.hom_ext
    · rw [SmoothProjCurve.rationalPointOfSpec_left, baseChangePoint, Limits.pullback.lift_fst]
      rfl
    · rw [SmoothProjCurve.rationalPointOfSpec_left, baseChangePoint, Limits.pullback.lift_snd,
        specMap_id, Over.id_left, point_left_snd]
      rfl

/-! ### Abel sums over the norm of divisors -/

section AbelSum

variable {k L L' : Type} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L']
  [Algebra L L'] [IsScalarTower k L L'] [Algebra.IsIntegral L L']

/-- **Abel sums over the norm of divisors.** If a map `α` on the places of `L` and a map `β` on
the places of `L'` satisfy `α(R|_L) = g(β(R)) + c` for a homomorphism `g` and a constant `c`,
then `Σ_α N D = g(Σ_β D) + deg(D) c` for the norm of divisors `N` (`divisorNorm`), when all places
of `L'` have degree one. -/
theorem abelSum_divisorNorm {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (α : TauCeti.Place k L → A) (β : TauCeti.Place k L' → B) (g : B →+ A) (c : A)
    (hα : ∀ R : TauCeti.Place k L', α (R.restrict k L) = g (β R) + c)
    (hdeg : ∀ R : TauCeti.Place k L', R.degree = 1) (D : TauCeti.Divisor k L') :
    AbelKummer.abelSum α (WeilReciprocity.divisorNorm k L L' D) =
      g (AbelKummer.abelSum β D) + TauCeti.Divisor.degree D • c := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero, zero_smul, add_zero]
  | add D E hD hE =>
    simp only [map_add, hD, hE, add_smul]
    abel
  | single R m =>
    rw [WeilReciprocity.divisorNorm_apply, Finsupp.mapDomain_single, AbelKummer.abelSum_single,
      AbelKummer.abelSum_single, hα, TauCeti.Divisor.degree_single, hdeg, Nat.cast_one, mul_one,
      map_zsmul, smul_add]

end AbelSum

/-! ### The function fields of the covers -/

section Field

variable {K F : Type} [Field K] [Field F] [Algebra K F] (f : GK K F → Pi1 K F) (p : ℕ)

/-- The inclusion `F_n ⊆ F_{n'}` is compatible with the embeddings into `Ω`. -/
theorem coverEmb_fieldInclusion {n n' : ℕ} (hn : n ≤ n') (x : coverField f p n) :
    coverEmb f p n' (CoverTower.fieldInclusion f p hn x) = coverEmb f p n x := by
  change ((CoverTower.fieldInclusion f p hn x : coverField f p n') : Ω F) = (x : Ω F)
  rfl

/-- **`K̄ · F_n ⊆ K̄ · F_{n'}`** for `n ≤ n'`, since `F_n ⊆ F_{n'}` (`coverField_monotone`). -/
theorem coverGeomField_mono {n n' : ℕ} (hn : n ≤ n') :
    coverGeomField f p n ≤ coverGeomField f p n' :=
  Standard.constantCompositum_mono (Kbar K F) (i := CoverTower.fieldInclusion f p hn)
    (coverEmb_fieldInclusion f p hn)

variable {f p} {n n' : ℕ} [Algebra (coverGeomField f p n) (coverGeomField f p n')]

/-- `K̄ · F_{n'}` is finite over `K̄ · F_n`, for an algebra structure given by the inclusion: it
is essentially of finite type over `K̄`, and algebraic over `F ⊆ K̄ · F_n`. -/
theorem finiteDimensional_coverGeomField [CharZero K]
    [IsScalarTower (Kbar K F) (coverGeomField f p n) (coverGeomField f p n')]
    (hE : IsCurveFunctionField K (coverField f p n'))
    (hinc : ∀ x : coverGeomField f p n,
      ((algebraMap _ (coverGeomField f p n') x : coverGeomField f p n') : Ω F) = x) :
    FiniteDimensional (coverGeomField f p n) (coverGeomField f p n') := by
  have := (isFunctionField_coverGeomField hE).essFiniteType
  have := Algebra.EssFiniteType.of_comp (Kbar K F) (coverGeomField f p n)
    (coverGeomField f p n')
  let g : F →+* coverGeomField f p n :=
    (algebraMap F (Ω F)).codRestrict (coverGeomField f p n).toSubalgebra.toSubsemiring
      fun y ↦ algebraMap_mem_coverGeomField f p n y
  let : Algebra F (coverGeomField f p n) := g.toAlgebra
  let : Algebra F (coverGeomField f p n') :=
    ((algebraMap (coverGeomField f p n) (coverGeomField f p n')).comp g).toAlgebra
  have : IsScalarTower F (coverGeomField f p n) (coverGeomField f p n') :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let e : coverGeomField f p n' →ₐ[F] Ω F :=
    { toRingHom := (coverGeomField f p n').val.toRingHom, commutes' := fun y ↦ hinc (g y) }
  have : Algebra.IsAlgebraic F (coverGeomField f p n') :=
    ⟨fun x ↦ (isAlgebraic_algHom_iff e Subtype.val_injective).mp
      (Algebra.IsAlgebraic.isAlgebraic (e x))⟩
  have : Algebra.IsAlgebraic (coverGeomField f p n) (coverGeomField f p n') :=
    Algebra.IsAlgebraic.tower_top (K := F) (L := coverGeomField f p n)
      (A := coverGeomField f p n')
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end Field

/-! ### The Jacobian norm on degree-zero divisors -/

section Abel

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] {f : GK K F → Pi1 K F}
  {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p) (ι : Kbar K F ≃ₐ[K] AlgebraicClosure K)
  (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) {n n' : ℕ} (hn : n ≤ n')
  [Algebra (coverGeomField f p n) (coverGeomField f p n')]
  [IsScalarTower (Kbar K F) (coverGeomField f p n) (coverGeomField f p n')]
  [Algebra.IsIntegral (coverGeomField f p n) (coverGeomField f p n')]

/-- **The Abel–Jacobi value of the place below** (draft §5, splitglobal.tex l.170–172): for the
transition map `π : C_{n'} → C_n` and a place `R` of `K̄ · F_{n'}`, the Abel–Jacobi value of
`R|_{K̄ · F_n}` on `J_n` is `π_*` of that of `R` on `J_{n'}`, up to a constant `c` independent of
`R`. The centre of `R|_{K̄ · F_n}` is `π` of the centre of `R` (`tensorCentre_comp_restrict`),
`π_*` sends `AJ_{q'}(z)` to `AJ_{π q'}(π z)` (`homPoint_pushforward_abelValue`), and changing the
base point from `π(c₀ n')` to `c₀ n` translates by a constant (`abelValue_abelJacobi_translate`).
Here the algebra `K̄ · F_n → K̄ · F_{n'}` is the inclusion. -/
theorem exists_coverAbel_restrict
    (hinc : ∀ x : coverGeomField f p n,
      ((algebraMap _ (coverGeomField f p n') x : coverGeomField f p n') : Ω F) = x) :
    ∃ c, ∀ R : TauCeti.Place (Kbar K F) (coverGeomField f p n'),
      coverAbel 𝒞 ι hE n (R.restrict (Kbar K F) (coverGeomField f p n)) =
        AbelianVariety.pointHom ((𝒞.𝒥 n').pushforward (𝒞.𝒥 n) (𝒞.transition hn)) (Kbar K F)
          (coverAbel 𝒞 ι hE n' R) + c := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  obtain ⟨q, hq⟩ := (𝒞.C n).exists_rationalPointOfSpec_eq
    (SmoothProjCurve.extendPoint ι.symm.toAlgHom (𝒞.c₀ n))
  obtain ⟨q', hq'⟩ := (𝒞.C n').exists_rationalPointOfSpec_eq
    (SmoothProjCurve.extendPoint ι.symm.toAlgHom (𝒞.c₀ n'))
  -- the inclusion `F_n ⊆ F_{n'}`, and the generic points
  let : Algebra (coverField f p n) (coverField f p n') :=
    (CoverTower.fieldInclusion f p hn).toRingHom.toAlgebra
  have : IsScalarTower K (coverField f p n) (coverField f p n') :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((CoverTower.fieldInclusion f p hn).commutes x).symm
  have hπ : 𝒞.ηC n' ≫ 𝒞.transition hn =
      SAV.specMap (IsScalarTower.toAlgHom K (coverField f p n) (coverField f p n')) ≫ 𝒞.ηC n :=
    𝒞.ηC_transition hn
  -- the centre of a place maps to the centre of the place below
  have hR := tensorCentre_comp_restrict (𝒞.transition hn) (𝒞.ηC n) (𝒞.ηC n') hπ
    (isFunctionField_coverGeomField (hE n)) (isFunctionField_coverGeomField (hE n')) fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a x =>
        refine Subtype.ext ((hinc _).trans ?_)
        rw [tensorInclusion, Algebra.TensorProduct.map_tmul]
        refine (Standard.compositumTensorMap_tmul (Kbar K F) (coverEmb f p n) a x).trans ?_
        refine Eq.trans ?_
          (Standard.compositumTensorMap_tmul (Kbar K F) (coverEmb f p n') _ _).symm
        rw [AlgHom.id_apply]
        exact congrArg _ (coverEmb_fieldInclusion f p hn x).symm
      | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨abelValue (ofTC (𝒞.𝒥 n).J) ((𝒞.𝒥 n).abelJacobi (Kbar K F)
    ((𝒞.C n).rationalPointOfSpec q)) (AlgHom.id K _) (q' ≫ 𝒞.transition hn), fun R ↦ ?_⟩
  have h1 := homPoint_pushforward_abelValue (k := Kbar K F) (𝒞.𝒥 n) (𝒞.𝒥 n') (𝒞.transition hn)
    q' (ConstantExtension.tensorCentre (𝒞.ηC n') (isFunctionField_coverGeomField (hE n')) R)
  have h2 := abelValue_abelJacobi_translate (𝒞.𝒥 n) q (q' ≫ 𝒞.transition hn)
    (ConstantExtension.tensorCentre (𝒞.ηC n') (isFunctionField_coverGeomField (hE n')) R ≫
      𝒞.transition hn)
  change abelValue (ofTC (𝒞.𝒥 n).J)
      ((𝒞.𝒥 n).abelJacobi (Kbar K F) (SmoothProjCurve.extendPoint ι.symm.toAlgHom (𝒞.c₀ n)))
      (AlgHom.id K _) (ConstantExtension.tensorCentre (𝒞.ηC n)
        (isFunctionField_coverGeomField (hE n)) (R.restrict (Kbar K F) (coverGeomField f p n))) =
    AV.homPoint (A := ofTC (𝒞.𝒥 n').J) (A' := ofTC (𝒞.𝒥 n).J)
        (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom
          ((𝒞.𝒥 n').pushforward (𝒞.𝒥 n) (𝒞.transition hn))) (Kbar K F)
        (abelValue (ofTC (𝒞.𝒥 n').J) ((𝒞.𝒥 n').abelJacobi (Kbar K F)
          (SmoothProjCurve.extendPoint ι.symm.toAlgHom (𝒞.c₀ n'))) (AlgHom.id K _)
          (ConstantExtension.tensorCentre (𝒞.ηC n') (isFunctionField_coverGeomField (hE n')) R)) +
      _
  rw [← hq, ← hq', ← hR R, h1, h2, sub_add_cancel]

/-- **The norm of divisors is the Jacobian norm** (draft §5, splitglobal.tex l.170–172, "the
permutation pushforward on geometric degree one is precisely the Kummer norm"): for the
transition map `π : C_{n'} → C_n` and a degree-zero divisor `D` of `K̄ · F_{n'}`, the Abel–Jacobi
sum on `J_n` of the norm `N D` to `K̄ · F_n` (`divisorNorm`) is `π_*` of the Abel–Jacobi sum of
`D` on `J_{n'}`. Over the algebraically closed `K̄` every place has degree one, so this follows
from `exists_coverAbel_restrict` (`abelSum_divisorNorm`): the constant is multiplied by
`deg D = 0`. Here the algebra `K̄ · F_n → K̄ · F_{n'}` is the inclusion. -/
theorem abelSum_coverAbel_divisorNorm
    (hinc : ∀ x : coverGeomField f p n,
      ((algebraMap _ (coverGeomField f p n') x : coverGeomField f p n') : Ω F) = x)
    (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n'))
    (hD : TauCeti.Divisor.degree D = 0) :
    AbelKummer.abelSum (coverAbel 𝒞 ι hE n)
        (WeilReciprocity.divisorNorm (Kbar K F) (coverGeomField f p n) (coverGeomField f p n')
          D) =
      AbelianVariety.pointHom ((𝒞.𝒥 n').pushforward (𝒞.𝒥 n) (𝒞.transition hn)) (Kbar K F)
        (AbelKummer.abelSum (coverAbel 𝒞 ι hE n') D) := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  obtain ⟨c, hc⟩ := exists_coverAbel_restrict 𝒞 ι hE hn hinc
  rw [abelSum_divisorNorm _ _ _ c hc (fun R ↦ R.degree_eq_one_of_isAlgClosed_of_isFunctionField
    (isFunctionField_coverGeomField (hE n'))) D, hD, zero_smul, add_zero]

end Abel

/-! ### Characters of the geometric stabilizers -/

section Stab

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ)

/-- For levels `H ≤ H'` and a character `ϕ` of `Δ_H` (`levelStab`), restricting `ϕ` along
`Δ_H ⊆ Δ_{H'}` inside the geometric group (`geomStab`) is restricting it along the image of `Δ_H`
in `Δ_{H'}` (`levelStabRelHom`). This is the compatibility that `transfer_eq_of_comap_eq` asks for;
it is stated for general levels so that it is checked without unfolding them. -/
theorem comp_inclK_subgroupOfEquivOfLe_apply {A : Type*} [Monoid A] {H H' : Subgroup (Gamma ρ)}
    (h : H ≤ H') (ϕ : levelStab s H →* A) (hVU : geomStab s H ≤ geomStab s H')
    (hcomap : (levelStabRel (H := H) (H' := H') s).comap (inclK.subgroupComap (levelStab s H')) =
      (geomStab s H).subgroupOf (geomStab s H'))
    (d : (geomStab s H).subgroupOf (geomStab s H')) :
    ((ϕ.comp (inclK.subgroupComap (levelStab s H))).comp
        (Subgroup.subgroupOfEquivOfLe hVU).toMonoidHom) d =
      (ϕ.comp (levelStabRelHom s h).toMonoidHom) ⟨inclK.subgroupComap (levelStab s H') d,
        Subgroup.mem_comap.mp ((SetLike.ext_iff.mp hcomap d.1).mpr d.2)⟩ :=
  rfl

end Stab

/-! ### The Kummer character of the norm -/

section Kummer

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]

/-- **The Kummer character of a norm is the Shapiro character of the pushforward** (draft §5,
splitglobal.tex l.170–172, and l.176–177: "the coefficient map `π_{n,*}` corresponds to norm on
the geometric middle group by trace in Shapiro"). For `n ≤ n'`, if `a ∈ (K̄ · F_{n'})ˣ` has the
Kummer character `ζ_m^{Sh(v)}` on `Gal(Ω/K̄ · F_{n'})` (`HasShapiroKummer`), then its norm to
`K̄ · F_n` has the Kummer character `ζ_m^{Sh(π_* v)}` on `Gal(Ω/K̄ · F_n)`, for the pushforward
`π_* v` of `v` to the level `T/p^n` (`levelEdgeCoeffsPush`). The Kummer character of the norm is
the transfer of that of `a` from `Gal(Ω/K̄ · F_n)` to `Gal(Ω/K̄ · F_{n'})` (`hasKummer_norm`;
J. S. Milne, *Étale cohomology*, Princeton, 1980, V.1.12), since `K̄ · F_n = L_{Δ_n}`
(`levelField_geomTateLevel`), and the Shapiro character of `π_* v` is the transfer of that of
`v` from `Δ_n` to `Δ_{n'}` (`levelShapiro_push`). Here the algebra `K̄ · F_n → K̄ · F_{n'}` is the
inclusion. -/
theorem hasShapiroKummer_normU (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ)
    (hχ : Continuous χ) (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ)))
    (ζ : ℕ → Ω F) {n n' m : ℕ} (hn : n ≤ n') (hζ : ζ m ^ (p ^ m) = 1)
    [Algebra (coverGeomField f p n) (coverGeomField f p n')]
    [FiniteDimensional (coverGeomField f p n) (coverGeomField f p n')]
    (hinc : ∀ x : coverGeomField f p n,
      ((algebraMap _ (coverGeomField f p n') x : coverGeomField f p n') : Ω F) = x)
    (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n')) m hρ hχ (hq n')).V)
    (a : (coverGeomField f p n')ˣ)
    (ha : HasShapiroKummer s χ hD hρ hχ _ (hq n') (inr_mem_gammaLevel n') ζ m v
      ((a : coverGeomField f p n') : Ω F)) :
    HasShapiroKummer s χ hD hρ hχ _ (hq n) (inr_mem_gammaLevel n) ζ m
      ((levelEdgeCoeffsPush p s χ m (gammaLevel_le_of_dvd (pow_dvd_pow p hn)) hρ hχ (hq n')
        (hq n)).u v)
      ((WeilReciprocity.normU (coverGeomField f p n) a : coverGeomField f p n) : Ω F) := by
  intro β hβ σ hσ
  have := totallyDisconnectedSpace_geomKernel ρ hD
  have hle : gammaLevel ρ (p ^ n') ≤ gammaLevel ρ (p ^ n) :=
    gammaLevel_le_of_dvd (pow_dvd_pow p hn)
  -- `Δ_{n'} ≤ Δ_n`, with the fields `L_{Δ_n} = K̄ · F_n ⊆ L_{Δ_{n'}} = K̄ · F_{n'}`
  set U := geomStab s (gammaLevel ρ (p ^ n)) with hUdef
  set V := geomStab s (gammaLevel ρ (p ^ n')) with hVdef
  have hVU : V ≤ U := fun d hd ↦ levelStab_mono s hle hd
  have hUeq : levelField U = coverGeomFieldF f p n := by
    rw [hUdef, geomStab_gammaLevel s n, levelField_geomTateLevel p hF f hcont hres n (hab · · n),
      coverGeomFieldF_eq]
  have hVeq : levelField V = coverGeomFieldF f p n' := by
    rw [hVdef, geomStab_gammaLevel s n',
      levelField_geomTateLevel p hF f hcont hres n' (hab · · n'), coverGeomFieldF_eq]
  have he : (algebraMap (levelField U) (extendScalars (levelField_antitone hVU))).comp
      (coverLevelEquiv hUeq : coverGeomField f p n →+* levelField U) =
        (coverGeomFieldEquiv hVU hVeq : coverGeomField f p n' →+* _).comp
          (algebraMap (coverGeomField f p n) (coverGeomField f p n')) :=
    RingHom.ext fun x ↦ Subtype.ext (hinc x).symm
  have : FiniteDimensional (levelField U) (extendScalars (levelField_antitone hVU)) :=
    Module.Finite.of_equiv_equiv (coverLevelEquiv hUeq) (coverGeomFieldEquiv hVU hVeq) he
  -- the norm, as a norm from `L_{Δ_{n'}}` to `L_{Δ_n}`
  let a' : (levelField V)ˣ := Units.map (coverLevelEquiv hVeq).toMonoidHom a
  let bN : (levelField U)ˣ := Units.map (coverLevelEquiv hUeq).toMonoidHom
    (WeilReciprocity.normU (coverGeomField f p n) a)
  have hbN : (bN : levelField U) = Algebra.norm (levelField U)
      (⟨((a' : levelField V) : Ω F), (a' : levelField V).2⟩ :
        extendScalars (levelField_antitone hVU)) := by
    apply Subtype.ext
    change ((Algebra.norm (coverGeomField f p n) (a : coverGeomField f p n') :
      coverGeomField f p n) : Ω F) = _
    rw [Algebra.norm_eq_of_equiv_equiv (coverLevelEquiv hUeq) (coverGeomFieldEquiv hVU hVeq) he]
    rfl
  have hUcl : IsClosed (U : Set (GeomProP K F p)) := isClosed_geomStab s hρ _ (hq n)
  have hVcl : IsClosed (V : Set (GeomProP K F p)) := isClosed_geomStab s hρ _ (hq n')
  have hVo : IsOpen (V : Set (GeomProP K F p)) := isOpen_geomStab s hρ _ (hq n')
  have : CompactSpace U := isCompact_iff_compactSpace.mp hUcl.isCompact
  have := Subgroup.quotient_finite_of_isOpen (V.subgroupOf U)
    (hVo.preimage continuous_subtype_val)
  have : (V.subgroupOf U).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let ψ : V →* Multiplicative (ZMod (p ^ m)) :=
    (Additive.toMul (levelShapiro p s χ (gammaLevel ρ (p ^ n')) m hρ hχ (hq n')
      (inr_mem_gammaLevel n') v)).toMonoidHom.comp
      (inclK.subgroupComap (levelStab s (gammaLevel ρ (p ^ n'))))
  have key := hasKummer_norm hVU hUcl hVcl (ζ m) hζ ψ a' (fun α hα τ hτ ↦ ha α hα τ hτ) bN hbN β
    hβ σ hσ
  refine key.trans (congrArg (fun z : ZMod (p ^ m) ↦ ζ m ^ z.val * β) ?_)
  -- `Sh(π_* v)` is the transfer of `Sh(v)` from `Δ_n` to `Δ_{n'}`
  have hπ2 : Function.Surjective (inclK.subgroupComap (levelStab s (gammaLevel ρ (p ^ n)))) :=
    MonoidHom.subgroupComap_surjective _ _ (OuterPullback.incl _).rangeRestrict_surjective
  have hcomap : (levelStabRel s (H := gammaLevel ρ (p ^ n')) (H' := gammaLevel ρ (p ^ n))).comap
      (inclK.subgroupComap _) = V.subgroupOf U := by
    ext d
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    rfl
  have := finiteIndex_levelStabRel s (H := gammaLevel ρ (p ^ n')) (H' := gammaLevel ρ (p ^ n)) hρ
    (hq n') (hq n)
  rw [transfer_eq_of_comap_eq _ hπ2
    ((Additive.toMul (levelShapiro p s χ (gammaLevel ρ (p ^ n')) m hρ hχ (hq n')
      (inr_mem_gammaLevel n') v)).toMonoidHom.comp (levelStabRelHom s hle).toMonoidHom) hcomap _
    (comp_inclK_subgroupOfEquivOfLe_apply s hle _ hVU hcomap)]
  exact (congrArg Multiplicative.toAdd (levelShapiro_push p s χ m hle hρ hχ (hq n') (hq n)
    (inr_mem_gammaLevel n') v _)).symm

end Kummer

end SectionConjecture

end
