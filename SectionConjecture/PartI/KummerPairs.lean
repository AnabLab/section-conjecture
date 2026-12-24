import SectionConjecture.PartI.LevelShapiro
import SectionConjecture.PartI.LocalGamma
import SectionConjecture.PartI.MetroClassesLocal
import SectionConjecture.PartI.GeomCharacters
import SectionConjecture.PartI.MetroTower
import SectionConjecture.PartI.IntrinsicDivisor
import SectionConjecture.Standard.AbelJacobiTheorem
import SectionConjecture.Standard.LocalCoverField
import SectionConjecture.Foundations.JacobianPushforward

/-!
# Kummer pairs for the level coefficients

Draft §5, splitglobal.tex l.141–150 and l.174–178: the comparisons `V(H, m) ≃ J[p^m]` of the
coefficients of the edge classes with the torsion of Jacobians, at the levels `H = T/p^n` (the
covers `C_n`) and `H = T_{b,n}` (the quotients `Z_n`), are "Shapiro's lemma on the geometric
group followed by Kummer theory". This file states, as propositions on pairs `(v, x)`, what it
means for such a comparison to send `v` to `x`.

* `geomStab s H`: the geometric stabilizer `Δ_H ⊆ Δ` of a level `H`, the preimage of the Shapiro
  stabilizer `levelStab s H`; `stabValue` is the Shapiro character `Sh(v) : Δ_H → ℤ/p^m`
  (`levelShapiro`) at the image of `σ ∈ Gal(Ω/L_{Δ_H})`, and `HasShapiroKummer` says that `a` has
  the Kummer character `ζ_m^{Sh(v)}` on `Gal(Ω/L_{Δ_H})`.
* `coverGeomField f p n`: the function field `K̄ · F_n` of `C_{n,K̄}` in `Ω F`, a function field
  over the constants `K̄ = Kbar K F` (`ConstantExtension`), with the Abel–Jacobi values
  `coverAbel` of its places (`JacobianData.abel_jacobi`).
* `levelCoverField f p n U`: for `U ⊇ Δ_n`, the function field `L_U` of `C_{n,K̄}/(U/Δ_n)`, a
  subfield of `K̄ · F_n`; `divisorRestrict` is the norm of divisors from `K̄ · F_n` to it.
* `IsGlobalKummerPair`: `v ∈ V(T/p^n, m)` and `x ∈ J_n[p^m](K̄)` are paired when there are
  `a ∈ (K̄ · F_n)ˣ` and a divisor `D` with `p^m D = div a`, `x = ι(Σ D)`, and `a` has the Kummer
  character `ζ_m^{Sh(v)}`.
* `IsLocalKummerPair`: the same at the level `T_{b,n}` of `Π_v`, with `a ∈ B_Hˣ` for the function
  field `B_H` of `C_{n,K̄}/A`, `p^m N(D) = div a`, and `x = g(ι(Σ D))` for a given
  `g : J_n(K̄) → M` (in use, `J_n(K̄) → J'_n(k̄)`).
-/
noncomputable section

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry SAV TauCeti Standard.GeometricTower
open scoped TensorProduct Semidirect

section Kernel

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] {G : Type} [Group G] [TopologicalSpace G]
  (ρ : G →* ContinuousOut D)

/-- `incl Δ` is totally disconnected for a topologically finitely generated profinite `Δ`: it lies
in `Aut(Δ) × 1`, and `Aut(Δ)` is totally disconnected. -/
theorem totallyDisconnectedSpace_geomKernel (hD : IsTopologicallyFinitelyGenerated D) :
    TotallyDisconnectedSpace (geomKernel ρ) := by
  have := ContinuousAut.totallyDisconnectedSpace hD
  have h2 (x : geomKernel ρ) : ((x : OuterPullback ρ) : ContinuousAut D × G).2 = 1 := by
    obtain ⟨d, hd⟩ := x.2
    rw [← hd]
    rfl
  rw [totallyDisconnectedSpace_iff]
  exact isTotallyDisconnected_of_image
    (f := fun x : geomKernel ρ ↦ ((x : OuterPullback ρ) : ContinuousAut D × G).1)
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).continuousOn
    (fun x y h ↦ Subtype.ext (Subtype.ext (Prod.ext h ((h2 x).trans (h2 y).symm))))
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

end Kernel

section Level

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] {ρ : G →* ContinuousOut (GeomProP K F p)}
  (s : AbelianSplitting ρ)

/-- `incl : Δ → incl Δ`, onto the geometric kernel of `Π`. -/
abbrev inclK : GeomProP K F p →* geomKernel ρ := (OuterPullback.incl ρ).rangeRestrict

/-- **The geometric stabilizer `Δ_H ⊆ Δ` of a level `H`**: the preimage of the Shapiro stabilizer
`levelStab s H` under `incl`. For `H = gammaLevel ρ (p^n)` it is `Δ_n`, the geometric
fundamental group of `C_n`, since `s(incl d) = (d̄, 1)` in `Γ = T ⋊ G`. -/
abbrev geomStab (H : Subgroup (Gamma ρ)) : Subgroup (GeomProP K F p) := (levelStab s H).comap inclK

omit [TopologicalSpace G] in
/-- `G` lies in the level `T/p^n`: `inr g ∈ gammaLevel ρ (p^n)`. -/
theorem inr_mem_gammaLevel (n : ℕ) (g : tateImage ρ) :
    SemidirectProduct.inr g ∈ gammaLevel ρ (p ^ n) :=
  (powSubgroup _ _).one_mem

end Level

section Field

variable {K F : Type} [Field K] [Field F] [Algebra K F] (f : GK K F → Pi1 K F) (p n : ℕ)

/-- The inclusion `F_n → Ω F` of the function field of `C_n`, over `K`. -/
def coverEmb : coverField f p n →ₐ[K] Ω F where
  toRingHom := (coverField f p n).val.toRingHom
  commutes' _ := rfl

/-- **The function field `K̄ · F_n` of `C_{n,K̄}`** in `Ω F`, over the constants `K̄ = Kbar K F`. -/
abbrev coverGeomField : IntermediateField (Kbar K F) (Ω F) :=
  Standard.constantCompositum (Kbar K F) (coverEmb f p n)

/-- `K̄ ⊗_K F_n → K̄ · F_n`. -/
instance : Algebra (Kbar K F ⊗[K] coverField f p n) (coverGeomField f p n) :=
  (Standard.compositumTensorMap (Kbar K F) (coverEmb f p n)).toAlgebra

instance : IsScalarTower (Kbar K F) (Kbar K F ⊗[K] coverField f p n) (coverGeomField f p n) :=
  IsScalarTower.of_algebraMap_eq fun a ↦
    ((Standard.compositumTensorMap (Kbar K F) (coverEmb f p n)).commutes a).symm

variable {f p n} in
/-- `K̄ · F_n` is the field of fractions of `K̄ ⊗_K F_n`. -/
theorem isFractionRing_coverGeomField [CharZero K]
    (hE : IsCurveFunctionField K (coverField f p n)) :
    IsFractionRing (Kbar K F ⊗[K] coverField f p n) (coverGeomField f p n) :=
  ConstantExtension.isFractionRing_tensor_of_adjoin hE (coverEmb f p n) _ rfl
    (Standard.compositumTensorMap (Kbar K F) (coverEmb f p n))
    fun x ↦ (Standard.compositumTensorMap_tmul (Kbar K F) (coverEmb f p n) 1 x).trans
      (by rw [map_one, one_mul])

variable {f p n} in
/-- `K̄ · F_n` is a function field over `K̄`. -/
theorem isFunctionField_coverGeomField [CharZero K]
    (hE : IsCurveFunctionField K (coverField f p n)) :
    TauCeti.IsFunctionField (Kbar K F) (coverGeomField f p n) := by
  have := isFractionRing_coverGeomField hE
  have : CharZero (Kbar K F) :=
    charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
  have hC : IsCurveFunctionField (Kbar K F) (coverGeomField f p n) := ConstantExtension.curve hE _
  have : Algebra.EssFiniteType (Kbar K F) (coverGeomField f p n) :=
    IntermediateField.fg_top_iff.mp hC.fg
  exact TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hC.trdeg_eq_one

/-- `F ⊆ K̄ · F_n`. -/
theorem algebraMap_mem_coverGeomField (y : F) : algebraMap F (Ω F) y ∈ coverGeomField f p n :=
  IntermediateField.subset_adjoin _ _ ⟨⟨_, (coverField f p n).algebraMap_mem y⟩, rfl⟩

end Field

section LevelCoverField

variable {K F : Type} [Field K] [Field F] [Algebra K F] (f : GK K F → Pi1 K F) (p n : ℕ)
  (U : Subgroup (GeomProP K F p))

/-- `L_U = levelField U` as a field over the constants `K̄`. -/
def levelGeomField {p : ℕ} (U : Subgroup (GeomProP K F p)) : IntermediateField (Kbar K F) (Ω F) :=
  { (levelField U).toSubfield with algebraMap_mem' := constants_mem_levelField U }

/-- **The function field of `C_{n,K̄}/A`** for an open `U ⊇ Δ_n` with `U/Δ_n = A ⊆ T/p^n`:
`L_U ∩ K̄ · F_n`. For `Δ_n ⊆ U` it is `L_U` itself, since then `L_U ⊆ L_{Δ_n} = K̄ · F_n`;
the intersection makes it a subfield of `K̄ · F_n` without the hypotheses on `f` that this
needs. -/
abbrev levelCoverField : IntermediateField (Kbar K F) (Ω F) :=
  levelGeomField U ⊓ coverGeomField f p n

instance : Algebra (levelCoverField f p n U) (coverGeomField f p n) :=
  (IntermediateField.inclusion inf_le_right).toAlgebra

instance : IsScalarTower (Kbar K F) (levelCoverField f p n U) (coverGeomField f p n) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- `K̄ · F_n` is algebraic over `L_U ∩ K̄ · F_n`, which contains `F`. -/
instance : Algebra.IsAlgebraic (levelCoverField f p n U) (coverGeomField f p n) := by
  let g : F →+* levelCoverField f p n U :=
    (algebraMap F (Ω F)).codRestrict (levelCoverField f p n U).toSubalgebra.toSubsemiring
      fun y ↦ ⟨(levelField U).algebraMap_mem y, algebraMap_mem_coverGeomField f p n y⟩
  let : Algebra F (levelCoverField f p n U) := g.toAlgebra
  let : Algebra F (coverGeomField f p n) :=
    ((algebraMap (levelCoverField f p n U) (coverGeomField f p n)).comp g).toAlgebra
  have : IsScalarTower F (levelCoverField f p n U) (coverGeomField f p n) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let e : coverGeomField f p n →ₐ[F] Ω F :=
    { toRingHom := (coverGeomField f p n).val.toRingHom, commutes' := fun _ ↦ rfl }
  have : Algebra.IsAlgebraic F (coverGeomField f p n) :=
    ⟨fun x ↦ (isAlgebraic_algHom_iff e Subtype.val_injective).mp
      (Algebra.IsAlgebraic.isAlgebraic (e x))⟩
  exact Algebra.IsAlgebraic.tower_top (K := F) (L := levelCoverField f p n U)
    (A := coverGeomField f p n)

variable {f p n} in
/-- `L_U ∩ K̄ · F_n` is a function field over `K̄`. -/
theorem isFunctionField_levelCoverField [CharZero K]
    (hE : IsCurveFunctionField K (coverField f p n)) :
    TauCeti.IsFunctionField (Kbar K F) (levelCoverField f p n U) :=
  TauCeti.IsFunctionField.of_isAlgebraic_top (E := levelCoverField f p n U)
    (isFunctionField_coverGeomField hE)

/-- **The norm of divisors** from `K̄ · F_n` to `L_U ∩ K̄ · F_n`: `P ↦ P|_{L_U}`. Over the
algebraically closed `K̄` every residue degree is one, so this is the norm of divisors
`N(P) = f(P|P') · P'` (J.-P. Serre, *Local fields*, GTM 67, Springer, 1979, Chapter I, §5), and
`div N(a) = N(div a)` (`WeilReciprocity.principal_normU`). -/
def divisorRestrict (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)) :
    TauCeti.Divisor (Kbar K F) (levelCoverField f p n U) :=
  Finsupp.mapDomain (fun P ↦ TauCeti.Place.restrict (Kbar K F) (levelCoverField f p n U) P) D

end LevelCoverField

section Abel

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] {f : GK K F → Pi1 K F}
  {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p) (ι : Kbar K F ≃ₐ[K] AlgebraicClosure K)
  (hE : ∀ n, IsCurveFunctionField K (coverField f p n))

/-- **The Abel–Jacobi values of the places of `K̄ · F_n`**: the value of the Abel–Jacobi map of
`𝒥 n` (based at `c₀ n`, transported along `ι⁻¹`) at the centre of the place on `C_n(K̄)`
(`ConstantExtension.tensorCentre`). By `JacobianData.abel_jacobi`, their sums over degree-zero
divisors identify `Pic⁰(K̄ · F_n)` with `J_n(K̄)`; on degree-zero divisors they do not depend on
the base point. -/
def coverAbel (n : ℕ) (R : TauCeti.Place (Kbar K F) (coverGeomField f p n)) :
    (ofTC (𝒞.𝒥 n).J).Point (Kbar K F) :=
  haveI := isFractionRing_coverGeomField (hE n)
  haveI : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  abelValue (ofTC (𝒞.𝒥 n).J)
    ((𝒞.𝒥 n).abelJacobi (Kbar K F) (SmoothProjCurve.extendPoint ι.symm.toAlgHom (𝒞.c₀ n)))
    (AlgHom.id K _)
    (ConstantExtension.tensorCentre (𝒞.ηC n) (isFunctionField_coverGeomField (hE n)) R)

end Abel

section Shapiro

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {p : ℕ} [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ) (hχ : Continuous χ)
  (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)] (hH : IsOpen (H : Set (Gamma ρ)))
  (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)

/-- The Shapiro character `Sh(v) : Δ_H → ℤ/p^m` of `v ∈ V(H, m)` (`levelShapiro`) at the image
`σ̄ ∈ Δ_H` of `σ ∈ Gal(Ω/L_{Δ_H})`. -/
def stabValue (m : ℕ) (v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V) (σ : Gal(Ω F/F))
    (hσ : σ ∈ geomPreimage K F p (geomStab s H)) : ZMod (p ^ m) :=
  haveI := totallyDisconnectedSpace_geomKernel ρ hD
  Multiplicative.toAdd (Additive.toMul (levelShapiro p s χ H m hρ hχ hH hHG v)
    ⟨inclK (project K F p ⟨σ, geomPreimage_le_ker_res _ hσ⟩),
      project_mem_of_mem_geomPreimage _ hσ⟩)

/-- **`a` has the Kummer character `ζ_m^{Sh(v)}`** on `Gal(Ω/L_{Δ_H})`: `σ α = ζ_m^{Sh(v)(σ̄)} α`
for every `p^m`-th root `α` of `a` and every `σ ∈ Gal(Ω/L_{Δ_H})`, where `σ̄ ∈ Δ_H` is the image
of `σ` (`stabValue`). -/
def HasShapiroKummer (ζ : ℕ → Ω F) (m : ℕ) (v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V)
    (a : Ω F) : Prop :=
  ∀ α : Ω F, α ^ (p ^ m) = a → ∀ (σ : Gal(Ω F/F)) (hσ : σ ∈ geomPreimage K F p (geomStab s H)),
    σ α = ζ m ^ (stabValue s χ hD hρ hχ H hH hHG m v σ hσ).val * α

end Shapiro

section Pair

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ) (hχ : Continuous χ)
  (ι : Kbar K F ≃ₐ[K] AlgebraicClosure K) (hE : ∀ n, IsCurveFunctionField K (coverField f p n))

/-- **Global Kummer pairs** (draft §5, splitglobal.tex l.141–150, "Shapiro on the geometric
group followed by Kummer theory"): `v ∈ V(T/p^n, m)` and `x ∈ J_n[p^m](K̄)` are paired, for a
system `ζ` of roots of unity, when there are `a ∈ (K̄ · F_n)ˣ` and a divisor `D` of `K̄ · F_n / K̄`
with `p^m D = div a`, `x = ι(Σ D)` (the Abel–Jacobi sum `coverAbel`), and `a` has the Kummer
character `ζ_m^{Sh(v)}` on `Gal(Ω/K̄ · F_n)` (`HasShapiroKummer`; the stabilizer of the level is
`Δ_n`, and `L_{Δ_n} = K̄ · F_n`). -/
def IsGlobalKummerPair (ζ : ℕ → Ω F) (n m : ℕ) [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ)))
    (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).V)
    (x : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (AlgebraicClosure K)) m) : Prop :=
  ∃ (a : (coverGeomField f p n)ˣ) (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)),
    ((p ^ m : ℕ) : ℤ) • D = TauCeti.Divisor.principal (isFunctionField_coverGeomField (hE n)) a ∧
    (ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D) =
      (x : (ofTC (𝒞.𝒥 n).J).Point (AlgebraicClosure K)) ∧
    HasShapiroKummer s χ hD hρ hχ _ hq (inr_mem_gammaLevel n) ζ m v
      ((a : coverGeomField f p n) : Ω F)

variable {k : Type} [Field k] (ιG : Field.absoluteGaloisGroup k →* G) (hιc : Continuous ιG)
  {L : Subgroup (TopologicalAbelianization (GeomProP K F p))} (hL : IsImageStable (ρ.comp ιG) L)
  (b : ℕ)

/-- **Local Kummer pairs** (draft §5, splitglobal.tex l.174–178; splitlocal.tex l.21–60): for the
local level `H = T_{b,n} ⋊ G_k` (`localLevel`) with geometric stabilizer `Δ_H ⊇ Δ_n`
(`geomStab`), `B_H = L_{Δ_H}` is the function field of `C_{n,K̄}/A` for `A = Δ_H/Δ_n`
(`levelCoverField`), whose base change to `k̄` is that of `Z_n`. Given `g : J_n(K̄) → M` (in
use, `J_n(K̄) → J_n(k̄) → J_{C_n}(k̄) → J'_n(k̄)`), `u ∈ V(H, m)` and `x ∈ M[p^m]` are paired when
there are `a ∈ B_Hˣ` and a divisor `D` of `K̄ · F_n` with `p^m N(D) = div a` for the norm `N`
to `B_H` (`divisorRestrict`), `x = g(ι(Σ D))`, and `a` has the Kummer character `ζ_m^{Sh(u)}` on
`Gal(Ω/B_H)` (`HasShapiroKummer` for the restricted splitting). -/
def IsLocalKummerPair (ζ : ℕ → Ω F) (n m : ℕ)
    [Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n)]
    (hH : IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG))))
    {M : Type} [AddCommGroup M] (g : (ofTC (𝒞.𝒥 n).J).Point (AlgebraicClosure K) →+ M)
    (u : (levelEdgeCoeffs p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n) m
      (hρ.comp hιc) (hχ.comp hιc) hH).V)
    (x : TateModuleLevel p M m) : Prop :=
  ∃ (a : (levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ)
    (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)),
    ((p ^ m : ℕ) : ℤ) • divisorRestrict f p n _ D =
      TauCeti.Divisor.principal (isFunctionField_levelCoverField _ (hE n)) a ∧
    g ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D)) = (x : M) ∧
    HasShapiroKummer (s.comap ιG hιc) (χ.comp ιG) hD (hρ.comp hιc) (hχ.comp hιc) _ hH
      (fun t ↦ gammaLevel_le_localLevel hL b n (inr_mem_gammaLevel n t)) ζ m u
      (a.1 : Ω F)

end Pair

end SectionConjecture

/-- Only a test of CI. -/
theorem SectionConjecture.lightBuildTest : 1 + 1 = 2 := rfl
