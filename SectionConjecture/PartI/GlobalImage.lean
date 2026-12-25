import SectionConjecture.PartI.GlobalImageLocal
import SectionConjecture.PartI.LocalPairing
import SectionConjecture.PartI.PermutationLevels
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The global image in the local group (P3)

Step P3 of the proof of Theorem 5.1 (#708), draft §5, splitglobal.tex l.348–376: "The global
image in this local group has dimension at least `dim(J_n)[L_j:K][K_v:ℚ_p]`,
`dim(J_n) = 1 + (g−1)p^{2gn}`."

The local group is `H²(Π_v, ℚ_p[Γ/P](1))` of P2 (`LocalPairing.lean`, #707), for
`P = T^{p^n} ⋊ H` with `H` an open subgroup of the image `G = im(G_K → Aut T)`: this is P1's
`PartI.affineLevel (tateImageAction ρ) (p ^ n) H` (`PermutationLevels.lean`, l.308–311). Here
`Γ/P = T_n × G/H` (`affineLevelQuotientEquiv`), and `L = L_j` is the field cut out by the preimage
of `H` in `G_K`, so `[L : K] = [G : H]` (`finrank_levelField`) and
`[Γ : P] = p^{2gn}[L : K]` (`metro_index`, l.304–318).

* `localToGlobalHom`: the map `Π_v → Π` as a continuous homomorphism, for `G = G_{K,S}`.
* `localH2_finrank_eq` and `exists_global_of_orthogonal`: the local dimension calculation and
  the Poitou–Tate argument on the middle graded piece, from the inputs of
  `GlobalImageLocal.lean`.
* `globalImage_finrank_ge`: the bound `eq:pt` for the image of the restriction
  `H²(Π, ℚ_p[Γ/P](1)) → H²(Π_v, ℚ_p[Γ/P](1))`, at a place `v ∣ p` given by an embedding
  `ι : K̄ → k̄` into a completion `k = K_v`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti

open scoped Semidirect

open Module in
/-- If every vector in `ker r` orthogonal to `range f` lies in the sum of `range f` and the
orthogonal of `ker r`, the dimension of `range f` is at least half the dimension of `Y` minus
the rank of `r`. -/
theorem half_finrank_le_of_orthogonal {K X Y Z D : Type} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] [AddCommGroup D] [Module K D] [FiniteDimensional K Y]
    (f : X →ₗ[K] Y) (r : Y →ₗ[K] Z) (B : Y →ₗ[K] Y →ₗ[K] D)
    (hD : finrank K D = 1) (hinj : Function.Injective B)
    (ho : ∀ y, r y = 0 → (∀ x, B y (f x) = 0) →
      ∃ x, ∀ z, r z = 0 → B (y - f x) z = 0)
    (m : ℕ) (hm : 2 * m + 2 * finrank K (LinearMap.range r) ≤ finrank K Y) :
    m ≤ finrank K (LinearMap.range f) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_of_finrank_eq_one hD
  let b : Y →ₗ[K] Dual K Y := B.compr₂ e.symm.toLinearMap
  have hb : Function.Injective b := by
    intro y z h
    apply hinj
    ext w
    apply e.symm.injective
    exact LinearMap.congr_fun h w
  let E := LinearEquiv.ofInjectiveOfFinrankEq b hb (Subspace.dual_finrank_eq (K := K) (V := Y)).symm
  let orth (U : Submodule K Y) : Submodule K Y := U.dualAnnihilator.comap b
  have mem_orth (U : Submodule K Y) (y : Y) : y ∈ orth U ↔ ∀ z ∈ U, B y z = 0 := by
    change b y ∈ U.dualAnnihilator ↔ _
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro h z hz
      exact e.symm.injective ((h z hz).trans e.symm.map_zero.symm)
    · intro h z hz
      change e.symm (B y z) = 0
      rw [h z hz, map_zero]
  have dim_orth (U : Submodule K Y) : finrank K U + finrank K (orth U) = finrank K Y := by
    have he : finrank K (orth U) = finrank K U.dualAnnihilator :=
      (E.ofSubmodule' U.dualAnnihilator).finrank_eq
    rw [he]
    exact Subspace.finrank_add_finrank_dualAnnihilator_eq U
  let U := LinearMap.range f
  let V := LinearMap.ker r
  have hle : V ⊓ orth U ≤ U ⊔ orth V := by
    intro y hy
    obtain ⟨x, hx⟩ := ho y hy.1 (fun x ↦ (mem_orth U y).mp hy.2 (f x) ⟨x, rfl⟩)
    have hfx : f x ∈ U := ⟨x, rfl⟩
    have hsub : y - f x ∈ orth V := (mem_orth V _).mpr hx
    have hsum := Submodule.add_mem_sup hfx hsub
    rwa [add_comm, sub_add_cancel] at hsum
  have hdim := Submodule.finrank_mono hle
  have hinter := Submodule.finrank_sup_add_finrank_inf_eq V (orth U)
  have hsum := Submodule.finrank_add_le_finrank_add_finrank U (orth V)
  have hsup := (V ⊔ orth U).finrank_le
  have hU := dim_orth U
  have hV := dim_orth V
  have hr : finrank K (LinearMap.range r) + finrank K V = finrank K Y :=
    r.finrank_range_add_finrank_ker
  change m ≤ finrank K U
  omega

/-- Restriction to the geometric group in degree two, with rational coefficients.
The kernel is the first step of the Hochschild–Serre filtration. -/
abbrev resGeomRat {D G : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
    {p : ℕ} [Fact p.Prime] (M : TopRep ℚ_[p] (OuterPullback ρ)) :
    continuousCohomology 2 M →ₗ[ℚ_[p]]
      continuousCohomology 2 (TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) M) :=
  (ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2).hom.toLinearMap

section GlobalImage

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra K k]
  (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- The quotient map `G_K → G_{K,S}` as a homomorphism, the `π` of P2 for `G = G_{K,S}`. -/
abbrev galSHom : GK K F →* PartI.GalS K (Kbar K F) (S : Set ℕ) :=
  (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom

omit [NumberField K] [CharZero F] in
/-- The quotient map `G_K → G_{K,S}` is continuous. -/
theorem continuous_galSHom : Continuous (galSHom (K := K) (F := F) S) :=
  (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous_toFun

/-- **The map `Π_v → Π`** (`localToGlobal` of P2) for `G = G_{K,S}`, as a continuous
homomorphism. -/
def localToGlobalHom :
    OuterPullback (localOuter p (galSHom S) k ι (ρ := ρ)) →ₜ* OuterPullback ρ where
  toMonoidHom := localToGlobal (ρ := ρ) p (galSHom S) k ι
  continuous_toFun := OuterPullback.continuous_comap _ _
    ((Standard.galSMk (S : Set ℕ)).continuous.comp (Standard.decompHom ι).continuous)

variable {S p k ι} in
/-- **Localization** `Hᵐ(Π, M) → Hᵐ(Π_v, M)`: restriction along `Π_v → Π`. -/
abbrev locH (M : TopRep ℚ_[p] (OuterPullback ρ)) (m : ℕ) :
    continuousCohomology m M ⟶
      continuousCohomology m (TopRep.res (localToGlobalHom S p k ι (ρ := ρ)).toMonoidHom M) :=
  ContinuousCohomology.map (localToGlobalHom S p k ι) (𝟙 _) m

/-- **Local dimension in the Hochschild–Serre filtration** (draft §5, `splitglobal.tex`
l.331–351 and l.374–376, `eq:pt`). Under Shapiro the outside pieces are lines in perfect
duality for each place of the level field over `v`. The top piece is the image of
geometric restriction. The middle pieces are the local `H¹` groups of the Jacobian of
the cover. Their total dimension is twice the Hurwitz genus times `[L : K][k : ℚ_p]`,
by the local Euler characteristic formula and vanishing in degrees zero and two.
This step needs further decomposition. -/
theorem localH2_finrank_eq (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (s : AbelianSplitting ρ)
    (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((galSHom S).comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (galSHom S g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (n : ℕ) (H : Subgroup (tateImage ρ)) (hH : IsOpen (H : Set (tateImage ρ)))
    (hP : IsOpen (PartI.affineLevel (tateImageAction ρ) (p ^ n) H : Set (Gamma ρ)))
    [Finite (Gamma ρ ⧸ PartI.affineLevel (tateImageAction ρ) (p ^ n) H)] :
    let P := PartI.affineLevel (tateImageAction ρ) (p ^ n) H
    let v := (localToGlobalHom S p k ι (ρ := ρ)).toMonoidHom
    let M := TopRep.res v (ratPermRep p s χ P)
    Module.finrank ℚ_[p] (continuousCohomology 2 M) =
      2 * ((1 + (genus K F - 1) * p ^ (2 * genus K F * n)) * H.index * Module.finrank ℚ_[p] k) +
        2 * Module.finrank ℚ_[p] (LinearMap.range (resGeomRat M)) := by
  exact finrank_localH2_eq p s χ (galSHom S) k ι hF hg hρ hχ
    (Standard.galSMk (S : Set ℕ)).continuous hπ hcyc n H hP

/-- **Orthogonality on the middle graded piece** (draft §5, `splitglobal.tex` l.352–375).
Let `y` be a local class of geometric degree zero orthogonal to the global image. Its
middle component annihilates the global `H¹` image since global degree-zero classes
surject onto the middle term. Extend by zero at places away from `v` and apply Poitou–Tate
duality to lift this component globally. Subtracting the localization of such a lift
leaves a class in the bottom filtration step, orthogonal to the whole degree-zero kernel.
This step needs further decomposition. -/
theorem exists_global_of_orthogonal (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (s : AbelianSplitting ρ)
    (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((galSHom S).comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (galSHom S g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (n : ℕ) (H : Subgroup (tateImage ρ)) (hH : IsOpen (H : Set (tateImage ρ)))
    (hP : IsOpen (PartI.affineLevel (tateImageAction ρ) (p ^ n) H : Set (Gamma ρ)))
    [Finite (Gamma ρ ⧸ PartI.affineLevel (tateImageAction ρ) (p ^ n) H)] :
    let P := PartI.affineLevel (tateImageAction ρ) (p ^ n) H
    let v := (localToGlobalHom S p k ι (ρ := ρ)).toMonoidHom
    let M := ratPermRep p s χ P
    let r := resGeomRat (TopRep.res v M)
    let f := (locH (S := S) (k := k) (ι := ι) M 2).hom.toLinearMap
    let B := ((dotPairing p s χ P).res v).cup 2 2
    ∀ y, r y = 0 → (∀ x, B y (f x) = 0) →
      ∃ x, ∀ z, r z = 0 → B (y - f x) z = 0 := by
  intro P v M r f B
  exact exists_forall_sub_of_exists_sub_eq (fun a ↦ r a) (fun a ↦ f a)
    (fun u ↦ (inflH2 p s χ (galSHom S) k ι P).hom u) (fun a b ↦ B a b)
    (exists_sub_eq_inflH2 S p k ι hF hg hp hpS s χ hρ hχ hπ hcyc hk n H hH hP)
    fun u z hz ↦ cup_inflH2_eq_zero p s χ (galSHom S) k ι hF hg hρ
      (Standard.galSMk (S : Set ℕ)).continuous hπ hcyc P hP u z hz

/-- **The lower bound `eq:pt` for the global image** (draft §5, splitglobal.tex l.348–376). Let
`K` be a number field, `F/K` the function field of a curve of genus `g ≥ 2`, `S` a finite set of
primes containing the odd prime `p`, and `ρ : G_{K,S} → Out(Δ)` a continuous outer action on
`Δ = GeomProP K F p` through which the outer action of `π₁(X)` descends, with `χ` the
cyclotomic character. Let `k = K_v` be the completion at a place `v ∣ p`, given by `K → k`
with `k = ℚ_p · K`, and `ι : K̄ → k̄` an embedding. Let `H ≤ G = im(G_{K,S} → Aut T)` be open and
`P = T^{p^n} ⋊ H` (`PartI.affineLevel`), so that `[L : K] = [G : H]` for the field `L` cut out
by `H`. Then the image of
the restriction `H²(Π, ℚ_p[Γ/P](1)) → H²(Π_v, ℚ_p[Γ/P](1))` has dimension at least
`dim(J_n) [L : K] [K_v : ℚ_p]`, with `dim(J_n) = 1 + (g−1)p^{2gn}` (Hurwitz).

Proof sketch (l.355–376). By Shapiro, `H²(Π, ℚ_p[Γ/P](1))` is computed over `L` with the twisted
permutation coefficients of `C_n`, and the local group is the sum over the places `w ∣ v` of `L`.
The global classes of geometric degree zero surject onto the middle term
`H¹(G_{L,S}, V_p J_n)` (`exists_levelEdgeMod_eq`, G3), and restriction is compatible with the
edge maps. By Poitou–Tate duality and the Weil self-duality of `V_p J_n`, the image of
`H¹(G_{L,S}, V_p J_n)` in `⊕_{w ∈ S} H¹(L_w, V_p J_n)` is its own annihilator, so its projection
to the places over `v` contains its own annihilator. There
`dim H¹(L_w, V_p J_n) = 2 dim(J_n) [L_w : ℚ_p]` by the local Euler characteristic formula
(#609), since `H⁰` and `H²` vanish. J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number
Fields*, 2nd ed., Springer, 2008, Theorem 8.6.10 and Theorem 7.3.1; J. S. Milne, *Arithmetic
Duality Theorems*, 2nd ed., 2006, Chapter I, Theorem 4.10. -/
theorem globalImage_finrank_ge (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (s : AbelianSplitting ρ)
    (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((galSHom S).comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (galSHom S g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (n : ℕ) (H : Subgroup (tateImage ρ)) (hH : IsOpen (H : Set (tateImage ρ)))
    (hP : IsOpen (PartI.affineLevel (tateImageAction ρ) (p ^ n) H : Set (Gamma ρ)))
    [Finite (Gamma ρ ⧸ PartI.affineLevel (tateImageAction ρ) (p ^ n) H)] :
    (1 + (genus K F - 1) * p ^ (2 * genus K F * n)) * H.index * Module.finrank ℚ_[p] k ≤
      Module.finrank ℚ_[p] (LinearMap.range
        (locH (S := S) (k := k) (ι := ι)
          (ratPermRep p s χ (PartI.affineLevel (tateImageAction ρ) (p ^ n) H))
          2).hom.toLinearMap) := by
  let P := PartI.affineLevel (tateImageAction ρ) (p ^ n) H
  let v := (localToGlobalHom S p k ι (ρ := ρ)).toMonoidHom
  have hpair := localPairing_perfect p s χ (galSHom S) p k ι hF
    (le_trans (by decide : 1 ≤ 2) hg) hρ hχ (continuous_galSHom S) hπ hcyc P hP
  have hd := localH2_finrank_eq S p k ι hF hg hp hpS s χ hρ hχ hπ hcyc hk n H hH hP
  have ho := exists_global_of_orthogonal S p k ι hF hg hp hpS s χ hρ hχ hπ hcyc hk n H hH hP
  let M := ratPermRep p s χ P
  let f := (locH (S := S) (k := k) (ι := ι) M 2).hom.toLinearMap
  have : FiniteDimensional ℚ_[p] (continuousCohomology 2 (TopRep.res v M)) := hpair.1
  exact half_finrank_le_of_orthogonal f (resGeomRat (TopRep.res v M))
    (((dotPairing p s χ P).res v).cup 2 2) hpair.2.1 hpair.2.2.1 ho _ hd.ge

end GlobalImage

end SectionConjecture

end
