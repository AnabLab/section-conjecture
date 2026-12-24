import SectionConjecture.PartI.GeomCharacters
import SectionConjecture.PartI.MetroIndex
import SectionConjecture.PartI.AbelianCovers
import SectionConjecture.PartI.SplittingDescent
import SectionConjecture.PartI.GammaTopology
import SectionConjecture.Standard.CoverInvariants

/-!
# The geometric function fields of the covers `C_n`

Let `Δ = GeomProP K F p`, `T = Δ^{ab}`, and `Δ_n ≤ Δ` the kernel of `Δ → T/p^n` (`geomTateLevel`).
For a splitting `f` of the geometrically pro-`p` abelian quotient of `π₁(X)` with covers `C_n`
(function field `F_n = coverField f p n`), this file shows that the fixed field of `Δ_n` in `Ω` is
the compositum `F K̄ · F_n` (`levelField_geomTateLevel`), the function field of `C_{n,K̄}`. So the
subgroup of `Gal(Ω/F)` fixing `F K̄ · F_n` is the preimage of `Δ_n` (`geomPreimage_geomTateLevel`),
which is what the Kummer description of the level coefficients `V(T/p^n, m)` (#1313) needs.

* `mem_abelianLevel_iff`: an element of the geometric fundamental group `Δ_X` lies in
  `abelianLevel K F p n` exactly when its image in `Δ` lies in `Δ_n`. The image of
  `abelianLevel` lies in `Δ_n` (`abelianLevel_le_map_comap_powRange`), and both have index
  `p^{2gn}` (`Standard.relIndex_abelianLevel`, `index_powRange_geomTate`).
* `geomPreimage_geomTateLevel`: the preimage of `Δ_n` is `ker(res) ∩ f(G_K)·Δ_n`, as the geometric
  part of `f(G_K)·Δ_n` is `Δ_n` (`coverSubgroup_inf_ker`).
* `levelField_geomTateLevel`: the fixed field of `Δ_n` is `base K F ⊔ coverField f p n`.
-/

noncomputable section

namespace SectionConjecture.Standard.GeometricTower

open IntermediateField

variable {K F : Type} [Field K] [Field F] [Algebra K F] (p : ℕ)

variable (K F) in
/-- **The level-`p^n` subgroup `Δ_n` of `Δ = GeomProP K F p`**: the kernel of `Δ → T/p^n`, where
`T = Δ^{ab}` (draft §5, splitglobal.tex l.11–12). -/
def geomTateLevel (n : ℕ) : Subgroup (GeomProP K F p) :=
  (powSubgroup (GeomTate K F p) (p ^ n)).comap (QuotientGroup.mk' _)

theorem mem_geomTateLevel (n : ℕ) (d : GeomProP K F p) :
    d ∈ geomTateLevel K F p n ↔ (QuotientGroup.mk' _ d : GeomTate K F p) ∈ powSubgroup _ (p ^ n) :=
  Iff.rfl

/-- **`Δ_n` is the image of `abelianLevel`**: an element `g` of the geometric fundamental group
lies in `abelianLevel K F p n` exactly when its image in `Δ = GeomProP K F p` lies in `Δ_n`. -/
theorem mem_abelianLevel_iff [CharZero K] (hF : IsCurveFunctionField K F) [Fact p.Prime]
    (n : ℕ) (g : (pi1Res K F).ker) :
    (g : Pi1 K F) ∈ abelianLevel K F p n ↔ geomProPMk K F p g ∈ geomTateLevel K F p n := by
  set R := (powMonoidHom (p ^ n) : GeomTate K F p →* GeomTate K F p).range
  have hR : (powSubgroup (GeomTate K F p) (p ^ n) : Set (GeomTate K F p)) = R := by
    rw [coe_powSubgroup, MonoidHom.coe_range]
    rfl
  have hmem : ∀ d : GeomProP K F p, d ∈ geomTateLevel K F p n ↔ QuotientGroup.mk' _ d ∈ R :=
    fun d ↦ by
      rw [mem_geomTateLevel, ← SetLike.mem_coe, hR, SetLike.mem_coe]
  -- `A = Δ_n ∩ Δ_X` and `B` = the preimage of `T^{p^n}` in `Δ_X`.
  set A := (abelianLevel K F p n).subgroupOf (pi1Res K F).ker
  set B := R.comap (geomTateMk K F p)
  have hAB : A ≤ B := fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := PartI.abelianLevel_le_map_comap_powRange K F p n hx
    rw [show y = x from Subtype.ext hyx] at hy
    exact hy
  have hsurj : Function.Surjective (geomTateMk K F p) :=
    (QuotientGroup.mk'_surjective _).comp (geomProPMk_surjective K F p)
  have hA : A.index = p ^ (2 * genus K F * n) := Standard.relIndex_abelianLevel hF p n
  have hB : B.index = p ^ (2 * genus K F * n) := by
    rw [Subgroup.index_comap_of_surjective R hsurj]
    exact PartI.index_powRange_geomTate K F hF p n
  have hBA : B ≤ A := by
    have hpos : B.index ≠ 0 := by
      rw [hB]
      exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have h1 := Subgroup.relIndex_mul_index hAB
    rw [hA, ← hB] at h1
    have h2 : A.relIndex B = 1 := by
      have := h1.trans (one_mul B.index).symm
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hpos) this
    exact Subgroup.relIndex_eq_one.mp h2
  change g ∈ A ↔ _
  rw [hmem]
  exact ⟨fun h ↦ hAB h, fun h ↦ hBA h⟩

/-- **The preimage of `Δ_n` in `Gal(Ω/F)`** is `ker(res) ∩ f(G_K)·Δ_n`: for `σ` fixing the
constants, the image of `σ` in `π₁(X)` lies in `f(G_K)·Δ_n` exactly when it lies in `Δ_n`
(`coverSubgroup_inf_ker`), and that happens exactly when its image in `Δ` lies in `Δ_n`
(`mem_abelianLevel_iff`). -/
theorem geomPreimage_geomTateLevel [CharZero K] (hF : IsCurveFunctionField K F) [Fact p.Prime]
    (f : GK K F → Pi1 K F) (hres : ∀ g, pi1Res K F (f g) = g) (n : ℕ)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n) :
    geomPreimage K F p (geomTateLevel K F p n) =
      (res K F).ker ⊓ (coverSubgroup f p n).comap (QuotientGroup.mk' (inertiaKernel K F)) := by
  have key : ∀ (σ : Gal(Ω F/F)) (h : σ ∈ (res K F).ker),
      project K F p ⟨σ, h⟩ ∈ geomTateLevel K F p n ↔
        QuotientGroup.mk' (inertiaKernel K F) σ ∈ coverSubgroup f p n := fun σ h ↦ by
    change geomProPMk K F p ⟨QuotientGroup.mk' (inertiaKernel K F) σ, h⟩ ∈
      geomTateLevel K F p n ↔ _
    rw [← mem_abelianLevel_iff p hF n, ← coverSubgroup_inf_ker f hres p n hab]
    exact ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, h⟩⟩
  ext σ
  rw [mem_geomPreimage, Subgroup.mem_inf, Subgroup.mem_comap]
  exact ⟨fun ⟨h, hσ⟩ ↦ ⟨h, (key σ h).mp hσ⟩, fun ⟨h, hσ⟩ ↦ ⟨h, (key σ h).mpr hσ⟩⟩

/-- **`Gal(Ω / F K̄ · F_n)` is the preimage of `Δ_n`** (draft §5, splitglobal.tex l.11–12 and
l.142–144). By `geomPreimage_geomTateLevel` both are `ker(res) ∩ f(G_K)·Δ_n`. The subgroup
`f(G_K)·Δ_n` is open (`isOpen_coverSubgroup`), hence closed, so it is the fixing subgroup of its
fixed field `F_n`. -/
theorem fixingSubgroup_base_sup_coverField [CharZero K] (hF : IsCurveFunctionField K F)
    [Fact p.Prime] (f : GK K F → Pi1 K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g) (n : ℕ)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n) :
    (base K F ⊔ coverField f p n).fixingSubgroup = geomPreimage K F p (geomTateLevel K F p n) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hcl : IsClosed (((coverSubgroup f p n).comap (QuotientGroup.mk' (inertiaKernel K F)) :
      Subgroup Gal(Ω F/F)) : Set Gal(Ω F/F)) :=
    (Subgroup.isClosed_of_isOpen _ (isOpen_coverSubgroup hF f hcont hres p n hab)).preimage
      QuotientGroup.continuous_mk
  have hcov : (coverField f p n).fixingSubgroup =
      (coverSubgroup f p n).comap (QuotientGroup.mk' (inertiaKernel K F)) :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, hcl⟩
  rw [fixingSubgroup_sup, fixing_base K F, hcov, geomPreimage_geomTateLevel p hF f hres n hab]

/-- **The fixed field of `Δ_n` is `F K̄ · F_n`**, the function field of `C_{n,K̄}`:
`levelField (geomTateLevel n) = base K F ⊔ coverField f p n`. -/
theorem levelField_geomTateLevel [CharZero K] (hF : IsCurveFunctionField K F) [Fact p.Prime]
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g) (n : ℕ)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n) :
    levelField (geomTateLevel K F p n) = base K F ⊔ coverField f p n := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  rw [levelField, ← fixingSubgroup_base_sup_coverField p hF f hcont hres n hab,
    InfiniteGalois.fixedField_fixingSubgroup]

end SectionConjecture.Standard.GeometricTower
