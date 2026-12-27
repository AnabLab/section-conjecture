import SectionConjecture.Standard.IdeleClassFormation.GaloisClosure
import SectionConjecture.Standard.SIdeles

/-!
# Fixed points across closures

An equivariant isomorphism with respect to conjugation identifies the
fixed points of the ramification kernels, equivariantly for the induced
map on quotients. We realize this map as an isomorphism of discrete modules
after restriction.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory PartI TauCeti

variable {K A B : Type} [Field K] [Field A] [Field B] [Algebra K A] [Algebra K B]
  (e : A ≃ₐ[K] B) (S : Set ℕ)
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  [DistribMulAction Gal(B/K) M] [DistribMulAction Gal(A/K) N]
  (f : M ≃+ N) (hf : ∀ (g : Gal(A/K)) (x : M), f (e.autCongr g • x) = g • f x)

local notation "X" => FixedPoints.addSubgroup (ramKernel K B S) M
local notation "Y" => FixedPoints.addSubgroup (ramKernel K A S) N

/-- Restrict an equivariant equivalence of coefficients to the fixed points. -/
def changeFixed : X ≃+ Y where
  toFun x := ⟨f x.val, fun g ↦ by
    have h : e.autCongr g.val ∈ ramKernel K B S := by
      rw [← map_ramKernel_autCongr e S]
      exact ⟨g.val, g.property, rfl⟩
    exact (hf g.val x.val).symm.trans (congrArg f (x.property ⟨_, h⟩))⟩
  invFun y := ⟨f.symm y.val, fun g ↦ by
    have h : g.val ∈ (ramKernel K A S).map e.autCongr.toMonoidHom := by
      rw [map_ramKernel_autCongr]
      exact g.property
    obtain ⟨τ, hτ, hg⟩ := h
    apply f.injective
    change f (g.val • f.symm y.val) = f (f.symm y.val)
    rw [← hg, show e.autCongr.toMonoidHom τ = e.autCongr τ from rfl, hf, f.apply_symm_apply]
    exact y.property ⟨τ, hτ⟩⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv y := Subtype.ext (f.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add f x.val y.val)

/-- The change of fixed points is equivariant along the quotient isomorphism. -/
theorem changeFixed_smul (g : GalS K A S) (x : X) :
    changeFixed e S f hf (galSEquiv e S g • x) = g • changeFixed e S f hf x := by
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
  exact Subtype.ext (hf σ x.val)

namespace DiscreteMod

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- A coefficient equivalence along a homomorphism as an isomorphism after restriction. -/
def resOfEquiv (φ : H →ₜ* G) {P Q : Type} [AddCommGroup P] [TopologicalSpace P]
    [DiscreteTopology P] [DistribMulAction G P] [ContinuousSMul G P] [AddCommGroup Q]
    [TopologicalSpace Q] [DiscreteTopology Q] [DistribMulAction H Q] [ContinuousSMul H Q]
    (a : P ≃+ Q) (ha : ∀ (h : H) (m : P), a (φ h • m) = h • a m) :
    (res φ).obj (of G P) ≅ of H Q where
  hom := resOfHom φ a.toAddMonoidHom ha
  inv := ObjectProperty.homMk (Rep.ofHom ⟨a.symm.toAddMonoidHom.toIntLinearMap, fun h ↦ by
    ext y
    apply a.injective
    change a (a.symm (h • y)) = a (φ h • a.symm y)
    rw [ha, a.apply_symm_apply, a.apply_symm_apply]⟩)
  hom_inv_id := by
    apply (smooth H).ι.map_injective
    ext x
    exact a.symm_apply_apply x
  inv_hom_id := by
    apply (smooth H).ι.map_injective
    ext y
    exact a.apply_symm_apply y

end DiscreteMod

end SectionConjecture.Standard
