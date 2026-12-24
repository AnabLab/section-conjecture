import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Linear algebra for the regular pairing (P4)

Generic statements used in step P4 (#1103), draft §5, splitglobal.tex l.378–410:

* `exists_linearMap_ne_zero_of_semilinear`: a `ℤ_p`-linear trace detecting a non-torsion element
  (l.334, "The trace exists also over `ℤ_p`");
* the dimension counts of the counting argument for `eq:pair`.
-/

namespace SectionConjecture

/-- **A trace detecting a non-torsion element**: if a semilinear map `M → V` from a finitely
generated `ℤ_p`-module to a `ℚ_p`-vector space does not vanish at `x`, then some `ℤ_p`-linear
functional on `M` does not vanish at `x`. -/
theorem exists_linearMap_ne_zero_of_semilinear (p : ℕ) [Fact p.Prime] {M V : Type}
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M] [AddCommGroup V] [Module ℚ_[p] V]
    (Φ : M →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] V) (x : M) (hx : Φ x ≠ 0) :
    ∃ tr : M →ₗ[ℤ_[p]] ℤ_[p], tr x ≠ 0 := by
  have hxT : (Submodule.torsion ℤ_[p] M).mkQ x ≠ 0 := by
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff]
    rintro ⟨a, ha⟩
    apply hx
    have h := congrArg Φ ha
    rw [Submonoid.smul_def, LinearMap.map_smulₛₗ, map_zero] at h
    exact (smul_eq_zero.mp h).resolve_left
      ((map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr
        (nonZeroDivisors.coe_ne_zero a))
  obtain ⟨φ, hφ⟩ := not_forall.mp ((Module.forall_dual_apply_eq_zero_iff ℤ_[p] _).not.mpr hxT)
  exact ⟨φ ∘ₗ (Submodule.torsion ℤ_[p] M).mkQ, hφ⟩


section LinearAlgebra

variable {k V W L M : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup L] [Module k L] [AddCommGroup M] [Module k M]

/-- For a pairing `B : V × W → L` into a line with zero right kernel, a subspace `C ≤ W`
orthogonal to a subspace `A ≤ V` has dimension at most the codimension of `A`. -/
theorem finrank_le_finrank_quotient_of_pairing_eq_zero [FiniteDimensional k V]
    (hL : Module.finrank k L = 1) (B : V →ₗ[k] W →ₗ[k] L) (hB : Function.Injective B.flip)
    (A : Submodule k V) (C : Submodule k W) (h : ∀ a ∈ A, ∀ c ∈ C, B a c = 0) :
    Module.finrank k C ≤ Module.finrank k (V ⧸ A) := by
  have : Module.Finite k L := Module.finite_of_finrank_eq_succ hL
  let φ : C →ₗ[k] (V ⧸ A) →ₗ[k] L :=
    { toFun := fun c ↦ A.liftQ (B.flip c) fun a ha ↦ by
        rw [LinearMap.mem_ker, LinearMap.flip_apply]
        exact h a ha c c.2
      map_add' := fun c c' ↦ by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ ?_)
        simp
      map_smul' := fun r c ↦ by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ ?_)
        simp }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h0 : B.flip c = 0 := LinearMap.ext fun v ↦ by
      have := LinearMap.congr_fun hc (A.mkQ v)
      simpa [φ] using this
    exact Subtype.ext (hB (h0.trans (map_zero B.flip).symm))
  calc Module.finrank k C ≤ Module.finrank k ((V ⧸ A) →ₗ[k] L) :=
        LinearMap.finrank_le_finrank_of_injective hφ
    _ = Module.finrank k (V ⧸ A) := by rw [Module.finrank_linearMap, hL, mul_one]

/-- The image of a subspace of finite codimension has codimension at most that in the image:
`dim f(M) ≤ dim f(A) + dim M/A`. -/
theorem finrank_range_le_finrank_map_add [FiniteDimensional k V] (f : M →ₗ[k] V)
    (A : Submodule k M) [FiniteDimensional k (M ⧸ A)] :
    Module.finrank k (LinearMap.range f) ≤
      Module.finrank k (A.map f) + Module.finrank k (M ⧸ A) := by
  let P := A.map f
  let ψ : LinearMap.range f →ₗ[k] V ⧸ P := P.mkQ.comp (LinearMap.range f).subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  have h2 : Module.finrank k (LinearMap.ker ψ) ≤ Module.finrank k (A.map f) := by
    rw [← Submodule.finrank_map_subtype_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [ψ, P] using hx
  have hg : A ≤ LinearMap.ker (P.mkQ.comp f) := fun a ha ↦ by
    simpa using Submodule.mem_map_of_mem ha
  have h3 : LinearMap.range ψ ≤ LinearMap.range (A.liftQ (P.mkQ.comp f) hg) := by
    rintro _ ⟨⟨_, m, rfl⟩, rfl⟩
    exact ⟨A.mkQ m, rfl⟩
  have h4 := Submodule.finrank_mono h3
  have h5 := LinearMap.finrank_range_le (A.liftQ (P.mkQ.comp f) hg)
  omega

end LinearAlgebra

end SectionConjecture
