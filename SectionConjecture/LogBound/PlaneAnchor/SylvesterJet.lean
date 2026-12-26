import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Kernel and first variation of a Sylvester matrix

Let `D`, `H`, `J` be nonzero polynomials over a field, with `H` and `J` coprime. The Sylvester
matrix of `D * H` and `D * J` has corank `deg D`: in terms of the map `(p, q) ↦ f * q + g * p`
its kernel consists of the pairs `(H * u, -J * u)` with `deg u < deg D`. If moreover `D` is coprime
to `H * g₁ - J * f₁`, then the Sylvester matrix of the first variation `(f₁, g₁)` sends no nonzero
kernel vector into the image of the original matrix.

The main result is `sylvester_jet`. It is step C2.1/5 of the plan on issue #2721 (issue #3027):
it supplies the two hypotheses for the leading determinant calculation in the two-discriminant
argument.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor
open Matrix Polynomial

variable {K : Type} [Field K]

namespace SylvesterJet

/-- For nonzero `D` and `H`, the product `H * u` has degree less than `deg (D * H)` if and only if
`u` has degree less than `deg D`. -/
theorem mul_mem_degreeLT_iff {D : K[X]} (hD : D ≠ 0) (H u : K[X]) (hH : H ≠ 0) :
    H * u ∈ degreeLT K (D * H).natDegree ↔ u ∈ degreeLT K D.natDegree := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [mem_degreeLT, mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hH hu),
      ← natDegree_lt_iff_degree_lt hu, natDegree_mul hD hH, natDegree_mul hH hu]
    omega

/-- The parametrization `u ↦ (H * u, -J * u)` of the kernel of the Sylvester map of `D * H` and
`D * J` by the polynomials `u` of degree less than `deg D`. -/
def kernelMap (D H J : K[X]) (hD : D ≠ 0) (hH : H ≠ 0) (hJ : J ≠ 0) :
    degreeLT K D.natDegree →ₗ[K]
      degreeLT K (D * H).natDegree × degreeLT K (D * J).natDegree where
  toFun u := (⟨H * u, (mul_mem_degreeLT_iff hD H u hH).2 u.2⟩,
    ⟨-(J * u), neg_mem ((mul_mem_degreeLT_iff hD J u hJ).2 u.2)⟩)
  map_add' u v := by ext1 <;> ext1 <;> simp <;> ring
  map_smul' c u := by ext1 <;> ext1 <;> simp

/-- The parametrization of the kernel is injective. -/
theorem kernelMap_injective (D H J : K[X]) (hD : D ≠ 0) (hH : H ≠ 0) (hJ : J ≠ 0) :
    Function.Injective (kernelMap D H J hD hH hJ) := fun _ _ h ↦
  Subtype.ext (mul_left_cancel₀ hH (congrArg (fun z ↦ (z.1 : K[X])) h))

/-- If `H` and `J` are coprime, then `kernelMap` parametrizes the whole kernel of the Sylvester
map of `D * H` and `D * J`. -/
theorem sylvesterMap_eq_zero_iff (D H J : K[X]) (hD : D ≠ 0) (hH : H ≠ 0) (hJ : J ≠ 0)
    (hc : IsCoprime H J)
    (z : degreeLT K (D * H).natDegree × degreeLT K (D * J).natDegree) :
    sylvesterMap (D * H) (D * J) le_rfl le_rfl z = 0 ↔
      ∃ u, kernelMap D H J hD hH hJ u = z := by
  constructor
  · intro h
    have h₀ : D * H * (z.2 : K[X]) + D * J * z.1 = 0 := congrArg Subtype.val h
    have h₁ : H * (z.2 : K[X]) + J * z.1 = 0 :=
      mul_left_cancel₀ hD (by linear_combination h₀)
    obtain ⟨u, hu⟩ : H ∣ (z.1 : K[X]) :=
      hc.dvd_of_dvd_mul_left ⟨-z.2, by linear_combination h₁⟩
    have hv : (z.2 : K[X]) = -(J * u) :=
      mul_left_cancel₀ hH (by rw [hu] at h₁; linear_combination h₁)
    refine ⟨⟨u, (mul_mem_degreeLT_iff hD H u hH).1 (hu ▸ z.1.2)⟩, ?_⟩
    exact Prod.ext (Subtype.ext hu.symm) (Subtype.ext hv.symm)
  · rintro ⟨u, rfl⟩
    refine Subtype.ext ?_
    change D * H * -(J * (u : K[X])) + D * J * (H * u) = 0
    ring

/-- The Sylvester matrix acts on coordinate vectors, in the monomial bases, as the Sylvester
map. -/
theorem sylvester_mulVec {m n : ℕ} (f g : K[X]) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (z : degreeLT K m × degreeLT K n) :
    sylvester f g m n *ᵥ (degreeLT.basisProd K m n).equivFun z =
      (degreeLT.basis K (m + n)).equivFun (sylvesterMap f g hf hg z) := by
  rw [← toMatrix_sylvesterMap' f g hf hg]
  exact LinearMap.toMatrix_mulVec_repr (degreeLT.basisProd K m n) (degreeLT.basis K (m + n)) _ z

/-- If `D` is coprime to `H * g₁ - J * f₁`, then the first variation sends no nonzero kernel
element of the Sylvester map of `D * H` and `D * J` into the image of that map. -/
theorem kernelMap_eq_zero (D H J f₁ g₁ : K[X]) (hD : D ≠ 0) (hH : H ≠ 0) (hJ : J ≠ 0)
    (ht : IsCoprime D (H * g₁ - J * f₁))
    (hf : f₁.natDegree ≤ (D * H).natDegree) (hg : g₁.natDegree ≤ (D * J).natDegree)
    (u : degreeLT K D.natDegree)
    (w : degreeLT K (D * H).natDegree × degreeLT K (D * J).natDegree)
    (h : sylvesterMap f₁ g₁ hf hg (kernelMap D H J hD hH hJ u) =
      sylvesterMap (D * H) (D * J) le_rfl le_rfl w) : u = 0 := by
  have h₀ : f₁ * -(J * (u : K[X])) + g₁ * (H * u) = D * H * w.2 + D * J * w.1 :=
    congrArg Subtype.val h
  have hdvd : D ∣ (u : K[X]) :=
    ht.dvd_of_dvd_mul_left ⟨H * w.2 + J * w.1, by linear_combination h₀⟩
  refine Subtype.ext (eq_zero_of_dvd_of_degree_lt hdvd ?_)
  rw [degree_eq_natDegree hD]
  exact mem_degreeLT.1 u.2

end SylvesterJet

open SylvesterJet

/-- The common divisor contributes its degree to the corank. Coprimality of
the first variation on that divisor gives a transverse first jet.

The kernel is parametrized by the polynomials `u` of degree less than `D.natDegree`, through
`u ↦ (H * u, -J * u)`; the first variation takes this pair to `(H * g₁ - J * f₁) * u`, and the
image of the original map consists of multiples of `D`. -/
theorem sylvester_jet (D H J f₁ g₁ : Polynomial K)
    (hD : D ≠ 0) (hH : H ≠ 0) (hJ : J ≠ 0)
    (hc : IsCoprime H J) (ht : IsCoprime D (H * g₁ - J * f₁))
    (hf : f₁.natDegree ≤ (D * H).natDegree)
    (hg : g₁.natDegree ≤ (D * J).natDegree) :
    let m := (D * H).natDegree
    let n := (D * J).natDegree
    let A := sylvester (D * H) (D * J) m n
    let B := sylvester f₁ g₁ m n
    Module.finrank K (LinearMap.ker A.mulVecLin) = D.natDegree ∧
      ∀ x y : Fin (m + n) → K, A *ᵥ x = 0 → B *ᵥ x = A *ᵥ y → x = 0 := by
  intro m n A B
  let e := (degreeLT.basisProd K m n).equivFun
  let φ := kernelMap D H J hD hH hJ
  have hA (z) : A *ᵥ e z = 0 ↔ ∃ u, φ u = z := by
    rw [← sylvesterMap_eq_zero_iff D H J hD hH hJ hc z,
      sylvester_mulVec (D * H) (D * J) le_rfl le_rfl z, LinearEquiv.map_eq_zero_iff]
  constructor
  · have hker : LinearMap.ker A.mulVecLin = LinearMap.range (e.toLinearMap ∘ₗ φ) := by
      ext x
      obtain ⟨z, rfl⟩ := e.surjective x
      rw [LinearMap.mem_ker, mulVecLin_apply, hA]
      simp [LinearMap.mem_range]
    have hinj : Function.Injective (e.toLinearMap ∘ₗ φ) :=
      e.injective.comp (kernelMap_injective D H J hD hH hJ)
    rw [hker, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_eq_card_basis (degreeLT.basis K D.natDegree), Fintype.card_fin]
  · intro x y hx hxy
    obtain ⟨z, rfl⟩ := e.surjective x
    obtain ⟨w, rfl⟩ := e.surjective y
    obtain ⟨u, rfl⟩ := (hA z).1 hx
    rw [sylvester_mulVec f₁ g₁ hf hg, sylvester_mulVec (D * H) (D * J) le_rfl le_rfl] at hxy
    rw [kernelMap_eq_zero D H J f₁ g₁ hD hH hJ ht hf hg u w (LinearEquiv.injective _ hxy),
      map_zero, map_zero]

end SectionConjecture.LogBound.PlaneAnchor
