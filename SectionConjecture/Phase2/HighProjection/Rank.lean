import OAI.NumberTheory.Transcendence.Shared.Rank
import SectionConjecture.Phase2.HighProjection.EndRing

/-!
# Ranks in one quotient step

§3 of *The Abelian Zilber–Pink Conjecture* (24 September 2026), proof of `lemma:projection`:
the loss of rank of the projector and of the distinguished subgroups under a quotient
(`eq:projection-codimension`), computed on the complex Lie algebra.
-/

open SAV CategoryTheory AlgebraicGeometry

namespace SectionConjecture.Phase2.HighProjection

open AV

noncomputable section

variable {k : Type} [Field k] {G : AbVar k}

/-- Poincaré reducibility in the endomorphism ring. -/
theorem RegularEnd.exists_inverse (h : RegularEnd G) (x : endRing G) :
    ∃ (y : endRing G) (N : ℕ), 0 < N ∧ x * y * x = N • 1 * x := by
  obtain ⟨g, hg, N, hN, hx⟩ := h x.1 x.2
  refine ⟨⟨g, hg⟩, N, hN, ?_⟩
  rw [smul_mul_assoc, one_mul]
  exact Subtype.ext (AddMonoidHom.ext hx)

/-- A quotient by the image of `b` up to isogeny, as an endomorphism. -/
theorem RegularEnd.exists_quotient (h : RegularEnd G) (b : endRing G) :
    ∃ (ψ x : endRing G) (N : ℕ), 0 < N ∧ ψ * b = 0 ∧ ψ + b * x = N • 1 := by
  obtain ⟨x, N, hN, hx⟩ := h.exists_inverse b
  exact ⟨N • 1 - b * x, x, N, hN, by rw [sub_mul, hx, sub_self], sub_add_cancel _ _⟩

/-- A natural multiple of the unit endomorphism acts by that multiple on rational points. -/
theorem hom_nsmul_one (N : ℕ) (p : G.Point k) : hom (N • (1 : endRing G)) p = N • p := rfl

/-- A product of endomorphisms acts by composition on rational points. -/
theorem hom_mul_apply (x y : endRing G) (p : G.Point k) : hom (x * y) p = hom x (hom y p) := rfl

/-- A point killed by the quotient lies in the image up to torsion. -/
theorem nsmul_eq_of_quotient {ψ b x : endRing G} {N : ℕ} (h : ψ + b * x = N • 1)
    {p : G.Point k} (hp : hom ψ p = 0) : N • p = hom b (hom x p) := by
  rw [← hom_nsmul_one, ← h, hom_add, AddMonoidHom.add_apply, hp, zero_add, hom_mul_apply]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The kernel of the quotient action is the image of the endomorphism being quotiented out. -/
theorem ker_quotient (D : endRing G →+* Module.End ℂ V) {ψ b x : endRing G} {N : ℕ}
    (hN : 0 < N) (h0 : ψ * b = 0) (h : ψ + b * x = N • 1) :
    LinearMap.ker (D ψ) = LinearMap.range (D b) := by
  apply le_antisymm
  · intro v hv
    have h1 := LinearMap.congr_fun (congrArg D h) v
    rw [map_add, map_mul, map_nsmul, map_one, LinearMap.add_apply, LinearMap.mem_ker.mp hv,
      zero_add, LinearMap.smul_apply, Module.End.one_apply, Module.End.mul_apply,
      ← Nat.cast_smul_eq_nsmul ℂ] at h1
    refine ⟨(N : ℂ)⁻¹ • D x v, ?_⟩
    rw [map_smul, h1, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hN.ne')]
  · rintro _ ⟨v, rfl⟩
    have h1 := LinearMap.congr_fun (congrArg D h0) v
    rwa [map_mul, map_zero] at h1

variable [FiniteDimensional ℂ V]

namespace LieRep

variable (R : LieRep G V)

/-- The rank of an endomorphism on the Lie algebra. -/
def rk (x : endRing G) : ℕ := Module.finrank ℂ (LinearMap.range (R.D x))

omit [FiniteDimensional ℂ V] in
/-- The dimension of the image of an endomorphism equals its rank in the Lie representation. -/
theorem dimN_act_eq (x : endRing G) :
    dimN (act (rep x) '' (Set.univ : Set G.sch.left)) = R.rk x :=
  R.dimN_act x

/-- An endomorphism of rank zero in a faithful Lie representation is zero. -/
theorem eq_zero_of_rk {x : endRing G} (hx : R.rk x = 0) : x = 0 :=
  R.eq_zero x (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hx))

/-- The rank of a composite plus the dimension lost in its kernel equals the initial rank. -/
theorem rk_mul_add (ψ g : endRing G) : R.rk (ψ * g) + Module.finrank ℂ
    (LinearMap.range (R.D g) ⊓ LinearMap.ker (R.D ψ) : Submodule ℂ V) = R.rk g := by
  have h := LinearMap.finrank_map_add_finrank_inf_ker (R.D ψ) (LinearMap.range (R.D g))
  rw [← LinearMap.range_comp] at h
  unfold rk
  rw [map_mul]
  exact h

/-- Left composition cannot increase the rank of an endomorphism in the Lie representation. -/
theorem rk_mul_le (ψ g : endRing G) : R.rk (ψ * g) ≤ R.rk g := by
  unfold rk
  rw [map_mul, show R.D ψ * R.D g = (R.D ψ).comp (R.D g) from rfl, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

/-- Passing to the quotient by the image of `b` loses as much rank on `g` as passing to the
quotient by the image of `g` loses on `b`. -/
theorem rk_quotient {ψ b g q : endRing G} (hψ : LinearMap.ker (R.D ψ) = LinearMap.range (R.D b))
    (hq : LinearMap.ker (R.D q) = LinearMap.range (R.D g)) :
    R.rk (ψ * g) + R.rk b = R.rk g + R.rk (q * b) := by
  have h1 := R.rk_mul_add ψ g
  have h2 := R.rk_mul_add q b
  rw [hψ] at h1
  rw [hq, inf_comm] at h2
  omega

omit [FiniteDimensional ℂ V] in
/-- If the quotient `ψ` loses no rank on `π`, then `π` factors through it up to isogeny. -/
theorem exists_left_inverse (h : RegularEnd G) {ψ π : endRing G}
    (hrk : LinearMap.range (R.D π) ⊓ LinearMap.ker (R.D ψ) = ⊥) :
    ∃ (y : endRing G) (N : ℕ), 0 < N ∧ π * y * (ψ * π) = N • 1 * π := by
  obtain ⟨y, N, hN, hy⟩ := h.exists_inverse (ψ * π)
  have hcomm : N • (1 : endRing G) * π = π * N • 1 := by
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have hcomm' : N • (1 : endRing G) * (ψ * π) = ψ * (π * N • 1) := by
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, mul_smul_comm]
  refine ⟨y, N, hN, sub_eq_zero.mp (R.eq_zero _ (LinearMap.ext fun v => ?_))⟩
  have h1 : ψ * (π * y * (ψ * π) - N • 1 * π) = 0 := by
    rw [mul_sub, hcomm, ← hcomm', ← hy, sub_eq_zero]
    simp only [mul_assoc]
  have h2 : π * y * (ψ * π) - N • 1 * π = π * (y * (ψ * π) - N • 1) := by
    rw [mul_sub, hcomm, mul_assoc]
  refine (Submodule.mem_bot ℂ).mp (hrk ▸ ⟨?_, ?_⟩)
  · rw [h2, map_mul]
    exact ⟨_, rfl⟩
  · have := LinearMap.congr_fun (congrArg R.D h1) v
    rwa [map_mul, map_zero] at this

end LieRep

variable {ι : Type*} [Fintype ι]

/-- A family of linear maps acting on a product. -/
def piEnd (f : ι → Module.End ℂ V) : (ι → V) →ₗ[ℂ] (ι → V) :=
  LinearMap.piMap f

omit [FiniteDimensional ℂ V] [Fintype ι] in
/-- The kernel of a coordinatewise linear action is the product of its coordinate kernels. -/
theorem ker_piEnd (f : ι → Module.End ℂ V) :
    LinearMap.ker (piEnd f) = Submodule.pi Set.univ fun l => LinearMap.ker (f l) := by
  ext v
  simp only [piEnd, LinearMap.mem_ker, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  exact funext_iff

/-- The rank of the quotient of a subspace of a product. -/
theorem finrank_map_piEnd (f g : ι → Module.End ℂ V)
    (h : ∀ l, LinearMap.ker (f l) = LinearMap.range (g l)) (U : Submodule ℂ (ι → V)) :
    Module.finrank ℂ (U.map (piEnd f)) + Module.finrank ℂ
      (U ⊓ Submodule.pi Set.univ fun l => LinearMap.range (g l) : Submodule ℂ (ι → V)) =
        Module.finrank ℂ U := by
  rw [← LinearMap.finrank_map_add_finrank_inf_ker (piEnd f) U, ker_piEnd,
    show (fun l => LinearMap.ker (f l)) = fun l => LinearMap.range (g l) from funext h]

end

end SectionConjecture.Phase2.HighProjection
