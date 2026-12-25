import SectionConjecture.LogBound.ScalarGates.PureVar

/-!
# Converging roots for pure steps

With no marked monomials (`[IsEmpty A]`) the arc gates of `ArcGates` have no sheets, and the
convergence of their roots at a tuple `z` is the absolute convergence of the centre and of its
inverse:

* `yRoot_mem_yAbsRing_pure`, `yRoot_inv_mem_yAbsRing_pure`: the moving root `(1+y)^{1/N}`
  and its inverse lie in `yAbsRing σ z` at every `z`, with no radius condition. They are the
  roots of the frame at the constant centre `1` (`arcRootsConverge_constUnit`).
* `arcRootsConverge_iff_absolute`: for `[IsEmpty A]`,
  `ArcRootsConverge σ z N ζ γ mon deg ↔ Absolute σ z γ ∧ Absolute σ z γ⁻¹`, at every place and
  for every unit `γ`, Laurent ends included. Forward by `ArcRootsConverge.absolute_root` and
  `ArcRootsConverge.absolute_root_inv`; back by `zAt_val`, `zAt_inv_val` and the two roots
  above.
* `arcRootsConverge_rampRoot`: the ramp root `X_a^{k/e_a}` satisfies it wherever `z_a ≠ 0`,
  at every place (no tameness, wildness or radius condition).
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux ArcGates

variable {L : Type} [Fintype L] {N : ℕ} [NeZero N] {K : Type} [Field K] [CharZero K]
  {W : Type} [NormedField W] (σ : K →+* W) (z : L → W)

omit [Fintype L] [NeZero N] [CharZero K] in
theorem constUnit_one : constUnit L (1 : Kˣ) = 1 :=
  map_one _

omit [NeZero N] in
theorem zAt_one : zAt N (1 : (Puiseux L K)ˣ) = yRoot N := by
  rw [zAt, map_one, one_mul]

/-- The moving root `(1+y)^{1/N}` lies in `yAbsRing σ z` at every `z`: it is the root of the
frame at the constant centre `1`. -/
theorem yRoot_mem_yAbsRing_pure :
    ((yRoot N : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) ∈ yAbsRing σ z := by
  have h := (arcRootsConverge_constUnit (A := PEmpty) (N := N) σ z (1 : K) (1 : Kˣ)
    (fun b => b.elim) (fun b => b.elim)).root
  rwa [constUnit_one, zAt_one] at h

/-- The inverse `(1+y)^{-1/N}` of the moving root lies in `yAbsRing σ z` at every `z`. -/
theorem yRoot_inv_mem_yAbsRing_pure :
    (↑(yRoot (L := L) (K := K) N)⁻¹ : Puiseux (Option L) K) ∈ yAbsRing σ z := by
  have h := (arcRootsConverge_constUnit (A := PEmpty) (N := N) σ z (1 : K) (1 : Kˣ)
    (fun b => b.elim) (fun b => b.elim)).root_inv
  rwa [constUnit_one, zAt_one] at h

/-- **Converging roots of a pure step.** With no marked monomials, the roots of the arc frame
at a unit `γ` converge at `z` exactly when `γ` and `γ⁻¹` converge absolutely at `z`. -/
theorem arcRootsConverge_iff_absolute {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A]
    {ζ : K} {γ : (Puiseux L K)ˣ} {mon : A → Puiseux L K} {deg : A → ℕ} :
    ArcRootsConverge σ z N ζ γ mon deg ↔
      Absolute σ z (γ : Puiseux L K) ∧ Absolute σ z ((γ⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) := by
  refine ⟨fun h => ⟨h.absolute_root, h.absolute_root_inv⟩, fun ⟨h, h'⟩ => ?_⟩
  exact
    { root := by
        rw [zAt_val]
        exact Subring.mul_mem _ (lift_mem_yAbsRing σ z h) (yRoot_mem_yAbsRing_pure σ z)
      root_inv := by
        rw [zAt_inv_val]
        exact Subring.mul_mem _ (lift_mem_yAbsRing σ z h') (yRoot_inv_mem_yAbsRing_pure σ z)
      sheet := fun s => isEmptyElim s.1
      sheet_inv := fun s => isEmptyElim s.1
      marked := fun b => isEmptyElim b }

/-- **The ramp root converges wherever `z_a ≠ 0`**, at every place: `X_a^{±k/e_a}` are
monomials in `a` alone. -/
theorem arcRootsConverge_rampRoot [DecidableEq L] {A : Type} [Fintype A] [DecidableEq A]
    [IsEmpty A] {ζ : K} {mon : A → Puiseux L K} {deg : A → ℕ} {a : L} (k : ℤ)
    (hza : z a ≠ 0) :
    ArcRootsConverge σ z N ζ (rampRoot a k) mon deg := by
  refine (arcRootsConverge_iff_absolute σ z).2 ⟨?_, ?_⟩
  · refine absolute_single 1 fun j hj => ?_
    by_cases hja : j = a
    · exact absurd (hja ▸ hj) hza
    · simp [Pi.single_eq_of_ne hja]
  · rw [rampRoot, monomial_inv]
    refine absolute_single 1 fun j hj => ?_
    by_cases hja : j = a
    · exact absurd (hja ▸ hj) hza
    · simp [Pi.single_eq_of_ne hja]

end

end SectionConjecture.LogBound.ScalarGates
