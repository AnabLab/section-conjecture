import SectionConjecture.AbelianVarieties.Subvariety.Image
import SectionConjecture.LogBound.Projection.Scaled

/-!
# Recovering a multiple of a point from a smaller quotient

For the finite projection list in Proposition 11.1 (`prop:kummer2`),
one may eliminate one simple factor at a time. A fixed multiple f
of a nonzero idempotent satisfies f² = Nf. We use the image of N − f,
a proper abelian subvariety, as the new quotient.
-/

open SAV

namespace SectionConjecture.LogBound.Projection

open AV Kummer

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] {G A : AbVar k}

def ring (G : AbVar k) (K : Type) [Field K] [Algebra k K] :
    Subring (AddMonoid.End (G.Point K)) where
  toAddSubgroup := endos G K
  one_mem' := Represented.id
  mul_mem' := fun ha hb => Represented.comp ha hb

/-- A quotient over the geometric base. -/
structure Map (G A : AbVar k) (K : Type) [Field K] [Algebra k K] where
  point : G.Point K →+ A.Point K
  algebraic : Represented point
  onto : Function.Surjective point

/-- Injectivity of integral endomorphism evaluation modulo torsion. -/
def Generates (x : G.Point K) : Prop :=
  ∀ φ : ring G K, ∀ m : ℕ, 0 < m → m • φ.val x = 0 → φ = 0

/-- Recover a positive multiple, with no bound on that multiple. -/
def Map.Recovers (π : Map G A K) (x : G.Point K) : Prop :=
  ∃ (g : A.Point K →+ G.Point K) (n : ℕ), Represented g ∧ 0 < n ∧ g (π.point x) = n • x

theorem cut_not_surjective {f : ring G K} {N : ℕ} (hne : f ≠ 0) (he : f * f = N • f) :
    ¬Function.Surjective (fun y => N • y - f.val y) := by
  intro ho
  apply hne
  apply Subtype.ext
  ext x
  obtain ⟨y, rfl⟩ := ho x
  change f.val (N • y - f.val y) = 0
  have hh : f.val (f.val y) = N • f.val y :=
    congrArg (fun u : ring G K => u.val y) he
  rw [map_sub, map_nsmul, hh, sub_self]

/-- The projection in §11, for a fixed integral multiple of an
idempotent. The target has strictly smaller dimension. -/
theorem cut_image [IsAlgClosed k] [IsAlgClosed K] {f : ring G K} {N : ℕ}
    (hne : f ≠ 0) (he : f * f = N • f) :
    ∃ (B : AbVar k) (π : Map G B K) (j : B.Point K →+ G.Point K),
      B.dim < G.dim ∧ Represented j ∧ ∀ y, j (π.point y) = N • y - f.val y := by
  have hf : Represented f.val := f.property
  obtain ⟨H, hh, q, hq, ho, hs⟩ :=
    image_factor ((Represented.id.nsmul N).sub hf) (cut_not_surjective hne he)
  refine ⟨H.variety, ⟨q, hq, ho⟩, H.embed, ?_, ⟨H.varietyInclusion, fun _ => rfl⟩, hs⟩
  change topologicalKrullDim H.model.left < G.dim
  rwa [H.model_dim]

/-- Proposition 11.1 (`prop:kummer2`), clearing a dependence in a
simple factor. If uφf = mf and tφ(x) = 0 then
t(m − uφ) applied to jπ(x) recovers tmN times x. Write this as
a represented map with `AV.Represented.comp`, `sub` and `nsmul`. -/
theorem recover_cut {π : Map G A K} {j : A.Point K →+ G.Point K} (hj : Represented j)
    {f u φ : ring G K} {N m t : ℕ} (hN : 0 < N) (hm : 0 < m) (ht : 0 < t)
    (hp : ∀ y, j (π.point y) = N • y - f.val y)
    (hu : u * φ * f = m • f) {x : G.Point K} (hx : t • φ.val x = 0) : π.Recovers x := by
  have hv : Represented (u * φ).val := (u * φ).property
  have hr := (((Represented.id.nsmul m).sub hv).comp hj).nsmul t
  refine ⟨_, t * (m * N), hr, Nat.mul_pos ht (Nat.mul_pos hm hN), ?_⟩
  have h₁ : u.val (φ.val (f.val x)) = m • f.val x := congrArg (fun a : ring G K => a.val x) hu
  have h₂ : t • u.val (φ.val x) = 0 := by rw [← map_nsmul, hx, map_zero]
  change t • (m • j (π.point x) - u.val (φ.val (j (π.point x)))) = _
  rw [hp, map_sub, map_sub, map_nsmul, map_nsmul, h₁, smul_sub m, sub_sub_sub_cancel_right,
    smul_sub, smul_comm t N, h₂, smul_zero, sub_zero, smul_smul, smul_smul,
    mul_assoc]

end
end SectionConjecture.LogBound.Projection
