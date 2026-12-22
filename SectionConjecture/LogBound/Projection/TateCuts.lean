import SectionConjecture.LogBound.Projection.Endomorphisms
import SectionConjecture.LogBound.Projection.Scaled
import SectionConjecture.LogBound.Kummer.IntegralLift

/-!
# Choosing the integral projections from Faltings's two conclusions

The finite list used in §11 is extracted from the rational action
at the fixed field. There is no input asserting a uniform list or a
bound on the height of its projections.
-/

open Module

namespace SectionConjecture.LogBound.Kummer

noncomputable section

namespace Two

open OrderHull

variable {Γ M : Type} [Group Γ] [AddCommGroup M]
  (S : Subring (AddMonoid.End M)) {ρ : Γ →* AddMonoid.End M}

abbrev onV : S →+* Module.End ℚ_[2] (Rational (T M)) :=
  (extend (T M)).toRingHom.comp (act.comp S.subtype)

theorem commute_hull (hc : ∀ f ∈ S, ∀ g x, ρ g (f x) = f (ρ g x))
    (a : GaloisAlgebra (rep ρ)) (y : hull (onV S)) :
    (GaloisAlgebra (rep ρ)).val a * y.val = y.val * (GaloisAlgebra (rep ρ)).val a := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨y, hy⟩ := y
  change a * y = y * a
  change y ∈ (hull (onV S)).toSubmodule at hy
  rw [hull_span] at hy
  induction hy using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h h' => rw [mul_add, add_mul, h, h']
  | smul _ _ _ h => rw [mul_smul_comm, smul_mul_assoc, h]
  | mem _ h =>
    obtain ⟨f, rfl⟩ := h
    change a ∈ (GaloisAlgebra (rep ρ)).toSubmodule at ha
    rw [galoisAlgebra_span] at ha
    induction ha using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h h' => rw [mul_add, add_mul, h, h']
    | smul _ _ _ h => rw [mul_smul_comm, smul_mul_assoc, h]
    | mem _ h =>
      obtain ⟨_, ⟨_, g, rfl⟩, rfl⟩ := h
      have he : ρ g * f.val = f.val * ρ g := AddMonoidHom.ext (hc _ f.property g)
      change extend (T M) (act (ρ g)) * extend (T M) (act f.val) =
        extend (T M) (act f.val) * extend (T M) (act (ρ g))
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, he]

variable [Module.Free ℤ_[2] (T M)] [Module.Finite ℤ_[2] (T M)] [Module.Finite ℤ S]

theorem tateCuts (h : RationalControl (rep ρ) (imageOrder S.toAddSubgroup))
    (hc : ∀ f ∈ S, ∀ g x, ρ g (f x) = f (ρ g x))
    (hi : ∀ f ∈ S, act f = 0 → f = 0) : HasCuts S := by
  let A := GaloisAlgebra (rep ρ)
  let H := hull (onV S)
  have hA : IsSemisimpleRing A := semisimple_of_action A h.semisimple
  have hH : Module.Finite ℚ H := OrderHull.finite _
  have : IsArtinianRing H := IsArtinianRing.of_finite ℚ H
  have hsem : IsSemisimpleRing H := by
    refine Regular.semisimple_commutant A H.val.toRingHom Subtype.val_injective
      (commute_hull S hc) ?_
    intro X hx
    refine Submodule.span_mono ?_ (h.commutant X fun a ha =>
      hx ⟨extend (T M) a, Algebra.subset_adjoin ⟨a, ha, rfl⟩⟩)
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨⟨onV S ⟨f, hf⟩, Algebra.subset_adjoin ⟨⟨f, hf⟩, rfl⟩⟩, rfl⟩
  apply cuts_of_semisimple (onV S)
  refine (injective_iff_map_eq_zero _).mpr fun f he => Subtype.ext (hi _ f.property ?_)
  apply extend_injective (T M)
  rw [map_zero]
  exact he

end Two
end
end SectionConjecture.LogBound.Kummer
