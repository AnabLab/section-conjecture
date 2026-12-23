import SectionConjecture.LogBound.Complexity.Field
import SectionConjecture.LogBound.Division.Common

/-!
# Integral equations on the approximation graphs of §11

For the lists of Lemma 12.2 (`lem:equations`), the duplication rate
and a single number field are fixed before the multiple in (12.1).
For any such multiple we obtain integral rows in this field. The
same rows apply to the local point and to all sufficiently late
approximations satisfying the common open condition.
-/

open SAV Filter Topology

namespace SectionConjecture.LogBound.Counterexample

open AV Vertical Projection.Geometry Coordinates Equations Division Complexity

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {P : Projector G p} {l : o.Charts P}
  {σ ρ : Type}

namespace Original.Charts.Multiple

namespace Ring

attribute [local instance] completedAlgebra

/-- The degree exponent and coefficient field are independent of
the multiple. The row constants and equations may depend on it,
but precede the approximations, divisions and Taylor cutoffs. -/
theorem integral_lists [CharZero k] [Algebra.IsAlgebraic ℚ k] [Fintype σ] [Fintype ρ]
    {u : σ → l.T.R} (T : Tower l.sectionAtZero u) (z : ρ → l.T.R) :
    ∃ (a : Rate T.forms) (K : IntermediateField ℚ k), FiniteDimensional ℚ K ∧
      ∀ (c : x.Coordinates) (s : l.Multiple) (D : s.Ring c),
        ∃ (E : Relations.System k (Slots σ ρ P.a) (2 * P.a))
          (H : Clearing.Forms E.poly) (L : IntegralRows (E := E) a H),
          L.ground.field = K ∧ L.Valid (s.logTuple z) ∧
            ∀ (b : c.Prepared o.I.u) (W : Set (D.S → ℂ_[p])),
              W ∈ 𝓝 (completion k p ∘ D.S.val) →
              ∀ᶠ n in atTop, ∃ C : D.Centre b n,
                (b.model.graph n).val ∘ C.eval ∈ W ∧ L.Valid (D.evaluate C.eval z) := by
  obtain ⟨a⟩ := Rate.exists_for T.forms
  obtain ⟨K, hK, hk⟩ := fixed_field ρ a
  refine ⟨a, K, hK, ?_⟩
  intro c s D
  obtain ⟨E, he⟩ := rational (D.S.val ∘ D.tuple u z) (D.tuple_admissible u z) s.J.small
  obtain ⟨H, L, hL⟩ := hk E
  refine ⟨_, H, L, hL, L.valid (T.valid H ?_), ?_⟩
  · rwa [← D.actual z, D.entries]
  · intro b W hW
    filter_upwards [D.preserve (D.tuple u z) he b W hW] with n hn
    obtain ⟨C, hw, hc⟩ := hn
    refine ⟨C, hw, L.valid (T.valid H ?_)⟩
    rwa [D.entries]

end Ring
end Original.Charts.Multiple
end
end SectionConjecture.LogBound.Counterexample
