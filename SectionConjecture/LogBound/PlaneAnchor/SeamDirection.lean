import SectionConjecture.LogBound.PlaneAnchor.SeamWindows
import SectionConjecture.LogBound.PlaneAnchor.AffineCut

/-!
# The ambient inverse at a marked rim

Use the normalized first axis on the lower rim and the normalized second
axis on the upper rim. In each case the norm test ensures the chosen
coordinate is nonzero, so it can be paired with the plane equation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Filter Topology

variable {S G : Type}

/-- The ambient coordinate with the same branch convention as the cut labels. -/
def seamDirection (C : Chart S G) (u v : ℂ) (d : Bool)
    (t : (S × G × ℂ) × ℂ × ℂ) : ℂ :=
  bif d then (scaled u v (C.uv t)).2 else (scaled u v (C.uv t)).1

variable [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {C : Chart S G} {F : Pencil S G} {U : Set (S × G × ℂ)} {r : ℝ} {u v : ℂ}

omit [NormedSpace ℂ S] [NormedSpace ℂ G] in
/-- The selected coordinate agrees with the one read on the total curve. -/
theorem seamDirection_apply {X : Type} [TopologicalSpace X] {j : C(F.locus U, X)}
    (hj : Function.Injective j) (A : Chart S G) (u v : ℂ) (d : Bool) (z : F.locus U) :
    A.seamDirection u v d z.val =
      (bif d then (A.coordinates j u v (j z)).2 else (A.coordinates j u v (j z)).1) := by
  simp only [seamDirection, coordinates_apply hj]

/-- At a rim of the smaller cut, both the analytic coordinate and the
two inverse identities are available in the ambient plane. -/
theorem seam_direction
    (D : ∀ y ∈ U, ∀ x ∈ C.patch F y (r : ℂ) (r : ℂ),
      C.Directions F (y, x) ∧ C.swap.Directions F (y, x))
    (hu : u ≠ 0) (hv : v ≠ 0) {z : F.locus U}
    (hz : z ∈ C.strictLocus F U (r : ℂ) (r : ℂ))
    (d : Bool) (unit : ‖C.seamDirection u v d z.val‖ = 1) :
    let G₀ := C.seamDirection u v d
    let L := fun t => (G₀ t, F.equation t)
    AnalyticAt ℂ G₀ z.val ∧
      ∃ q : (S × G × ℂ) × ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ q (z.val.1, L z.val) ∧
        (∀ᶠ t in 𝓝 z.val, q (t.1, L t) = t.2) ∧
        ∀ᶠ w in 𝓝 (z.val.1, L z.val), L (w.1, q w) = w.2 := by
  obtain ⟨h₁, h₂⟩ := D z.val.1 z.property.1 z.val.2 hz.1
  have hn : C.seamDirection u v d z.val ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  cases d
  · change (C.uv z.val).1 / u ≠ 0 at hn
    exact h₁ (div_ne_zero_iff.mp hn).1 u hu
  · change (C.uv z.val).2 / v ≠ 0 at hn
    exact h₂ (div_ne_zero_iff.mp hn).1 v hv

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
