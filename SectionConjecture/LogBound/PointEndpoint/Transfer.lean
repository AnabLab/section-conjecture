import SectionConjecture.LogBound.PointEndpoint.Prices

/-!
# Specialization of the two endpoint samples

Trperiod 981–1013. The comparison on the marked chart is an identity
of series in every common variable. Evaluate it wherever the two
input tuples satisfy the strict slot bounds.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointEndpoint

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Real
open PointRoots MovingGates LocalSplitting
open scoped Classical

namespace Chart

variable {I J K T : Type} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {φ : K →+* qbar} {N : ℕ}
    {s : Subst I J qbar} (D : Chart T φ s N) {v : Emb qbar}
    {e : J → ℕ+} {g : J → ℝ} {z : J → completedAt v.base}

open ArcGates Specialize

theorem absolute {D : Chart T φ s N} (h : D.Prices v e g)
    (hz : ∀ i, ‖z i‖ < rad e g i) (t : T) :
    Absolute v.cHom z (D.read t) := by
  rw [← D.unfold_motion t, absolute_up]
  have hf : Absolute (v.cHom.comp φ) z (D.motion t) :=
    absoluteM_of_lt (h.bill t) hz () ()
  exact (absolute_C _).mul (absolute_one.add hf)

variable {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y]
    [DecidableEq A] [DecidableEq B] [DecidableEq Y]
    {u : Subst I (A ⊕ B) qbar} {w : Subst Y B qbar}
    {X : Chart T φ u N} {R : Chart T φ w N}
    {d : B → ℕ+} {p : B → ℝ} {d' : A ⊕ B → ℕ+} {p' : A ⊕ B → ℝ}
    {a : A → completedAt v.base} {b : B → completedAt v.base}

/-- Only the full chart comparison is required. The constants and
the chosen roots in the two systems may differ. -/
theorem match_spec (hc : R.Prices v d p) (ha : X.Prices v d' p')
    (hb : ∀ i, ‖b i‖ < rad d p i)
    (hz : ∀ i, ‖Sum.elim a b i‖ < rad d' p' i)
    (he : ∀ t, spec v.cHom a (X.read t) = up v.cHom (R.read t)) :
    (sample hc hb).value = (sample ha hz).value := by
  funext t
  rw [value, value]
  exact (eval_eq_of_spec _ _ (he t) (absolute ha hz t)).symm

end Chart

end
end SectionConjecture.LogBound.PointEndpoint
