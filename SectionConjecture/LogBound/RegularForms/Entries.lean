import SectionConjecture.LogBound.RegularForms.MatrixInverse
import SectionConjecture.LogBound.RegularForms.Translation

/-!
# The logarithmic entries of the chart

Trperiod 779–815. The base differential of a displayed function is
the linear combination of the selected differentials given by its
cotangent class. Retain all vertical primitives. Every derivative
of the resulting list comes from a regular function on the base.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RegularForms

noncomputable section

open SAV AV Vertical Vertical.Family FormalExtension InverseChart MvPowerSeries

variable {k σ ρ : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}
  {e : b.J ⊕ Fin n ≃ Fin r} {L : Type} [NormedField L] [Algebra k L]
  (A : Law s L) {f : O.R →ₐ[k] b.Series} (P : Primitive s e) (z : ρ → O.R)

/-- The horizontal and vertical entries before scaling the parameters. -/
def entries : ρ ⊕ Fin n → b.Series :=
  Sum.elim (fun l => ∑ j, b.slope (z l) j • P.series (e (.inl j)))
    (fun l => P.series (e (.inr l)))

theorem entries_zero (i : ρ ⊕ Fin n) : constantCoeff (entries P z i) = 0 := by
  cases i <;> simp [entries, P.origin, smul_eq_C_mul]

include A in
theorem primitive_mem (hf : b.IsInverse f) (i : Fin r) (j : b.J) :
    pderiv j (P.series i) ∈ germs O.origin f := by
  rw [P.derivative, base_restrict]
  exact inverse hf.origin (killCompl (base e)) P.law.group.isUnit_jacobian
    (jacobian A hf P.law) i (e (.inl j))

include A in
theorem entries_mem (hf : b.IsInverse f) (i : ρ ⊕ Fin n) (j : b.J) :
    pderiv j (entries P z i) ∈ germs O.origin f := by
  cases i with
  | inl l =>
    rw [entries, Sum.elim_inl, map_sum]
    refine Subalgebra.sum_mem _ fun t _ => ?_
    rw [Derivation.map_smul]
    exact (germs _ _).smul_mem (primitive_mem A P hf _ j) _
  | inr l => exact primitive_mem A P hf _ j

include A in
theorem regular_entries (hf : b.IsInverse f) :
    ∃ d : ((ρ ⊕ Fin n) × b.J) → Regular O.origin, ∀ i,
      f (d i).den * pderiv i.2 (entries P z i.1) = f (d i).num :=
  Classical.axiomOfChoice fun (i : (ρ ⊕ Fin n) × b.J) => by
    obtain ⟨r, hr⟩ := entries_mem A P z hf i.1 i.2
    exact ⟨r, hr⟩

end
end SectionConjecture.LogBound.RegularForms
