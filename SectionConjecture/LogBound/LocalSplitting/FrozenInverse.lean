import SectionConjecture.LogBound.LocalSplitting.ReceiverPrice
import SectionConjecture.LogBound.LocalSplitting.ReceiverArguments

/-!
# Restrict a full inverse price to the common lift

Trchoice 34–60. The menu reserves the inverse with every variable
active. The common receiver keeps just the variables on the right.
Restriction retains their Taylor coefficients and their total degrees.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Lift

open OAI.NumberTheory.Transcendence Arith PeriodBounds VolumeComparison Puiseux
open MarkedCharts MovingGates MvPowerSeries
open scoped Classical

variable {k R X I : Type} [Field k] [CommRing R] [Fintype X] [Fintype I]
  [Algebra (MvPolynomial (X ⊕ I) k) R] [Algebra.Etale (MvPolynomial (X ⊕ I) k) R]
  {q : R →+* qbar}
  (a : Lift k q (some : X ⊕ I → Option (X ⊕ I)))
  (b : Lift k q (freeze : X ⊕ I → Option I))

local notation "ι" => (Function.Embedding.inr : I ↪ X ⊕ I)

omit [Fintype X] in
/-- The common receiver is obtained from the full Taylor expansion at
the same point by putting the first group of variables equal to zero. -/
theorem map_freeze (x : R) : b.map x = killCompl ι (a.map x) := by
  let _ : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let t := (killCompl (R := qbar) ι).toRingHom
  suffices b.map = t.comp a.map from RingHom.congr_fun this x
  refine (TorusCharts.Expansion.existsUnique _ _
    (base_residue (k := k) q (freeze : X ⊕ I → Option I))).unique b.through ⟨?_, ?_⟩
  · rw [RingHom.comp_assoc, a.through.1]
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
    · simp [t, base]
    · cases j with
      | inl j =>
        have h : Sum.inl j ∉ Set.range ι := by simp
        simp [t, base, freeze, killCompl_X_eq_zero (R := qbar) h]
      | inr j =>
        have h : killCompl (R := qbar) ι (MvPowerSeries.X (Sum.inr j)) =
            MvPowerSeries.X j := killCompl_X (e := ι) j
        simp [t, base, freeze, h]
  · refine RingHom.ext fun y => ?_
    change constantCoeff (killCompl ι (a.map y)) = q y
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply]
    exact RingHom.congr_fun a.through.2 y

private theorem total {T : Type} [Fintype T] (m : T →₀ ℕ) :
    (m.degree : ℝ) = ∑ i, (Sew.extend T m i : ℝ) := by
  rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => (Int.cast_natCast _).symm)

variable {S : Bottom} (W : Coords S) (π : S.A →+* R)

/-- The common ticket costs at most the full inverse at each embedding. -/
theorem lowest_freeze_le (v : Emb qbar) :
    (b.feasible W π).lowest v ≤ (a.feasible W π).lowest v := by
  refine (b.feasible W π).lowest_le ⟨(a.feasible W π).lowest.nonneg v, ?_⟩
  rintro (_ | j) hj d hd
  · exact absurd rfl ((Axes.mem_moved W _).mp hj).1
  obtain ⟨m, rfl⟩ := (Sew.mem_range_extend d).mpr ((b.increments W π).nonneg _ hj d hd)
  let e := Finsupp.embDomain ι m
  have hn : Sew.extend I m ≠ 0 := by
    intro h
    rw [h] at hd
    exact (HahnSeries.mem_support _ _ |>.mp hd) ((b.increments W π).zero _ hj)
  have he : Sew.extend (X ⊕ I) e ≠ 0 := by
    intro h
    have he : e = 0 := Sew.extend_injective (h.trans (map_zero _).symm)
    have hm : m = 0 := Finsupp.embDomain_injective ι (he.trans (Finsupp.embDomain_zero ι).symm)
    exact hn (by rw [hm, map_zero])
  have eq : ((b.increments W π).val (some j)).coeff (Sew.extend I m) =
      ((a.increments W π).val (some j)).coeff (Sew.extend (X ⊕ I) e) := by
    rw [increments_apply, increments_apply, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
      series, series, RingHom.comp_apply, RingHom.comp_apply, coeff_sew, coeff_sew,
      map_freeze a b, coeff_killCompl]
    simp [hn, he, -Finsupp.embDomain_inr]
    rfl
  have hs : Sew.extend (X ⊕ I) e ∈ ((a.increments W π).val (some j)).support :=
    (HahnSeries.mem_support _ _).mpr (eq ▸ (HahnSeries.mem_support _ _).mp hd)
  have hdeg : e.degree = m.degree := by
    rw [show e = _ from Finsupp.embDomain_eq_mapDomain ι m, Finsupp.degree_mapDomain]
  rw [eq, ← total, ← hdeg, total]
  exact (a.feasible W π).bound v _ hj _ hs

end SectionConjecture.LogBound.LocalSplitting.Receiver.Lift
end
