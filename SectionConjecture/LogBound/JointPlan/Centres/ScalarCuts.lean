import Mathlib.RingTheory.Ideal.Quotient.Operations
import SectionConjecture.LogBound.JointPlan.Centres.SampledConversion

/-!
# Restricting the scalar jets to smaller orders

The maps on the displacement algebras commute with Taylor expansion
and the logarithmic changes of coordinates. They retain the entire
factorial multiplier, including its dependence on both variables.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Equations.Jet.Ambient

open MvPolynomial

variable {k σ : Type} [Field k] {m n : ℕ}

/-- Forget homogeneous degrees m through n − 1. -/
def cut (h : m ≤ n) : Space k σ n →ₐ[k] Space k σ m :=
  Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right h)

theorem cut_proj (h : m ≤ n) (p : MvPolynomial σ k) :
    cut h (proj k σ n p) = proj k σ m p := rfl

theorem cut_delta (h : m ≤ n) (j : σ) :
    cut h (delta k σ n j) = delta k σ m j := rfl

theorem cut_coord (h : m ≤ n) (c : σ → k) (j : σ) :
    cut h (coord n c j) = coord m c j := by
  rw [coord, map_add, cut_delta, AlgHom.commutes, coord]

/-- All polynomial inputs use the same centre at both orders. -/
theorem cut_taylor (h : m ≤ n) (c : σ → k) (p : MvPolynomial σ k) :
    cut h (taylor n c p) = taylor m c p := by
  simp only [taylor, comp_aeval_apply, cut_coord]

/-- An inclusion of coordinate lists commutes with the order projection. -/
theorem cut_reindex {ρ : Type} (h : m ≤ n) (ι : ρ → σ)
    (f : Space k ρ n →ₐ[k] Space k σ n) (g : Space k ρ m →ₐ[k] Space k σ m)
    (hf : ∀ l, f (delta k ρ n l) = delta k σ n (ι l))
    (hg : ∀ l, g (delta k ρ m l) = delta k σ m (ι l)) (x : Space k ρ n) :
    cut h (f x) = g (cut h x) := by
  have e : (cut h).comp f = g.comp (cut h) := by
    apply AlgHom.ext_of_adjoin_eq_top (generators k ρ n)
    rintro _ ⟨l, rfl⟩
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hf, cut_delta, cut_delta, hg]
  exact AlgHom.congr_fun e x

end SectionConjecture.LogBound.Equations.Jet.Ambient

namespace SectionConjecture.LogBound.Coding

open OAI.NumberTheory.Transcendence Groups
open Equations.Jet

variable {m n : ℕ}

/-- Restrict the full unit, keeping the exponent R fixed. -/
theorem JetUnit.cut_ramp {σ : Type} (h : m ≤ n) (R : ℕ) (z : σ → ℂ) {u j : σ}
    (hu : z u ≠ 0) (hj : z j ≠ 0) (a : ℂˣ) :
    Ambient.cut h (JetUnit.ramp n R z hu hj a).val = (JetUnit.ramp m R z hu hj a).val := by
  simp only [JetUnit.ramp_val, map_mul, map_pow, AlgHom.commutes, Ambient.cut_coord]

theorem OutputJets.Base.cut_unit {V : FI} {D J : ℕ} {z : OutputJets.output V → ℂ}
    (b : OutputJets.Base D J z) (h : m ≤ n) (R : ℕ) :
    Ambient.cut h (b.unit R n).val = (b.unit R m).val := by
  unfold OutputJets.Base.unit
  rw [JetUnit.cut_ramp]

end SectionConjecture.LogBound.Coding

namespace SectionConjecture.LogBound.JointPlan.Centres

open Equations.Jet MvPolynomial

variable {σ : Type} {m n : ℕ}

theorem FactorialColumns.cut_rampAt (h : m ≤ n) (y : σ → ℂˣ) (u j : σ) (R : ℕ) :
    Ambient.cut h (FactorialColumns.rampAt y u j R n).val =
      (FactorialColumns.rampAt y u j R m).val := by
  unfold FactorialColumns.rampAt
  rw [Coding.JetUnit.cut_ramp]

private theorem shorter_log {A : Type} [CommRing A] [Algebra ℂ A]
    (h : m ≤ n) {x : A} (hx : x ^ (m + 1) = 0) : jetLog n x = jetLog m x := by
  simp only [jetLog, Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) ?_).symm
  intro l _ hl
  have le : m + 1 ≤ l := not_lt.mp (mt Finset.mem_range.mpr hl)
  rw [pow_eq_zero_of_le le hx, mul_zero]

/-- The logarithmic series of higher degree has the same value after
projection, since every omitted power vanishes in the smaller algebra. -/
theorem cut_logChange (h : m ≤ n) (τ : ℂˣ) (z : σ → Option ℂˣ)
    (x : Ambient.Space ℂ σ (n + 1)) :
    Ambient.cut (Nat.succ_le_succ h) (logChange n τ z x) =
      logChange m τ z (Ambient.cut (Nat.succ_le_succ h) x) := by
  let f := Ambient.cut (k := ℂ) (σ := σ) (Nat.succ_le_succ h)
  have e : f.comp (logChange n τ z).toAlgHom = (logChange m τ z).toAlgHom.comp f := by
    apply AlgHom.ext_of_adjoin_eq_top (Ambient.generators ℂ σ (n + 1))
    rintro _ ⟨j, rfl⟩
    change f (logChange n τ z _) = logChange m τ z (f _)
    rw [logChange_delta, map_logShift]
    dsimp only [f]
    rw [Ambient.cut_delta, logChange_delta]
    cases z j with
    | none => rfl
    | some y =>
      have hx : (y⁻¹.val • Ambient.delta ℂ σ (m + 1) j) ^ (m + 1) = 0 := by
        rw [smul_pow, Coding.JetUnit.nil, smul_zero]
      simp only [logShift, shorter_log h hx]
  exact AlgHom.congr_fun e x

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} {arc : Bool} {i j : Fin R}

theorem HodgeData.cut_pointMap (A : HodgeData S H) (hij : i.val ≤ j.val)
    (x : Ambient.Space ℂ A.jets.pointVariables.α (j.val + 1)) :
    Ambient.cut (Nat.succ_le_succ hij) (A.pointMap j x) =
      A.pointMap i (Ambient.cut (Nat.succ_le_succ hij) x) := by
  refine Ambient.cut_reindex (Nat.succ_le_succ hij) (fun l => A.outputCoordinates (.inl l))
    (A.pointMap j) (A.pointMap i) ?_ ?_ x
  · exact fun l => aeval_X (fun k => Ambient.delta ℂ A.outputVariables.α (j.val + 1)
      (A.outputCoordinates (.inl k))) l
  · exact fun l => aeval_X (fun k => Ambient.delta ℂ A.outputVariables.α (i.val + 1)
      (A.outputCoordinates (.inl k))) l

variable (b : Location A arc)

theorem Location.cut_endpoint (hij : i.val ≤ j.val)
    (x : Ambient.Space ℂ (Fin h) (j.val + 1)) :
    Ambient.cut (Nat.succ_le_succ hij) ((b.relative j).endpoint x) =
      (b.relative i).endpoint (Ambient.cut (Nat.succ_le_succ hij) x) := by
  refine Ambient.cut_reindex (Nat.succ_le_succ hij) (fun l => A.jets.torusAndLie (.inl l))
    (b.relative j).endpoint (b.relative i).endpoint ?_ ?_ x
  · exact fun l => aeval_X (fun k => Ambient.delta ℂ A.jets.pointVariables.α (j.val + 1)
      (A.jets.torusAndLie (.inl k))) l
  · exact fun l => aeval_X (fun k => Ambient.delta ℂ A.jets.pointVariables.α (i.val + 1)
      (A.jets.torusAndLie (.inl k))) l

theorem Location.cut_lie (hij : i.val ≤ j.val) (l : Fin h) :
    Ambient.cut (Nat.succ_le_succ hij) ((b.relative j).lie l) = (b.relative i).lie l := by
  simp only [Location.relative, RelativeLog.ofCoordinates, map_sub, map_one, Ambient.cut_coord]

namespace Extension

variable (τ : ℂˣ) (y : A.outputVariables.α → ℂˣ) (L : A.outputVariables.α → ℂ)
    (u : ∀ i : Fin R, (Ambient.Space ℂ A.outputVariables.α (i.val + 1))ˣ)

theorem ofTorus_cut_outputChange (hij : i.val ≤ j.val)
    (x : Ambient.Space ℂ A.outputVariables.α (j.val + 1)) :
    Ambient.cut (Nat.succ_le_succ hij) ((ofTorus b τ y L u).outputChange j x) =
      (ofTorus b τ y L u).outputChange i (Ambient.cut (Nat.succ_le_succ hij) x) :=
  cut_logChange hij τ (fun l => some (y l)) x

theorem ofTorus_cut_inputChange (hij : i.val ≤ j.val)
    (x : Ambient.Space ℂ (Fin h) (j.val + 1)) :
    Ambient.cut (Nat.succ_le_succ hij) ((ofTorus b τ y L u).inputChange j x) =
      (ofTorus b τ y L u).inputChange i (Ambient.cut (Nat.succ_le_succ hij) x) :=
  cut_logChange hij τ (fun l => some (y (A.endpointSlot l))) x

end Extension
end SectionConjecture.LogBound.JointPlan.Centres
