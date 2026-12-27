import SectionConjecture.LogBound.ScalarGates.PertEval

/-!
# Small arguments of the ordinary run

Proof-OrdinaryRun §6.2. Use the stationary and moving costs of
the perturbed gate separately. The marked evaluations give the
same two smallness assertions used in the relative port proof.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverRamp

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open ArcGates ScalarGates TorusActions TorusCovariance

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {S : Shape} {n : ℕ}
  [NeZero n] {c : S.Code} {i : S.Q} {y y' : S.Q → ℂˣ} {ν : AbsoluteValue ℂ ℝ}

/-- The cost of the ordinary common gate supplies the smallness
at both ends, without any assumption about the label action. -/
theorem small_common {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {z : L → completedAt v} (ι : completedAt v →+* ℂ) (hw : wild v n = 0)
    (hν : ∀ x, ν (ι x) = ‖x‖) (hνa : IsNonarchimedean ν) (A : Route n i y y') (d : ℕ)
    {e : L → ℕ+} {var var' : L} {k k' : ℤ}
    (hk : (n : ℤ) * k = e var) (hk' : (n : ℤ) * k' = e var') {x : S.Q → K}
    {f : S.Q → Puiseux L K} (hf : ∀ j ≠ i, Based (f j)) {B : S.Q → ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : S.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j) {ρ : L → ℝ} (hρ : 0 ≤ ρ)
    (H : ∀ j ≠ i, Bill e v σ ρ 0 (-10 * wild v n) (f j)) {h : L → ℝ}
    (hh : rootSlope e var k n d v (envelope i B x σ + radEnvelope i B v n) +
      rootSlope e var' k' n d v (envelope i B x σ + radEnvelope i B v n) + ρ +
      infinity v • (Pi.single var 1 + Pi.single var' 1) ≤ h)
    (hz : ∀ j, ‖z j‖ < rad e h j)
    (hra : ι (z var ^ k) = A.left.r i)
    (hrb : ι (z var' ^ k') = A.right.r i)
    (hrj : ∀ j ≠ i,
      ι (σ (x j) * eval σ z ((radical n (f j) : (Puiseux L K)ˣ) : Puiseux L K)) = A.left.r j) :
    Small ν c i y ∧ Small ν c i y' := by
  obtain ⟨Hmon, Hp, Hq, hβ⟩ := pert_pricing d hk hk' hf hB0 hB hρ H hh
  have hρh := rho_le_of_slope d hk hk'
    (add_nonneg (envelope_nonneg i hB0 x σ) (radEnvelope_nonneg i hB0 v n)) hh
  have Hh : ∀ j ≠ i, Bill e v σ h 0 (-10 * wild v n) (f j) :=
    fun j hj => (H j hj).mono hρh (hρ.trans hρh) le_rfl le_rfl
  have hrad : ∀ j ≠ i, Absolute σ z ((radical n (f j) : (Puiseux L K)ˣ) : Puiseux L K) :=
    fun j hj => absoluteM_of_lt ((Hh j hj).radical (hf j hj)).quote hz () ()
  have habs : ∀ j, j ≠ i → Absolute σ z (pertRoots n i var k x f j) := fun j hj => by
    rw [pertRoots, ite_eq_right hj]
    exact (absolute_C _).mul (hrad j hj)
  have hev : ∀ j, j ≠ i → ι (eval σ z (pertRoots n i var k x f j)) = (A.left.r j : ℂ) :=
    fun j hj => by
      rw [pertRoots, ite_eq_right hj, eval_mul (absolute_C _) (hrad j hj), eval_C]
      exact hrj j hj
  have hma := map_eval_stationaryPart (c := c) ι habs hev
  have hmon := aground_stationaryPart (c := c)
    (r := pertRoots n i var k x f) aground_pertRoots
  have hdeg : ∀ a : S.active c i, 0 < a.val i := fun a => active_pos a
  have hp := based_rampMarked (e := e) hk hmon hdeg
  have hq := based_rampMarked (e := e) hk' hmon hdeg
  constructor
  · exact small_of_bill (e := fun o => o.elim 1 e) (h := fun o => o.elim 0 h)
      ι hw hν hνa d hp Hmon Hp hβ (fun _ => rfl) hz A.left
      (by rw [eval_rampRoot]; exact hra) hma
  · exact small_of_bill (e := fun o => o.elim 1 e) (h := fun o => o.elim 0 h)
      ι hw hν hνa d hq Hmon Hq hβ (fun _ => rfl) hz A.right
      (by rw [eval_rampRoot]; exact hrb)
      (fun a => (hma a).trans (congrArg _ (update_left_eq_right A)))

end
end SectionConjecture.LogBound.ReceiverRamp
