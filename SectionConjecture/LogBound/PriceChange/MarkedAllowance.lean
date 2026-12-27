import SectionConjecture.LogBound.ScalarSteps.MarkedStep
import SectionConjecture.LogBound.PriceChange.TransportGate
import SectionConjecture.LogBound.ArchDecay.Composite

/-!
# The rate of a prescribed scalar transport

Trcal 449–495 and trmean 57–60. Apply the two Cauchy bounds on the
tube where the prescribed port is evaluated. Changing the two
markings is free. The displacement allowance also pays for any terminal with those
evaluations on the cloud, including the one chosen for displacement.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open Schanuel Presentation Circuit ShiftedLattice CAT Leakage
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames FlagConstruction TorusPaths
open TorusActions TorusCovariance

open ArchDecay (Within)
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {W : Env ι} {s : Shape} {N : ℕ} [NeZero N]
  {c : s.Code} {i : s.Q} {η H τ : ℝ} {C K : ℕ}
  {V : ThermalReg W.thermalScale} {D : ι → ℕ} [∀ j, NeZero (D j)]
  {x : Bool → ι → s.Q → ℂ} {u : Bool → s.Q → ℂ}

private theorem agree_within {T U : V ⇝ V} (h : Within T η)
    (eq : ∀ᶠ j in W.U, evalGL j T = evalGL j U) : Within U η := by
  constructor
  · intro ε hε
    filter_upwards [h.1 ε hε, eq] with j hj he
    rwa [show U.mat j = T.mat j from congrArg Units.val he.symm]
  · intro ε hε
    filter_upwards [h.2 ε hε, eq] with j hj he
    rwa [show U.back j = T.back j from congrArg (fun a => (a⁻¹).val) he.symm]

variable (p : Action s N V) (r : ∀ b j, Endpoint N (point (x b j)))

private theorem change_within {d : JetRegister V D ⇝ JetRegister V D}
    (h : Within d η) : Within (change p r d) η := by
  have turn₀ (a : Bool) : Within ((idG : mode W.thermalScale D ⇝ mode W.thermalScale D) ⨷
      turn p (x a) (r a)) 0 :=
    PriceChange.interposed_within _ (ArchDecay.perm _)
  have inv : Within (invG ((idG : mode W.thermalScale D ⇝ mode W.thermalScale D) ⨷
      turn p (x false) (r false))) 0 := ⟨(turn₀ false).2, (turn₀ false).1⟩
  simpa only [change, mul_eq_seq, inv_eq_invG, zero_add, add_zero] using
    inv.seq (h.seq (turn₀ true))

/-- Both directions of the action on the original labels have the
rate used to charge displacement in `PriceChange.marked_transport_stable`. -/
theorem marked_within (v : AbsoluteValue ℂ ℝ) (hv : ∀ z, v z = ‖z‖)
    (supply : DiskEstimates s C K τ H) (order : H ^ K ≤ (N : ℝ))
    (code : s.CodeBounds c (H ^ C)) (ends : ∀ a, s.AdmissibleEndpoint c H (u a))
    (off : ∀ a b, EqOutside i (u a) (u b))
    (drift : ∀ a, Tendsto (x a) W.thermalScale.U (𝓝 (u a)))
    (fixed : ∀ a b, ∀ᶠ j in W.thermalScale.U, EqOutside i (x a j) (x b j))
    (hH : 100 ≤ H) (tune : Tuned W.thermalScale D η H)
    {g : JetRegister V D ⇝ JetRegister V D}
    (read : ∀ᶠ j in W.thermalScale.U, EqOutside i (x false j) (x true j) ∧
      ∀ R : Route N i (point (x false j)) (point (x true j)),
        evalGL j g = Route.port (p j) v c (D j) R (r false j) (r true j)) :
    Within g (3 * 10^6 * η) := by
  let := CauchyBound.holds
  obtain ⟨m, _, fetch⟩ := menus supply order code ends off drift fixed
  obtain ⟨d, data, mat⟩ := exists_bidirectional_transport CauchyTransportEstimates.holds
    c i V p D x m η H hH tune (spin_size hH ends drift i) fetch
  have spare (ε : ℝ) (he : 0 < ε) : 10000 * η < 3 * 10^6 * η + ε := by
    linarith only [tune.1, he]
  have hd : Within d (3 * 10^6 * η) :=
    ⟨fun ε hε => CauchyBound.bound data.forward.some tune _ (spare ε hε),
      fun ε hε => CauchyBound.bound data.backward.some tune _ (spare ε hε)⟩
  apply agree_within (change_within p r hd)
  obtain ⟨_, h⟩ := fetch false true
  filter_upwards [h, read] with j hj hg
  let R := route N hg.1
  exact (eval_change p r j (mat j) hv (small_of_tube hv hj.tube_left)
    (small_of_tube hv hj.tube_right) hj.along R).trans (hg.2 R).symm

end
end SectionConjecture.LogBound.ScalarSteps
