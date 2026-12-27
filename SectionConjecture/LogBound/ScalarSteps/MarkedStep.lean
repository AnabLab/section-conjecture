import SectionConjecture.LogBound.ScalarSteps.Complex
import SectionConjecture.LogBound.ScalarSteps.Markings
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagHeightBounds

/-!
# The common menus on the two perturbed endpoints

Select the return labels at the limiting flags. The same finite lists
supply the logarithmic disks after perturbation and the permutation
tests on the original flags, including the two diagonal lists.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open Schanuel Presentation Circuit ShiftedLattice CAT Leakage
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames FlagConstruction TorusPaths
open TorusActions TorusCovariance

variable {ι : Type} {w : ThermalScale ι} {s : Shape} {N : ℕ} [NeZero N]
  {c : s.Code} {i : s.Q} {η H t T B ζ τ : ℝ} {C K : ℕ}
  {V : ThermalReg w} {D : ι → ℕ} [∀ j, NeZero (D j)]
  {x : Bool → ι → s.Q → ℂ} {u : Bool → s.Q → ℂ}
  {E : ThermalSystem w}

omit [NeZero N] in
/-- Both smallness hypotheses for the prescribed markings follow
from the same logarithmic disk estimate as the analytic gate. -/
theorem small_of_tube {v : AbsoluteValue ℂ ℝ} (hv : ∀ z, v z = ‖z‖)
    {y : s.Q → ℂ} (h : s.Tube c i N H B y) :
    Small v c i (point y) := by
  intro a ha
  have ht := h.letters (spin (y i)) (by rw [dist_self]; positivity) a (s.mem_active.mp ha).1
  rw [coordinateLog_center, spin_dot] at ht
  rw [hv]
  exact ht

/-- Keep the Fourier labels of the disk. Their boundary jumps act
on the full register, with no new choice of representatives. -/
theorem lift_of_loop (p : Action s N V) {l : s.Label c i N}
    {a b : s.Q → ℂ} (hl : HasHorizontalDisk τ H K a b l)
    {X Y : StateLimit E V} (f : C(Circle, StateLimit E V))
    (centre : dist (wCenter f) Y ≤ τ / 2) (radius : ∀ z, dist (f z) X ≤ B)
    (boundary : ∀ z ∈ l.good,
      dist (f z) (run (MatrixIso.perm fun j => p j (l.jump z)) X) ≤ τ / 2) :
    (stitch p l).LiftSuccess X Y B (τ / 2) τ := by
  refine ⟨fun z => run (X := StateLimit E) (MatrixIso.perm fun j => p j (l.jump z)) X,
    ⟨hl.bad, f, centre, radius, boundary⟩, fun z _ => ?_⟩
  exact X.lim_rep.run _

/-- Work with one menu in each of the four directions. The perturbations
need only tend to the chosen endpoints along the cloud. -/
theorem menus (supply : DiskEstimates s C K τ H)
    (order : H ^ K ≤ (N : ℝ)) (code : s.CodeBounds c (H ^ C))
    (ends : ∀ a, s.AdmissibleEndpoint c H (u a))
    (off : ∀ a b, EqOutside i (u a) (u b))
    (drift : ∀ a, Tendsto (x a) w.U (𝓝 (u a)))
    (fixed : ∀ a b, ∀ᶠ j in w.U, EqOutside i (x a j) (x b j)) :
    ∃ m : Bool → Bool → Finset (s.Label c i N),
      (∀ a b, ∀ l ∈ m a b, HasHorizontalDisk τ H K (u a) (u b) l) ∧
      (∀ a b, ∃ B', ∀ᶠ j in w.U, HasLogDisks H B' (m a b) (x a j) (x b j)) := by
  choose m hm using fun a b => supply.menu i N order code (ends a) (ends b) (off a b)
  refine ⟨m, fun a b => (hm a b).test, fun a b => ?_⟩
  obtain ⟨B', hB⟩ := (hm a b).fetch
  refine ⟨B', ?_⟩
  filter_upwards [((drift a).prodMk_nhds (drift b)).eventually hB, fixed a b] with j hj fix
  exact hj fix

/-- The ordinary size used by the Cauchy bound is stable under the
allowed perturbations. -/
theorem spin_size (hH : 100 ≤ H) (ends : ∀ a, s.AdmissibleEndpoint c H (u a))
    (drift : ∀ a, Tendsto (x a) w.U (𝓝 (u a))) (i : s.Q) (a : Bool) :
    ∀ᶠ j in w.U, ‖spin (x a j i)‖ ≤ Real.exp H := by
  exact ((spin_ana _).continuousAt.tendsto.comp (tendsto_pi_nhds.mp (drift a) i)).norm.eventually
    (ge_mem_nhds ((((ends a).anchorage (by linarith)).spin_upper i).trans_lt
      (Real.exp_lt_exp.mpr (by linarith))))

/-- Apply the change from the analytic marking to the prescribed
one on the old labels, before installing the new cold slot. -/
def turn (p : Action s N V) (y : ι → s.Q → ℂ)
    (a : ∀ j, Endpoint N (point (y j))) : V ⇝ V :=
  MatrixIso.perm fun j => p j (between (s := s) (marking N (y j)) (a j))

variable (p : Action s N V) (r : ∀ b j, Endpoint N (point (x b j)))

/-- Every jet coefficient undergoes the same permutation. -/
theorem eval_turn (b : Bool) (j : ι) :
    evalGL j ((idG : mode w D ⇝ mode w D) ⨷ turn p (x b) (r b)) =
      extra (p j) (D j) (marking N (x b j)) (r b j) := by
  apply Units.ext
  rfl

/-- The step with prescribed roots on the left and right. -/
def change (d : JetRegister V D ⇝ JetRegister V D) : JetRegister V D ⇝ JetRegister V D :=
  (idG ⨷ turn p (x true) (r true)) * d * (idG ⨷ turn p (x false) (r false))⁻¹

/-- The exact matrix on the existing labels, in any stationary
auxiliary marking. The disk hypotheses are only needed at this index. -/
theorem eval_change {d : JetRegister V D ⇝ JetRegister V D} (j : ι)
    (matrix : evalGL j d = torusTransport c i (D j) (p j) (x false j) (x true j))
    {v : AbsoluteValue ℂ ℝ} (hv : ∀ z, v z = ‖z‖)
    (hx : Small v c i (point (x false j))) (hy : Small v c i (point (x true j)))
    (off : EqOutside i (x false j) (x true j))
    (A : Route N i (point (x false j)) (point (x true j))) :
    evalGL j (change p r d) = Route.port (p j) v c (D j) A (r false j) (r true j) := by
  rw [change, map_mul, map_mul, map_inv, matrix,
    eval_turn, eval_turn, port_eq (p j) (D j) hv hx hy off]

/-- The endpoints in the prescribed markings still start with cold
fresh modes. The old slots may carry an arbitrary joint state. -/
theorem change_dist (d : JetRegister V D ⇝ JetRegister V D) (X : Bool → StateLimit E V) :
    dist (run (change p r d)
        (StateLimit.cold E (mode w D) ⊠ run (turn p (x false) (r false)) (X false)))
      (StateLimit.cold E (mode w D) ⊠ run (turn p (x true) (r true)) (X true)) =
    dist (run d (StateLimit.cold E (mode w D) ⊠ X false))
      (StateLimit.cold E (mode w D) ⊠ X true) := by
  have h (a) : StateLimit.cold E (mode w D) ⊠ run (turn p (x a) (r a)) (X a) =
      run (idG ⨷ turn p (x a) (r a)) (StateLimit.cold E (mode w D) ⊠ X a) := by
    rw [run_par, run_id]
  rw [h false, h true, change, mul_eq_seq, mul_eq_seq, inv_eq_invG,
    run_seq, run_inv, run_seq, dist_run]

/-- One step on the marked scalar register. Use the unperturbed
horizontal disks for the loops, but the perturbed logarithms for
the actual matrix. The endpoint markings may change on the stationary
coordinates and may even use different generators.

The matrix agreement holds on the cloud in every auxiliary stationary
marking. The stationary choice exists there by `route` and the
`EqOutside` assertion. The model estimate retains its cold factor for
the change to relative modes before `finite_displacement`. -/
theorem marked_model_leg [E.Kit] (v : AbsoluteValue ℂ ℝ) (hv : ∀ z, v z = ‖z‖)
    (supply : DiskEstimates s C K τ H) (order : H ^ K ≤ (N : ℝ))
    (code : s.CodeBounds c (H ^ C)) (ends : ∀ a, s.AdmissibleEndpoint c H (u a))
    (off : ∀ a b, EqOutside i (u a) (u b))
    (drift : ∀ a, Tendsto (x a) w.U (𝓝 (u a)))
    (fixed : ∀ a b, ∀ᶠ j in w.U, EqOutside i (x a j) (x b j))
    (hH : 100 ≤ H) (tune : Tuned w D η H)
    (X : Bool → StateLimit E V) (q : ErrorBudget η t T (B * 2) ζ τ τ)
    (short : ∀ a, tailNorm (StateLimit.cold E V) (X a) t ≤ η / 2)
    (deep : ∀ a, tailNorm (StateLimit.cold E V) (X a) T ≤ ζ / 2)
    (loops : ∀ a b (l : s.Label c i N), HasHorizontalDisk τ H K (u a) (u b) l →
      ∃ f : C(Circle, StateLimit E V), dist (wCenter f) (X b) ≤ τ / 2 ∧
        (∀ z, dist (f z) (X a) ≤ B) ∧ ∀ z ∈ l.good,
          dist (f z) (run (MatrixIso.perm fun j => p j (l.jump z)) (X a)) ≤ τ / 2) :
    ∃ d : JetRegister V D ⇝ JetRegister V D,
      (∀ᶠ j in w.U, EqOutside i (x false j) (x true j) ∧
        ∀ A : Route N i (point (x false j)) (point (x true j)),
          evalGL j d = Route.port (p j) v c (D j) A (r false j) (r true j)) ∧
      dist (run d (StateLimit.cold E (mode w D) ⊠ run (turn p (x false) (r false)) (X false)))
        (StateLimit.cold E (mode w D) ⊠ run (turn p (x true) (r true)) (X true))
        ≤ 3 * 10^6 * η := by
  obtain ⟨m, tests, fetch⟩ := menus supply order code ends off drift fixed
  have lifts : ∀ a b, ∀ l ∈ masks p (m a b), l.LiftSuccess (X a) (X b) B (τ / 2) τ := by
    intro a b l hl
    obtain ⟨L, hL, rfl⟩ := (mem_masks ..).mp hl
    obtain ⟨f, hc, hb, he⟩ := loops a b L (tests a b L hL)
    exact lift_of_loop p (tests a b L hL) f hc hb he
  obtain ⟨d, mat, fee⟩ := model_leg p hH tune (spin_size hH ends drift i)
    fetch X q short deep lifts
  refine ⟨change p r d, ?_, (change_dist p r d X).trans_le fee⟩
  obtain ⟨_, h⟩ := fetch false true
  filter_upwards [h] with j hj
  exact ⟨hj.along, eval_change p r j (mat j) hv (small_of_tube hv hj.tube_left)
    (small_of_tube hv hj.tube_right) hj.along⟩

end

end SectionConjecture.LogBound.ScalarSteps
