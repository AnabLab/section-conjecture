import SectionConjecture.LogBound.Hubs.List

/-!
# One private rotation at all successful replicas

Lemma 23.2 (`lem:orbit`) and Theorem 19.1 (`thm:pair5`).
The test of a replica at orbit coordinate j uses the initial
point of the experiment and its actual j-th iterate. Each new
cloud entry can have a different finite list of hub tests.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Realization

noncomputable section

open Flags Flags.PhaseTests

/-- Private coordinates of an experiment. The observable angle
translates by v under the shift used in the arithmetic prefix test. -/
structure Rotation (e : Experiment) where
  n : ℕ
  v : UnitAddTorus (Fin n)
  average : Averages v
  angle : e.Θ → UnitAddTorus (Fin n)
  shift : ∀ θ, angle (e.shift θ) = angle θ + v

variable {e : Experiment} {p h d : ℕ} [Fact p.Prime]

/-- Identification along the actual orbit, keeping the initial
phase fixed after the experiment has selected its outcome. -/
theorem Rotation.iterate (a : Rotation e) (θ : e.Θ) (j : ℕ) :
    a.angle (e.shift^[j] θ) = a.angle θ + j • a.v := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', a.shift, ih, succ_nsmul, add_assoc]

/-- The successful test at a cloud index uses this same shift and
the same sample of auxiliary data. -/
theorem orbit_ok (r : e.Outcome) (m i j : ℕ) :
    r.ok m i j ↔ (e.shift^[j] r.phase, r.sample i) ∉ e.fail (r.index i) m := by
  have he : (Prod.map e.shift (id : e.Y (r.index i) → e.Y (r.index i)))^[j]
      (r.phase, r.sample i) = (e.shift^[j] r.phase, r.sample i) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  unfold Experiment.Run.ok
  rw [he]

/-- Complex windows and analytic hub lists at one replica, on a
rotation already chosen before taking the cloud limit. -/
structure Trials (p : ℕ) [Fact p.Prime] (a : Rotation e) (r : e.Outcome) (m : ℕ)
    (f : Targets h d) (σ : ℝ) where
  tests : Batch a.n
  lists : Hubs.Lists p h d r.cloud (r.ok m)
  observe : ∀ j, tests.Good (a.angle (e.shift^[j] r.phase)) →
    ∀ u, lists.Chosen j u → Nonempty (Observations f σ)

/-- The orbit used in the prefix count also serves every window
and every requested unit test. -/
def Trials.checks {a : Rotation e} {r : e.Outcome} {m : ℕ} {f : Targets h d} {σ : ℝ}
    (b : Trials p a r m f σ) : UnitGrid.Checks p f σ r.cloud (r.ok m) :=
  b.lists.checks a.average (a.angle r.phase) b.tests fun j hj =>
    b.observe j (by rw [a.iterate]; exact hj)

variable {s : Survey} {r : s.Schedule} {g : Calibration r} {δ : ℝ}

/-- Arithmetic input at one retained scale. An arbitrary threshold
in the dyadic replicas is allowed at that scale and precision. -/
def AtScale (p : ℕ) [Fact p.Prime] {e : Experiment} (a : Rotation e) (r : e.Outcome)
    (f : Targets h d) (σ : ℝ) : Prop :=
  ∀ᶠ m in atTop, r.success m → Nonempty (Trials p a r m f σ)

/-- These trials suffice before choosing either a successful
replica, a private phase or a family of unit tuples. -/
theorem AtScale.later {i : ℕ} {a : Rotation (r.experiment i)} {f : Targets h d}
    {η : ℝ} (A : g.Amplitudes)
    (h : AtScale p a (r.result i) f (δ / 100 + η)) :
    UnitGrid.Later p A δ i f η := by
  filter_upwards [h] with m hm _ _ hs
  exact (hm hs).map Trials.checks

end
end SectionConjecture.LogBound.Realization
