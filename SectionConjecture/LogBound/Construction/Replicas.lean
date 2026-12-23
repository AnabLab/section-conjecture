import SectionConjecture.LogBound.Construction.Disks
import SectionConjecture.LogBound.Construction.Specialize
import SectionConjecture.LogBound.Realization.Schedule

/-!
# One joint replica on each successful index

Theorem 19.1 (`thm:pair5`), addendum `st:191` and §23.8.
Each replica is tested on the chosen cloud with its prescribed
rotation. Keep the whole lift distribution in both calculations.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open Filter Topology

open Flags Realization

variable {e : Experiment} {p h d i m : ℕ} [Fact p.Prime] {σ : ℝ}

/-- The analytic windows, the list of unit tests and the signed
comparisons are chosen for one replica of an actual outcome. -/
structure Pairing (p : ℕ) [Fact p.Prime] (a : Rotation e) (r : e.Outcome) (m : ℕ)
    (D : Lifts h d) (i : ℕ) (σ : ℝ) where
  C : ComplexList a.n
  L : Hubs.Lists p h d r.cloud (r.ok m)
  rows : ∀ j, C.Good (a.angle (e.shift^[j] r.phase)) →
    Nonempty (Specialization D i L j σ)

variable {a : Rotation e} {r : e.Outcome} {D : Lifts h d} {z : Regime} {k : ℝ}

/-- The list at this replica suffices for all requests and both
orders at every threshold. -/
theorem Pairing.trials (B : Pairing p a r m D i σ) (hz : z.Ready k)
    (h : ∀ x, B.C.Disks z k x) :
    Nonempty (Trials p a r m (D.target i) σ) := by
  obtain ⟨T, hT⟩ := B.C.recover hz h
  refine ⟨T, B.L, fun j hj u hu => ?_⟩
  obtain ⟨b⟩ := B.rows j ((hT _).mp hj)
  exact b.observe hu

variable {s : Survey} {q : s.Schedule} {g : Calibration q} {A : g.Amplitudes}
  {v : ∀ i, Rotation (q.experiment i)}

/-- Before using the disk estimates. At each retained scale impose
the finite preparation thresholds for *all* labels in choosing
which replicas to keep. For recovery use the square of the geometric
scale, as in `Register.scales`. -/
structure Replicas (p : ℕ) [Fact p.Prime] (z : Regime) (q : s.Schedule)
    (v : ∀ i, Rotation (q.experiment i)) (D : Lifts h d) {g : Calibration q}
    (A : g.Amplitudes) (σ : ℝ) where
  keep : ℕ → ℕ → Prop
  late : ∀ᶠ i in g.l, A.m i ≤ q.depth i →
    (∀ y, g.E i y / Amplitude.dyadic (A.m i) + Amplitude.dyadic (A.m i) ≤
      2 * Amplitude.dyadic (A.m i)) →
    ∀ᶠ m in atTop, (q.result i).success m → keep i m
  B : ∀ i m, keep i m → Pairing p (v i) (q.result i) m D i σ
  disks : Along g.l (Γ := fun i => Σ j : {m // keep i m}, (B i j.val j.property).C.Label)
    (fun i x => (B i x.1.val x.1.property).C.Disks z ((q.scale i ^ 2 : ℕ) : ℝ) x.2)

/-- Extract no new cloud, grid or disc on passing to a bad subsequence.
The threshold in m may depend on i. -/
theorem Replicas.atScale (w : Replicas p z q v D A σ) :
    ∀ᶠ i in g.l, A.m i ≤ q.depth i →
      (∀ y, g.E i y / Amplitude.dyadic (A.m i) + Amplitude.dyadic (A.m i) ≤
        2 * Amplitude.dyadic (A.m i)) →
      AtScale p (v i) (q.result i) (D.target i) σ := by
  have hk : Tendsto (fun i => ((q.scale i ^ 2 : ℕ) : ℝ)) g.l atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop_mono _ (q.strictMono.tendsto_atTop.mono_left g.large)
    exact fun i => Nat.le_self_pow (by decide) _
  filter_upwards [w.late, w.disks.uniform g.large, hk.eventually z.eventually_ready]
    with i hi hx hz
  intro hmle hleak
  filter_upwards [hi hmle hleak] with m hm hsuccess
  exact (w.B i m (hm hsuccess)).trials hz fun x => hx ⟨⟨m, hm hsuccess⟩, x⟩


end
end SectionConjecture.LogBound.Construction
