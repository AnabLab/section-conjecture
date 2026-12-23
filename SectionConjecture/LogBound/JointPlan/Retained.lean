import SectionConjecture.LogBound.JointPlan.Budget
import SectionConjecture.LogBound.JointPlan.Angular
import SectionConjecture.LogBound.JointPlan.Programs

/-!
# Using the arithmetic lists after selection

Theorem 19.1 (`thm:pair5`), §§21.3 and 23.8 and
erratum A-1. Retain the sampled points, including the original
indices of the cloud and the actual private rotation.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open Filter Topology Flags Realization Construction

variable {K : ℕ → ℕ} {α : ℝ} {W : ℕ → Prop} {band : Scales.Band}
  {x : Scales.Rounded K α W} {p h d R t : ℕ} [Fact p.Prime]
  {F : Bands} {ε δ σ : ℝ}

/-- Choices made before observing any outcome. A single
receiving place, regime and catalogue work on the whole list. -/
structure Design (p : ℕ) [Fact p.Prime] (band : Scales.Band) (x : Scales.Rounded K α W)
    (h : ℕ) where
  place : Reverse.Place p
  regime : Regime
  series : Series band x h
  book : ∀ i m, Catalogue (series.stage i m).setup

namespace Design

variable (v : Design p band x h)

/-- Use exactly the row bounds obtained from the unselected
draws. None of the geometric choices affects this plan. -/
def plan : Sampling.Plan band x :=
  v.series.protocol.plan v.series.protocol.arithmetic.choose

/-- All observations are taken on the same product law. -/
theorem arithmetic : Arithmetic v.plan :=
  v.series.protocol.arithmetic.choose_spec

variable (sel : ℕ → ℕ → ℕ → ℕ) (r : (v.plan.experiments sel).s.Schedule)

/-- The catalogue at the actual retained scale and depth.
The first two positions are dropped as in `Register.schedule`. -/
def bookAt (i : ℕ) := v.book (r.index (i + 2)) (r.depth (i + 2))

/-- Cloud indices retained in the row and mesh estimates. -/
def thinning (i : ℕ) := sel (r.index (i + 2)) (r.depth (i + 2))

/-- The joint geometric and arithmetic list on one retained
replica of this very experiment. -/
abbrev Here (D : Lifts h d) (i m : ℕ) (σ : ℝ) :=
  AtReplica v.place (v.bookAt sel r i) (v.thinning sel r i)
    (r.result (i + 2)) m D i σ

end Design

/-- Boundary preparations before pulling back along the common
root cover. -/
def PreparedAt {n : ℕ} (c : ComplexList n) (r : Regime) (k : ℝ) (x : c.Label) :=
  CirclesAt r k (c.windows x.1) (c.b x.1) (c.o x.1) (c.a x.1) x.2

variable {v : Design p band x h} {sel : ℕ → ℕ → ℕ → ℕ}
  {r : (v.plan.experiments sel).s.Schedule} {D : Lifts h d}
  {g : Calibration (Register.schedule r x)} {A : g.Amplitudes}

/-- On eligible scales keep all sufficiently late successes.
The subsequence test quantifies over varying replica, lift and
marking. It is applied to the already fixed choices. -/
structure Chosen (v : Design p band x h) (sel : ℕ → ℕ → ℕ → ℕ)
    (r : (v.plan.experiments sel).s.Schedule) (D : Lifts h d)
    {g : Calibration (Register.schedule r x)} (A : g.Amplitudes) (σ : ℝ) where
  keep : ℕ → ℕ → Prop
  late : ∀ᶠ i in g.l, A.m i ≤ (Register.schedule r x).depth i →
    (∀ y, g.E i y / Amplitude.dyadic (A.m i) + Amplitude.dyadic (A.m i) ≤
      2 * Amplitude.dyadic (A.m i)) →
    ∀ᶠ m in atTop, (r.result (i + 2)).success m → keep i m
  data : ∀ i m, keep i m → v.Here sel r D i m σ
  prep : Along g.l (Γ := fun i => Σ j : {m // keep i m}, (data i j.val j.property).C.Label)
    (fun i a => PreparedAt (data i a.1.val a.1.property).C v.regime
      (((Register.schedule r x).scale i ^ 2 : ℕ) : ℝ) a.2)

/-- Reuse the same retained outcomes for the disks and the
actual prices. The further subsequence only verifies the disk
bound, as required by erratum A-1. -/
def Chosen.replicas (z : Chosen v sel r D A σ) :
    Replicas p v.regime (Register.schedule r x) ((v.plan.experiments sel).retained r)
      D A σ where
  keep := z.keep
  late := z.late
  B i m hm := (z.data i m hm).pairing
  disks := by
    obtain ⟨ok, hok, ht⟩ := z.prep
    refine ⟨ok, hok, fun s hs ha a => ?_⟩
    obtain ⟨t, hm, h⟩ := ht s hs ha a
    exact ⟨t, hm, h.mono fun _ e => CirclesAt.circles e⟩

end
end SectionConjecture.LogBound.JointPlan
