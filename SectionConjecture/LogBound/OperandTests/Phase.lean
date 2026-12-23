import SectionConjecture.LogBound.OperandTests.Readings
import SectionConjecture.LogBound.OperandTests.Register

/-!
# Common catalogue addresses for all receiver tuples

Theorem 19.1 and §23.8. Choose the addresses once per
rotation. The geometric identifications may then use the
chosen tuple at each request.
-/

namespace SectionConjecture.LogBound.OperandTests

noncomputable section

open Filter Topology Flags Volume Sampling Construction Planning JointPlan RowLaws
open scoped Classical

variable {B : Model} {h d q N n b m j : ℕ} {v : RowLaws.Batch B h N q}
  {r : Reports v} {sel : ℕ → ℕ} {a : Test}
  {u : (v.stage.T.retain sel).experiment.Outcome}
  {I : Type} {A : I → Decay} {σ Rp Rc W : ℝ} {t : Thresholds A σ}

open Hubs UnitGrid Realization
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable {p : ℕ} [Fact p.Prime] {D : Lifts h d} {i : ℕ}
  {C : ComplexList v.stage.B.d} {L : Lists p h d u.cloud (u.ok m)}

/-- The two orders share a common size, pair of signal
scales and mesh before selecting a receiver tuple. -/
structure Both (r : Reports v) (sel : ℕ → ℕ)
    (u : (v.stage.T.retain sel).experiment.Outcome) (m j : ℕ)
    (a : Test) (n : ℕ) (σ : ℝ) where
  I : Type
  tails : I → Decay
  mesh : Thresholds tails σ
  Rp : ℝ
  Rc : ℝ
  W : ℝ
  positive : 0 < W
  forward : Lookup r sel u m j a n Rp Rc W mesh
  reverse : Lookup r sel u m j a n Rp Rc W mesh

/-- This pair consists exactly of the two evaluated reports. -/
def Both.ordered (z : Both r sel u m j a n σ) :
    Pair r.book sel u m j a n σ :=
  pair z.positive z.forward z.reverse

/-- The unused values in the definition of a trial do not
occur on the common filter. All requests and all mesh points
use the recorded observation after choosing the units. -/
theorem Both.active (z : Both r sel u m j a n σ)
    {v₀ : ∀ i ν, Torus p (L.dim i ν)} (h : L.Chosen j v₀) :
    ∀ᶠ i in u.cloud, ∃ (hi : z.forward.active i) (hi' : z.reverse.active i), ∀ q,
      z.ordered.forward.block q i =
        (probe (z.forward.key i hi q)).read (sample v.stage.setup sel u i j) ∧
      z.ordered.reverse.block q i =
        (probe (z.reverse.key i hi' q)).read (sample v.stage.setup sel u i j) := by
  have hv : ∀ᶠ i in u.cloud, u.ok m i j := h.mono fun _ h => h.1
  filter_upwards [z.forward.read hv, z.reverse.read hv] with i h₁ h₂
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨a, b, fun q => ⟨ha q, hb q⟩⟩

/-- The finite addresses for the five tests at each request.
This data is common to all simultaneous choices of units. -/
structure Addresses (r : Reports v) (sel : ℕ → ℕ)
    (u : (v.stage.T.retain sel).experiment.Outcome) (m j d : ℕ) (σ : ℝ) where
  size : Request h d → ℕ
  rows : ∀ ν a, Both r sel u m j a (size ν) σ

variable (z : Addresses r sel u m j d σ)

/-- A geometric reading of these very reports for each choice
of units. Their order may be identified by equality of sizes. -/
def Addresses.Displays (place : Reverse.Place p) (D : Lifts h d) (i : ℕ)
    (C : ComplexList v.stage.B.d) (L : Lists p h d u.cloud (u.ok m)) : Prop :=
  let _ := place.valuation
  ∀ v₀, L.Chosen j v₀ → ∀ ν, ∃ (g : Flags.Transport) (h₀ : g.arc.n = z.size ν),
    Nonempty (Readings D i C L v₀ ν g (h₀.symm ▸ fun a => (z.rows ν a).ordered))

/-- The entire comparison of the five flags at one good
private rotation. -/
def Addresses.phase {place : Reverse.Place p} (hz : z.Displays place D i C L) :
    AtPhase place r.book sel u m D i C L j σ where
  n := z.size
  pairs ν a := (z.rows ν a).ordered
  realize := by
    let _ := place.valuation
    exact fun v₀ hv ν => realize (fun a => (z.rows ν a).ordered) (hz v₀ hv ν)

/-- Per successful replica, one list of analytic tests and
one simultaneous receiver family suffice for all admissible
private rotations. The register in each comparison is built
from the given report addresses. -/
def replica (place : Reverse.Place p) (r : Reports v) (sel : ℕ → ℕ)
    (u : (v.stage.T.retain sel).experiment.Outcome) (m : ℕ)
    (D : Lifts h d) (i : ℕ) (σ : ℝ)
    (C : ComplexList v.stage.B.d) (L : Lists p h d u.cloud (u.ok m))
    (h : ∀ j, C.Good (angle v.stage.setup sel u j) →
      ∃ z : Addresses r sel u m j d σ, z.Displays place D i C L) :
    AtReplica place r.book sel u m D i σ where
  C := C
  L := L
  positions j hj := (h j hj).elim fun z hz => ⟨z.phase hz⟩

end
end SectionConjecture.LogBound.OperandTests
