import SectionConjecture.LogBound.RaySizes.Speed
import SectionConjecture.LogBound.RaySizes.Levels
import SectionConjecture.LogBound.Flags.Atlas
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

/-!
# The common receiving atlas from the two-row distance law

Sections 15, 16 and 20. The only metric input about the tap
values is the apartment formula of [S, cloud-templates (2)] with
fixed bottoms. The factor ρ includes the squared change in top
for one reference step.
-/

namespace SectionConjecture.LogBound.RaySizes

noncomputable section
open Flags
open scoped Classical

variable {A : Type} [AddCommGroup A] {n cap : ℕ} {D : Chain A}
    {c : Chart A n} {p q : Profile}

open OAI.NumberTheory.Transcendence.Schanuel CAT

variable {X : Type} [MetricSpace X] {v : Sites A cap → X} {ρ : ℝ}

/-- The CAT(0) inequality used for the three midpoints of §15.
It applies to any point on both half-spheres. -/
theorem midpoint [Space X] : Midpoints X := by
  intro a b m ha hb z
  have hm : m = chord a b halfTime := by
    apply eq_chord
    · rw [dist_comm m a, coe_halfTime]
      linarith
    · rw [dist_comm m b, coe_halfTime]
      linarith
  rw [hm]
  have h := cn a b halfTime z
  rw [coe_halfTime] at h
  linarith

/-- The Euclidean distance formula for moving just the tops of
the independent coordinates, on the whole list of tap sites. -/
def Apartment (v : Sites A cap → X) (ρ : ℝ) : Prop :=
  ∀ n, 2 * n ≤ cap + 2 → ∀ (c : Chart A n) (p q : Profile),
    p.Fits n cap → q.Fits n cap →
    dist (v (slots c p cap)) (v (slots c q cap)) ^ 2 =
      ρ * ∑ j ∈ Finset.range n,
        (weight (c.u j) * ((p.u j : ℝ) - q.u j) ^ 2 +
          weight (c.v j) * ((p.v j : ℝ) - q.v j) ^ 2)

/-- All profiles in the same chart, including its doubled directions. -/
def Apartment.flat (h : Apartment v ρ) (hn : 2 * n ≤ cap + 2) (c : Chart A n) :
    Patch X n cap where
  point p := v (slots c p cap)
  w j := ρ * weight (c.u j)
  w' j := ρ * weight (c.v j)
  sq p q hp hq := by
    rw [h n hn c p q hp hq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_add, ← mul_assoc, ← mul_assoc]

/-- One realization on all charts, without separate compatibility
assumptions for the five flags. -/
def Apartment.atlas [Space X] (h : Apartment v ρ) : Atlas A X cap where
  cold := v (levels (single ⊥) cap)
  ray D := v (levels D cap)
  midpoint := midpoint
  flat _ hn c := ⟨h.flat hn c, congrArg v (same (cold c)),
    fun _ _ he _ => congrArg v (same he)⟩

/-- The anchor of any adapted ray has an intrinsic squared length.
It may be evaluated with a different chart on each side. -/
theorem Apartment.length [Finite A] (h : Apartment v ρ) (hn : 2 * n ≤ cap + 2)
    (he : c.Reads D p) (hp : p.Fits n cap) :
    dist (v (levels (single ⊥) cap)) (v (levels D cap)) ^ 2 = ρ * energy D cap := by
  have hz : Profile.zero.Fits n cap := fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  rw [← same (cold c), ← same he, h n hn c _ _ hz hp, energy_eq he hp]
  simp [Profile.zero]

end
end SectionConjecture.LogBound.RaySizes
