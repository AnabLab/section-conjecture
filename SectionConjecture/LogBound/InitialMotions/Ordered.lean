import SectionConjecture.LogBound.InitialMotions.Prefix

/-!
# The common and arc prefixes in the same order

Proof-OrdinaryRun §§9.2–9.3. The relative product compares
the two lists of initial motions up to the change of the final
markings. At the identity only equality of generators is needed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InitialMotions

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel Polylogarithm
open ScalarGates TorusActions TorusCovariance
open Equiv (Perm)

variable {S : Shape} {N : ℕ} (x : Vertex S N)

/-- At each prefix, use the same values for both calculations and
keep the two markings from the prescribed terminal vertex. -/
def vertex (s : Finset S.Q) : Vertex S N where
  y := partialValue (S := S) x.y s
  first := marking x.first s
  second := marking x.second s

theorem begin_same (h : x.first.ζ = x.second.ζ) :
    (vertex x ∅).first = (vertex x ∅).second := by
  change marking x.first ∅ = marking x.second ∅
  simp [marking, h]

private theorem vertex_ext {x z : Vertex S N} (hy : x.y = z.y)
    (h₁ : x.first.ζ = z.first.ζ) (h₂ : x.second.ζ = z.second.ζ)
    (hf : x.first.r = z.first.r) (hs : x.second.r = z.second.r) : x = z := by
  rcases x with ⟨y, a, b⟩
  rcases z with ⟨y', a', b'⟩
  change y = y' at hy
  subst y'
  congr 1
  · cases a
    cases a'
    rw [TorusActions.Endpoint.mk.injEq]
    exact ⟨h₁, hf⟩
  · cases b
    cases b'
    rw [TorusActions.Endpoint.mk.injEq]
    exact ⟨h₂, hs⟩

theorem finish_vertex : vertex x Finset.univ = x := by
  refine vertex_ext (x := vertex x Finset.univ) (z := x) ?_ rfl rfl
    (funext (finish x.first)) (funext (finish x.second))
  funext i
  simp [vertex, partialValue]

variable [NeZero N] (ν : AbsoluteValue ℂ ℝ) (D : S.Q → ℕ)

private theorem small (i : S.Q) (y : S.Q → ℂˣ) :
    Small (s := S) ν 0 i y := by
  intro u hu
  simp at hu

/-- Coordinates are stored last step first, so the chronological
product is formed by multiplying each new gate on the left. -/
def chain : (l : List S.Q) → Ordered ν (vertex x ∅) (vertex x l.toFinset)
  | [] => .start
  | i :: l => by
    rw [List.toFinset_cons]
    exact .add (chain l) i 0 (D i) (enter x.first l.toFinset i)
      (enter x.second l.toFinset i) (small ν i _) (small ν i _)

/-- Execute all the initial motions, ending at the actual vertex
which will be the source of the shared ramp. -/
def toStart (l : List S.Q) (h : l.toFinset = Finset.univ) :
    Ordered ν (vertex x ∅) x :=
  (show vertex x l.toFinset = x by rw [h, finish_vertex]) ▸ chain x ν D l

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (pc : GL S.Wire (ZMod N) →* Perm Λ)

theorem matches_start (l : List S.Q) (h : l.toFinset = Finset.univ)
    (hv : Radicals.Tame N ν) (hζ : x.first.ζ = x.second.ζ) :
    (Ordered.relProducts pc (toStart x ν D l h)).Matches x :=
  Ordered.relIdentity pc _ hv (begin_same x hζ)

end
end SectionConjecture.LogBound.InitialMotions
