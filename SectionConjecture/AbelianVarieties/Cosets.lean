import SectionConjecture.AbelianVarieties.Points
import SectionConjecture.Foundations.AbVarBridge

/-!
# Abelian subvarieties and torsion translates

The conventions of the abelian Zilber–Pink preprint and draft Lemma
7.3 (`lem:zpopen`). Over an algebraically closed field of characteristic
zero a closed connected subset whose rational points form a subgroup
is an abelian subvariety with its reduced structure. The pointwise
description makes the same connected component as in (1.1) available.
-/

open SAV

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {G : AbVar k}

/-- The underlying closed connected subgroup, described on k-points. -/
structure Subvariety (G : AbVar k) where
  carrier : Set G.sch.left
  closed : IsClosed carrier
  connected : IsConnected carrier
  zero : image (0 : G.Point k) ∈ carrier
  sub : ∀ a b : G.Point k, image a ∈ carrier → image b ∈ carrier →
    image (a - b) ∈ carrier

namespace Subvariety

variable (B : Subvariety G)

/-- The corresponding subgroup of k-points. -/
def points : AddSubgroup (G.Point k) :=
  AddSubgroup.ofSub {x | image x ∈ B.carrier} ⟨0, B.zero⟩ (by
    intro a ha b hb
    change image (a + -b) ∈ B.carrier
    rw [← sub_eq_add_neg]
    exact B.sub a b ha hb)

@[simp] lemma mem_points (x : G.Point k) : x ∈ B.points ↔ image x ∈ B.carrier := Iff.rfl

def dim : WithBot ℕ∞ := topologicalKrullDim B.carrier

/-- Membership in the union of all torsion translates of B. -/
def inDivisionHull (x : G.Point k) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n • x ∈ B.points

end Subvariety

/-- One special subvariety, in the terminology of the abelian
Zilber–Pink preprint. -/
structure TorsionCoset (G : AbVar k) where
  B : Subvariety G
  τ : G.Point k
  torsion : ∃ n : ℕ, 0 < n ∧ n • τ = 0

def TorsionCoset.points (C : TorsionCoset G) : Set (G.Point k) :=
  {x | x - C.τ ∈ C.B.points}

/-- The elementary division-hull reformulation. The reverse direction
uses surjectivity of multiplication on the abelian subvariety. -/
theorem Subvariety.inDivisionHull_iff (B : Subvariety G)
    (hdiv : ∀ n : ℕ, 0 < n → ∀ x ∈ B.points, ∃ y ∈ B.points, n • y = x)
    (x : G.Point k) :
    B.inDivisionHull x ↔ ∃ C : TorsionCoset G, C.B = B ∧ x ∈ C.points := by
  constructor
  · rintro ⟨n, hn, hx⟩
    obtain ⟨y, hy, he⟩ := hdiv n hn _ hx
    refine ⟨⟨B, x - y, n, hn, by rw [smul_sub, he, sub_self]⟩, rfl, ?_⟩
    change x - (x - y) ∈ B.points
    rwa [sub_sub_cancel]
  · rintro ⟨C, rfl, hx⟩
    obtain ⟨n, hn, he⟩ := C.torsion
    refine ⟨n, hn, ?_⟩
    have h := C.B.points.nsmul_mem (show x - C.τ ∈ C.B.points from hx) n
    rwa [smul_sub, he, sub_zero] at h

/-- The genericity condition for the ambient abelian variety in
Lemma 7.3 (`lem:zpopen`). -/
def NoProperTorsionCoset (G : AbVar k) (X : Set G.sch.left) : Prop :=
  ∀ C : TorsionCoset G, C.B.dim < G.dim →
    ∃ x : G.Point k, image x ∈ X ∧ x ∉ C.points

/-- Ambient group as a closed connected subgroup of itself. -/
def Subvariety.whole (G : AbVar k) : Subvariety G where
  carrier := Set.univ
  closed := isClosed_univ
  connected := isConnected_univ (α := G.toTC.toScheme)
  zero := Set.mem_univ _
  sub _ _ _ _ := Set.mem_univ _

@[simp] theorem Subvariety.whole_dim (G : AbVar k) :
    (Subvariety.whole G).dim = G.dim :=
  IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ G.sch.left).isHomeomorph

/-- The genericity condition in an abelian subvariety of a larger group.
Both the subgroup and the translating torsion point must lie in A. -/
def NoProperTorsionCosetIn (A : Subvariety G) (X : Set G.sch.left) : Prop :=
  ∀ C : TorsionCoset G, C.B.carrier ⊆ A.carrier → C.τ ∈ A.points → C.B.dim < A.dim →
    ∃ x : G.Point k, image x ∈ X ∧ x ∉ C.points

theorem NoProperTorsionCoset.whole {X : Set G.sch.left} (h : NoProperTorsionCoset G X) :
    NoProperTorsionCosetIn (Subvariety.whole G) X := by
  intro C _ _ hc
  rw [Subvariety.whole_dim] at hc
  exact h C hc

end
end SectionConjecture.AV
