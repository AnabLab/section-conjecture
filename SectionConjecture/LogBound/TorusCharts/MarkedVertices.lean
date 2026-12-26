import SectionConjecture.LogBound.TorusCharts.CentredSpread
import SectionConjecture.LogBound.TorusCharts.VertexChoice

/-!
# Regular vertices on the full translated cover

Trmark 175–186. Choose the intermediate vertices separately at the
lifts of T and then interpolate them all on the same algebra. Only the
indicated edges and puncture tests need checking at the fixed vertices.
In particular a prescribed cusp endpoint need not avoid itself.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts.Centre

noncomputable section

open Vertical AV MvPolynomial

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  (B : Centre U N K L)

/-- The movable vertices have open constraints in the chosen complex
embedding. Each index in J represents one vertex, even if it occurs
on multiple edges. -/
structure Paths (J I H : Type) where
  move : Set J
  fixed : B.Fibre → J → k
  region : B.Fibre → J → Set ℂ
  opens : ∀ x j, j ∈ move → IsOpen (region x j)
  inhabited : ∀ x j, j ∈ move → (region x j).Nonempty
  edge : I → J × J
  distinct : ∀ i, (edge i).1 ≠ (edge i).2
  puncture : H → J × B.ring
  adjacent : ∀ x i, (edge i).1 ∉ move → (edge i).2 ∉ move →
    fixed x (edge i).1 ≠ fixed x (edge i).2
  separate : ∀ x h, (puncture h).1 ∉ move →
    fixed x (puncture h).1 ≠ x (puncture h).2

namespace Paths

variable {B} {J I H : Type} (D : B.Paths J I H) (σ : k →+* ℂ)

/-- Choose all the vertices on one sheet with the stated avoidance.
Only the movable vertices are subject to the open constraints. -/
theorem choose [IsAlgClosed k] [CharZero k] [Finite J] [Finite H] (x : B.Fibre) :
    ∃ v : J → k, (∀ j ∉ D.move, v j = D.fixed x j) ∧
      (∀ j ∈ D.move, σ (v j) ∈ D.region x j) ∧
      (∀ i, v (D.edge i).1 ≠ v (D.edge i).2) ∧
      ∀ h, v (D.puncture h).1 ≠ x (D.puncture h).2 := by
  let bad := fun h => x (D.puncture h).2
  obtain ⟨v, hv, hreg, hsep⟩ := VertexChoice.select (D.fixed x)
    (Set.range bad) (Set.finite_range bad) (fun j => σ ⁻¹' D.region x j) D.move
    (fun j hj => VertexChoice.infinite σ (D.opens x j hj) (D.inhabited x j hj))
  refine ⟨v, hv, fun j hj => (hreg j hj).1, ?_, ?_⟩
  · intro i
    by_cases h : (D.edge i).1 ∈ D.move
    · exact hsep _ h _ (D.distinct i)
    by_cases g : (D.edge i).2 ∈ D.move
    · exact (hsep _ g _ (D.distinct i).symm).symm
    rw [hv _ h, hv _ g]
    exact D.adjacent x i h g
  · intro l
    by_cases h : (D.puncture l).1 ∈ D.move
    · exact fun e => (hreg _ h).2 ⟨l, e.symm⟩
    rw [hv _ h]
    exact D.separate x l h

/-- One translated principal open with the chosen presentation in
the tower generators. Its cover retains all sheets. All the adjacent
and required puncture differences are units there. -/
structure OnCover {O : OriginChart G} (s : V.family.Normalized O) {ι : Type} (z : ι → O.R)
    (D : B.Paths J I H) (σ : k →+* ℂ) where
  w : J → B.ring
  P : B.chart.Pullback s
  presentation : P.values.Presentation z
  endpoint : ∀ x : Sol P.zeroPoint (P.Cover B.ring), ∀ j ∉ D.move,
    x (P.fromSpread B.ring (w j)) = D.fixed (P.fibreEquiv B.ring x) j
  interior : ∀ x : Sol P.zeroPoint (P.Cover B.ring), ∀ j ∈ D.move,
    σ (x (P.fromSpread B.ring (w j))) ∈ D.region (P.fibreEquiv B.ring x) j
  edge : ∀ i, IsUnit (P.fromSpread B.ring (w (D.edge i).1 - w (D.edge i).2))
  puncture : ∀ h, IsUnit (P.fromSpread B.ring (w (D.puncture h).1 - (D.puncture h).2))

/-- Interpolate the entire finite family and shrink once at the origin. -/
theorem translate [IsAlgClosed k] [CharZero k] [Finite J] [Fintype I] [Fintype H]
    {O : OriginChart G} (s : V.family.Normalized O) {ι : Type} (z : ι → O.R)
    (hz : Algebra.adjoin k (Set.range z) = ⊤) : Nonempty (D.OnCover s z σ) := by
  choose v hv hg ha hp using D.choose σ
  obtain ⟨w, P, ⟨hP⟩, hw, hI, hH⟩ := B.chart.separated_vertices s z hz v
    D.edge D.puncture ha hp
  refine ⟨⟨w, P, hP, ?_, ?_, hI, hH⟩⟩
  · intro x j hj
    rw [hw]
    exact hv _ j hj
  · intro x j hj
    rw [hw]
    exact hg _ j hj

end Paths
end
end SectionConjecture.LogBound.TorusCharts.Centre
