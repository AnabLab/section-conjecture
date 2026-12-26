import SectionConjecture.LogBound.InternalSheets.Aligned
import SectionConjecture.LogBound.InternalSheets.Fibre
import SectionConjecture.LogBound.TraceRows.Endpoints

/-!
# From the marked cover to one slice of the internal trace

Lemma 22.4, trmean 239–323. The two original lists must give
the raw volumes on the entire fibre at the two points. They
need no identification with a choice of local trivializations.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice Scored Stack Pivot Trace
open TraceRows JointPlan
open scoped Classical

variable {g n : ℕ} {I : Type} [Fintype I] [MeasurableSpace I]

namespace Cover

variable {Y : Type} [TopologicalSpace Y] {α X : Type} [Fintype X] [DecidableEq X]
  {B : Bank X} {t : ℝ} {A C : Branch α} {Λ : Trace.Basis g} {S : Set (Space g)}
  (F : Cover Y n Λ S B t A C)

/-- A reading at a base point, independently of the Lie representative. -/
def ReadsAt (price : VolumeData) (b : UnitAddTorus (Fin (2 * g))) (d : Fin n → ℝ) : Prop :=
  ∃ l, ListsFibre F.π b l ∧ ∀ i, d i = (F.W (l i)).internal.gen.vol price

/-- For a list with the right projection and no repetitions,
only the pointwise negative-picture identity remains to check. -/
theorem readsAt_of_injective {price : VolumeData} {z : Space g} (hz : z ∈ S)
    {l : Fin n → Y} (hi : Function.Injective l) (hp : ∀ i, F.π (l i) = project Λ z)
    {d : Fin n → ℝ} (hd : ∀ i, d i = (F.W (l i)).internal.gen.vol price) :
    F.ReadsAt price (project Λ z) d :=
  ⟨l, ListsFibre.of_injective (F.degree z hz) hp hi, hd⟩

end Cover

/-- Data on one slice, prior to making any simultaneous choice
of branches. Both endpoint vectors count complete fibres. -/
structure FibreSlice (r : Region g) (K L R M : ℝ)
    (p : I → UnitAddTorus (Fin (2 * g)))
    (d : ScoredTrace.Readings (I × UnitAddTorus (Fin g)) n) where
  X : Type
  [finite : Fintype X]
  [dec : DecidableEq X]
  [nx : Nonempty X]
  α : Type
  B : Bank X
  t : ℝ
  A : Branch α
  C : Branch α
  Y : Type
  [top : TopologicalSpace Y]
  [haus : T2Space Y]
  F : Cover Y n r.B (r.domain L) B t A C
  price : VolumeData
  k : ℝ
  E : ℝ
  Γ : ℝ
  ω : ℝ
  σ : ℝ
  format : Format B (Window.Rows A C) (Window.Cols A C) price k R E
  bounds : ∀ z ∈ r.domain L, ∀ y, F.π y = project r.B z → Bounds (F.W y) Γ ω σ
  size : coef A C * Γ ^ 2 * (Real.exp σ * ω) ≤ Real.exp (R * E / price.t)
  score : price.t * σ ≤ R * E
  cost : 3 * E + E ^ 3 ≤ M
  x : I → Space g
  w : Winding g
  meets : ∀ᵐ z ∂(tags I).prod (Flags.PhaseTests.law g), z ∈ d.active →
    (x z.1 ∈ r.D ∧ project r.B (x z.1) = p z.1) ∧
    (∃ y ∈ r.C, F.ReadsAt price (project r.B y) (d.arc z)) ∧
    F.ReadsAt price (project r.B (x z.1 + r.κ (Trace.angle K (w.radians z.2)))) (d.common z)

attribute [local instance] FibreSlice.finite FibreSlice.dec FibreSlice.nx FibreSlice.top
  FibreSlice.haus

variable {r : Region g} {K L R M : ℝ} {p : I → UnitAddTorus (Fin (2 * g))}
  {d : ScoredTrace.Readings (I × UnitAddTorus (Fin g)) n}

/-- One atlas for the two means. Derive the permutations at the
arc and common points separately from their lists in the fibre. -/
theorem FibreSlice.slice (s : FibreSlice r K L R M p d) (h : r.ContainsBoth K L) :
    Nonempty (Slice r K L R M p d) := by
  obtain ⟨T, hT⟩ := s.F.charts
  have read {z : Space g} (hz : z ∈ r.domain L) {v : Fin n → ℝ}
      (hv : s.F.ReadsAt s.price (project r.B z) v) :
      ∃ a, z ∈ T.V a ∧ ∃ e : Equiv.Perm (Fin n),
        ∀ i, v i = (T.W a (e i) z).internal.gen.vol s.price := by
    obtain ⟨l, hl, hd⟩ := hv
    let a : r.domain L := ⟨z, hz⟩
    have ha : z ∈ T.V a := mem_of_mem_nhds (T.nhds a)
    obtain ⟨e, he⟩ := hT a z ha l hl
    refine ⟨a, ha, e, fun i => ?_⟩
    rw [hd, he]
  refine ⟨{ X := s.X, α := s.α, B := s.B, t := s.t, A := s.A, C := s.C, T := T
            price := s.price, k := s.k, E := s.E, Γ := s.Γ, ω := s.ω, σ := s.σ
            format := s.format, bounds := ?_, size := s.size, score := s.score
            cost := s.cost, x := s.x, w := s.w, meets := ?_ }⟩
  · intro a j
    obtain ⟨e⟩ := s.F.degree a a.property
    obtain ⟨u, hu⟩ := hT a a (mem_of_mem_nhds (T.nhds a))
      (fun i => (e i).val) ⟨e, fun _ => rfl⟩
    obtain ⟨i, rfl⟩ := u.surjective j
    rw [← hu]
    exact s.bounds a a.property _ (e i).property
  · filter_upwards [s.meets] with z hz ha
    obtain ⟨hx, ⟨y, hy, h₁⟩, h₂⟩ := hz ha
    exact ⟨hx, ⟨y, hy, read (h.arc hy) h₁⟩, read (h.common _ hx.1 _) h₂⟩

end
end SectionConjecture.LogBound.InternalSheets
