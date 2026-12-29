import SectionConjecture.LogBound.SeedEstimates.TransportedRows
import SectionConjecture.LogBound.SeedEstimates.ShiftedVisits
import SectionConjecture.LogBound.SeedEstimates.VertexChanges
import SectionConjecture.LogBound.SeedEstimates.ReferenceNotes
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ChangeSlot

/-!
# Horizontal visits of a whole issued seed tour

Trmark 163–217, trcal 207–258. Match each vertex over the actual
line coordinate. The same changes pull the arithmetic insertions
back to the named columns, with the period family and its cost
taken at the prescribed starting point of the original grid.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Schanuel Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Filter Matrix
open scoped Grid Alphabet UpperHalfPlane

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} (u : Letters w) (wet : w.Wet) (θ : Spin) (τ : Equiv.Perm b.X)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {t : T}
    {B : MarkedBlock P b.n} {E : ArchChart B} {N : ℕ}
    {k : ℝ} {a : ThermalData k} {temp : Therm} {W : GridW a temp} {D ε M : ℝ}
    {L h : ℕ}

local notation "δ" => evalMarkings σ (w.palette θ) (wet θ)

private theorem punctures (s : HyperbolicMarking P t) (m : MarkedLine w.M s.p b)
    (punctured : P.Punctured) (bound : w.S.C.holes.card ≤ h) :
    (P.U t : Set ℂ)ᶜ.Finite ∧ 2 ≤ (P.U t : Set ℂ)ᶜ.ncard ∧
    (P.U t : Set ℂ)ᶜ.ncard ≤ h := by
  obtain ⟨n, hn, ha⟩ := ArchChart.ringCount punctured
  refine ⟨(ha t).1, hn.trans (ha t).2.ge, ?_⟩
  have e : (P.U t : Set ℂ)ᶜ = m.base '' (w.S.C.holes : Set w.S.A) := by
    ext z
    simp [m.holes, eq_comm]
  rw [e]
  exact (Set.ncard_image_le w.S.C.holes.finite_toSet).trans
    (by simpa only [Set.ncard_coe_finset] using bound)

/-- A whole tour follows the same cuspidal sheet at both ends.
The intermediate stops are lifted over the specified coordinates,
without a connectedness assumption on the full frame torsor. -/
theorem closed_tour (s : HyperbolicMarking P t) (m : MarkedLine w.M s.p b)
    (punctured : P.Punctured) (plays : E.Plays N)
    (cost : PairingBounds b (E.B s.atMark) W D ε h)
    (holes : w.S.C.holes.card ≤ h)
    (rep : m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon B))
    (action : ∀ g, u.main g = τ⁻¹ * m.action g * τ)
    (count : w.C = m.C) (jets : 1 ≤ w.C) (size : (w.C : ℝ) ≤ D)
    (length : 2*w.r.n+1 ≤ L) (y : Fin (w.r.n + 1) → ℍ)
    (start : y 0 = s.start) (finish : y (Fin.last w.r.n) = s.start)
    (initial : m.β s.start = δ 0)
    (closed : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1)
    (coord : ∀ j, δ j (Jet.coord w.S.C w.M.F) = (s.p (y j)).val)
    (edges : ∀ j : Fin w.r.n, Edges (P.U t) (s.p (y j.castSucc)) (s.p (y j.succ)) D k)
    (pos : b.n ↪ Fin w.r.n) (name : b.n → B.gen.Name)
    (first : u.row 0 = 1) (skip : ∀ j : Fin w.r.n, j ∉ Set.range pos → u.row j.succ = 1)
    (lands : ∀ i, s.loft.mark (y (pos i).succ) ∈ P.landing)
    (read : ∀ i, Reads m u.main τ (y (pos i).succ) (δ (pos i).succ)
      (u.row (pos i).succ) i (B.gen.note (name i) (s.loft.mark (y (pos i).succ))))
    (frames : ∀ x ∈ P.landing, P.base x = t →
      ∀ i, FrameBound (E.B x) (E.F x) (B.gen.note (name i) x) M)
    (large : radius b.I temp.width M ≤ D) :
    Nonempty (u.ShiftedVisits wet θ τ W (E.B s.atMark) (E.F s.atMark) D ε L) := by
  have base : m.base = foot wet (θ true) := by
    rw [← m.fixed s.start, initial]
    exact eval_base wet θ 0
  obtain ⟨g, hg⟩ := vertex_changes wet θ m y base coord
  obtain ⟨fin, two, num⟩ := punctures s m punctured holes
  have hit (i : b.n) := u.bettiRow_at τ g (pos i).succ i _
    (read i _ (hg _).1)
  let v (j) : MarkedLine.Visit a :=
    ⟨y j, fun _ _ => y j, fun _ => tendsto_const_nhds⟩
  let trip : m.Trip (E.B s.atMark) W (E.F s.atMark) D ε L :=
    { N := h, finite := fin, two := two, holes := num, cost := cost
      ρ := s.mon B, rep := rep, f := E.stands s, family := plays.family s
      pos := count ▸ jets, size := count ▸ size, n := w.r.n, bound := length
      v := v, edge := edges
      start := by simp only [v, start, E.stands_apply]
      stop := by simp only [v, finish, E.stands_apply]
      shear := u.bettiRow τ g
      allowed := u.bettiRow_allowed τ g s plays y pos name first skip hit lands frames
        ((Nat.cast_nonneg w.C).trans size) large }
  refine ⟨⟨P.U t, s.p, m, trip, count, rfl, action, g, (hg 0).2.2 ?_,
    (hg _).2.2 ?_, u.bettiRow_pull τ g, ?_⟩⟩
  · rw [start, initial]
  · rw [finish, initial, eval_closed wet θ closed]
  intro n
  refine Eventually.of_forall fun _ j => ?_
  change w.M.F.push (g j)⁻¹ (δ j) = m.β (y j)
  rw [← (hg j).1, ← MarkedSystems.Torsor.push_mul, inv_mul_cancel,
    MarkedSystems.Torsor.push_one]

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
