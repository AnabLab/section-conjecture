import SectionConjecture.LogBound.SeedEstimates.ClosedTour
import SectionConjecture.LogBound.TateSeeds.ShiftedTate

/-!
# Visits on the scalar chart with the assigned cusp sheet

Trcal 114–124 and 207–233. The choice of a lift can change
independently at each intermediate vertex. The transported row
at an insertion reads the prescribed column of the marked block.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Schanuel Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Filter Matrix
open scoped Grid Alphabet UpperHalfPlane

open ArchSlice.Wire.Letters

variable {b : TensorBand} {w : CuspRoute Unit}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {t : T}
    {B : MarkedBlock P b.n} {E : ArchChart B} {N : ℕ}
    {k : ℝ} {a : ThermalData k} {temp : Therm} {W : GridW a temp} {D ε M : ℝ}
    {L h : ℕ}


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
theorem closed_trip
    (a₀ : w.M.G →* Equiv.Perm b.X) (row : Fin (w.r.n + 1) → Token b)
    (ρ : ∀ l i, w.M.G →* Equiv.Perm (b.area l i))
    (pages : ∀ l i g, ρ l i g = pageBoth l (left b (a₀ g)) i)
    (δ : Fin (w.r.n + 1) → w.M.F.A →+* ℂ) (τ : Equiv.Perm b.X)
    (s : HyperbolicMarking P t) (m : MarkedLine w.M s.p b)
    (punctured : P.Punctured) (plays : E.Plays N)
    (cost : PairingBounds b (E.B s.atMark) W D ε h)
    (holes : w.S.C.holes.card ≤ h)
    (rep : m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon B))
    (action : ∀ g, a₀ g = τ⁻¹ * m.action g * τ)
    (count : w.C = m.C) (jets : 1 ≤ w.C) (size : (w.C : ℝ) ≤ D)
    (length : 2*w.r.n+1 ≤ L) (y : Fin (w.r.n + 1) → ℍ)
    (start : y 0 = s.start) (finish : y (Fin.last w.r.n) = s.start)
    (initial : m.β s.start = δ 0)
    (closed : δ (Fin.last w.r.n) = δ 0)
    (fixed : ∀ j, (δ j).comp (Jet.origin w.S.C w.M.F) = (δ 0).comp (Jet.origin w.S.C w.M.F))
    (coord : ∀ j, δ j (Jet.coord w.S.C w.M.F) = (s.p (y j)).val)
    (edges : ∀ j : Fin w.r.n, Edges (P.U t) (s.p (y j.castSucc)) (s.p (y j.succ)) D k)
    (pos : b.n ↪ Fin w.r.n) (name : b.n → B.gen.Name)
    (first : row 0 = 1) (skip : ∀ j : Fin w.r.n, j ∉ Set.range pos → row j.succ = 1)
    (lands : ∀ i, s.loft.mark (y (pos i).succ) ∈ P.landing)
    (read : ∀ i, Reads m a₀ τ (y (pos i).succ) (δ (pos i).succ)
      (row (pos i).succ) i (B.gen.note (name i) (s.loft.mark (y (pos i).succ))))
    (frames : ∀ x ∈ P.landing, P.base x = t →
      ∀ i, FrameBound (E.B x) (E.F x) (B.gen.note (name i) x) M)
    (large : radius b.I temp.width M ≤ D) :
    Nonempty (w.Shifted (b := b) δ ρ (fun l i j => pageBoth l (row j) i) τ W
      (E.B s.atMark) (E.F s.atMark) D ε L) := by
  have base (j) : (δ j).comp (Jet.origin w.S.C w.M.F) = m.base := by
    rw [fixed j, ← initial, m.fixed]
  have one (j : Fin (w.r.n + 1)) :
      ∃! g, w.M.F.push g (m.β (y j)) = δ j :=
    PadicMatch.existsUnique_push_eq w.M (fun f => RingHom.congr_fun
      ((m.fixed (y j)).trans (base j).symm) f) ((m.coord (y j)).trans (coord j).symm)
  choose g hg using fun j => (one j).exists
  have ends j (same : m.β (y j) = δ j) : g j = 1 :=
    (one j).unique (hg j) ((MarkedSystems.Torsor.push_one _ _).trans same)
  let e j := left b (τ * (a₀ (g j))⁻¹)
  let sh j := e j * (row j)⁻¹ * (e j)⁻¹
  have allowed (j) : VertexShear.Allowed b (E.B s.atMark) (E.stands s (y j)) temp D (sh j) := by
    have trivial (l) (h : row l = 1) :
        VertexShear.Allowed b (E.B s.atMark) (E.stands s (y l)) temp D (sh l) := by
      rw [show sh l = 1 by simp [sh, h]]
      exact .mono .skip ((Nat.cast_nonneg w.C).trans size)
    cases j using Fin.cases with
    | zero => exact trivial 0 first
    | succ j =>
      by_cases hj : j ∈ Set.range pos
      · obtain ⟨i, rfl⟩ := hj
        have hit : sh (pos i).succ =
            flick b false i (B.gen.note (name i) (s.loft.mark (y (pos i).succ))) := by
          simp only [sh, e, read i _ (hg _), mul_inv_cancel_right]
        rw [hit, E.stands_apply, ← plays.basePair s (y (pos i).succ)]
        exact .mono (.unit (frames _ (lands i) (s.loft.base _) i) false i) large
      · exact trivial j.succ (skip j hj)
  obtain ⟨fin, two, num⟩ := punctures s m punctured holes
  let v (j) : MarkedLine.Visit a :=
    ⟨y j, fun _ _ => y j, fun _ => tendsto_const_nhds⟩
  let trip : m.Trip (E.B s.atMark) W (E.F s.atMark) D ε L :=
    { N := h, finite := fin, two := two, holes := num, cost := cost
      ρ := s.mon B, rep := rep, f := E.stands s, family := plays.family s
      pos := count ▸ jets, size := count ▸ size, n := w.r.n, bound := length
      v := v, edge := edges
      start := by simp only [v, start, E.stands_apply]
      stop := by simp only [v, finish, E.stands_apply]
      shear := sh
      allowed := allowed }
  refine ⟨⟨P.U t, s.p, m, trip, count, rfl, a₀, row, pages, fun _ _ _ => rfl,
    action, g, ends _ ?_, ends _ ?_, ?_, ?_⟩⟩
  · rw [start, initial]
  · rw [finish, initial, closed]
  · intro j
    change (left b (a₀ (g j)))⁻¹ * row j * left b (a₀ (g j)) =
      (left b τ)⁻¹ * (sh j)⁻¹ * left b τ
    simp only [sh, e, map_mul, map_inv]
    group
  intro n
  refine Eventually.of_forall fun _ j => ?_
  change w.M.F.push (g j)⁻¹ (δ j) = m.β (y j)
  rw [← hg j, ← MarkedSystems.Torsor.push_mul, inv_mul_cancel,
    MarkedSystems.Torsor.push_one]

end
end SectionConjecture.LogBound.SeedEstimates.CuspRoute
