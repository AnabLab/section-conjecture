import SectionConjecture.LogBound.JointPlan.Centres.LayerAgreement

/-!
# The raw page and the issued sheet

Keep the ordinary representatives used for the common grid. On the
whole inner square they represent exactly the objects of every later
marked layer. No choice of exponent, marking or angle enters this fact.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.GridInputs

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid Filter Topology LimitStates SweepEstimates
open Active Active.Stage

attribute [local instance] Arena.Facts.holds FullBandLaws.holds

variable {V : Flags.Survey} {sch : V.Schedule} {u v : ℕ → ℕ}

/-- Retain the comparison with all marked layers, on the same sheet. -/
def Input.Represents (Q : Input sch) (W : ∀ i, LocalScale (Q.engine i).arena) : Prop :=
  ∀ {N : ℕ} {vr : Grid.Rates} (G : Layer Q N vr) (j : ℤ × ℤ), Grid.In (N - 1) j →
    let w : ComplexBandFamily Q.Z.B cap Unit := fun i => W i j
    w.Good ∧ w.obj = G.W.node j

private theorem le_of_defect {Z : ThermalSequence ℕ} {t : Therm}
    {x y : ComplexBandFamily Z.B t Unit} (hx : x.Good) (hy : y.Good)
    (h : Tendsto (fun i => ((x i).D (y i)).toReal / Real.log (Z.K.height i)) Z.U (𝓝 0)) :
    x.obj ≤ y.obj := by
  have hk : Soil Z.B Z.K.height := Soil.of_trace Z.trace
  rw [FullBand.le_iff, ← hx.shows.D hy.shows, ← Scale.eval_zero Z.B.toScale]
  apply hk.eval.2
  simp only [sub_zero]
  exact h

/-- Choose the same clamped sheet as in `exists_sound_grids`, retaining
the comparison that the bounds and the two defects give before transfer. -/
theorem Input.exists_representing_grids (Q : Input sch) (hu : ∀ i, u i = sch.scale i ^ 2)
    {n : ℕ → ℕ} (hn : Tendsto n Q.Z.U atTop) {x : ∀ i, Tuning.Path (Q.engine i)}
    (hx : ∀ᶠ i in (Q.Z.U : Filter ℕ), Tuning.Ellipse (Q.engine i) (n i) (x i)) :
    ∃ W' : ∀ i, LocalScale (Q.engine i).arena, Q.Represents W' ∧ ∀ c : ℕ, 1 ≤ c →
      ∀ (U : Ultrafilter (Stage u v c)) (hU : Tendsto Stage.world U.toFilter World.good),
        indices hU = Q.Z.U → PreservesZero U Q.Z.U →
        ∀ᶠ (q : Stage u v c) in U.toFilter, let : World := q.world
          ∃ m : GridSystem (value u q.i) (Q.arenaAt q.i) c, m.W = Q.sheetAt W' q.i ∧
            ∀ j, m.Sound (I := Unit) (cellAt (Q.sheetAt (fun i => Tuning.wave (x i)) q.i) j)
              (m.node j) := by
  have hu' (i : ℕ) : (u i : ℝ) = (Q.engine i).k := by
    rw [hu i]
    exact (Q.height i).symm
  have hk : Tendsto (fun i => (Q.engine i).k) Q.Z.U atTop := Q.Z.grows
  obtain ⟨D, C, hC, hs⟩ := SoundGrids.exists_clamp_same hk hn hx
  have bounds := SoundGrids.bounds hk hx hC
  refine ⟨fun i => SoundGrids.clampSheet D C (x i), ?_, fun c hc U hU hl hz =>
    SoundGrids.sound_grids hu' hn hx bounds hs hc hU hl hz⟩
  intro N vr G j hj w
  have hN := G.data.size
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hj
  have he := G.node_square hn hx (p := j.1) (q := j.2) (by omega) (by omega)
    (by omega) (by omega)
  have hw : w.Good :=
    ⟨bounds.mono fun _ h => (h.good j).1, bounds.mono fun _ h => (h.good j).2⟩
  have hw' := Q.waves_good hx j
  refine ⟨hw, Eq.trans ?_ he.symm⟩
  exact le_antisymm (le_of_defect hw hw' (hs j).2) (le_of_defect hw' hw (hs j).1)

end SectionConjecture.LogBound.GridInputs
