import SectionConjecture.LogBound.JointPlan.Centres.LayerWaves
import SectionConjecture.LogBound.JointPlan.Centres.SheetCells
import SectionConjecture.LogBound.JointPlan.Centres.ThermalGrids

/-!
# The supplied marked layer on the certified sheet

`Proof-ProbeGrids` §3 (blueprint, #2349), for the one Hodge grid of §23.8, `trsync.tex` 112–116,
and the common representatives of `trwindow.tex` 118–133.

* `GridInputs.Layer.tendsto_defect`: on the square of radius `N - 1`, the raw states of a marked
  layer of radius `N` and the certified waves represent the same limiting objects: both
  directional defects, divided by `log k_i`, tend to zero;
* `GridInputs.Input.sound_of_tendsto`: at almost every stage, two such sheets are sound for the
  same nodes;
* `GridInputs.Layer.sound`: hence the layer is sound on that square for the nodes of every grid
  system on which the certified sheet is.
-/

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid
open Filter Topology
open Active Active.Stage

local instance : Arena.Facts := Arena.Facts.holds

namespace GridInputs

variable {V : Flags.Survey} {sch : V.Schedule} {u v : ℕ → ℕ} {Q : Input sch} {N : ℕ}
  {vr : Grid.Rates}

/-- `Proof-ProbeGrids` §3 ("Equality on the required square"), for the one Hodge grid and the same
representatives of §23.8, `trsync.tex` 112–116, and `trwindow.tex` 118–133: let `G` be a marked
layer of radius `N` and `x_i` certified paths at depths tending to infinity. At every site of the
square of radius `N - 1`, both directional defects between the raw state of the layer and the
certified wave, divided by `log k_i`, tend to zero. On paper: the marked cell `(1, 0)` and the
clipped endpoint of the path lie between the same two halves of the positive beacon and have equal
length (`FullBand.eq_of_length_le`); conservation of defect carries both defects along the
antidiagonal; the meet and join laws of the layer and the normalized state laws of the wave carry
them to the square `[1 - N, N]²`.

Proof: from `Layer.node_square`, which rests on `Input.beacon_obj` and `Input.obj_clip_one`, and
`tendsto_D_div_log`. -/
theorem Layer.tendsto_defect (G : Layer Q N vr) {n : ℕ → ℕ} (hn : Tendsto n Q.Z.U atTop)
    {x : ∀ i, Tuning.Path (Q.engine i)}
    (hx : ∀ᶠ i in (Q.Z.U : Filter ℕ), Tuning.Ellipse (Q.engine i) (n i) (x i))
    {j : ℤ × ℤ} (hj : Grid.In (N - 1) j) :
    Tendsto (fun i => ((G.sheet i j).D (Tuning.wave (x i) j)).toReal /
        Real.log (Q.Z.K.height i)) Q.Z.U (𝓝 0) ∧
      Tendsto (fun i => ((Tuning.wave (x i) j).D (G.sheet i j)).toReal /
        Real.log (Q.Z.K.height i)) Q.Z.U (𝓝 0) := by
  have hN := G.data.size
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hj
  have e := G.node_square hn hx (p := j.1) (q := j.2) (by omega) (by omega) (by omega)
    (by omega)
  have hg := G.data.good (i := j) ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  exact ⟨tendsto_D_div_log hg (Q.waves_good hx j) e,
    tendsto_D_div_log (Q.waves_good hx j) hg e.symm⟩

/-- `Proof-ProbeGrids` §3 ("At the stage"), for the same representatives of `trwindow.tex`
118–133: let `W, W'` be sheets on the arenas of the engines, the cells of `W` at a site `j`
eventually localized and Maxwell, and both directional defects at `j` divided by `log u_i` tending
to zero. At almost every stage of a stage ultrafilter with good worlds, index filter the
ultrafilter of the thermal input and `PreservesZero`, the transferred cell of `W` is sound for
every node of every grid system (at the height `u^*`, on the engine's arena, of any rate) for which
the transferred cell of `W'` is sound. On paper: `PreservesZero` makes both transferred defects
infinitesimal against `log k`; `sound_for` gives an object for the viable cell of `W`, whose two
gaps to the node vanish by `Sound.gap`, and antisymmetry identifies it with the node.

Proof: from `Input.viable_cellAt`, `Input.sample_D_div_log`, `PadCalculus.sound_for` and
`PadCalculus.Sound.gap`. -/
theorem Input.sound_of_tendsto (Q : Input sch) {W W' : ∀ i, LocalScale (Q.engine i).arena}
    {j : ℤ × ℤ} (hv : ∀ᶠ i in (Q.Z.U : Filter ℕ), (W i j).Localized ∧ (W i j).Maxwell)
    (h₁ : Tendsto (fun i => ((W i j).D (W' i j)).toReal / Real.log (u i)) Q.Z.U (𝓝 0))
    (h₂ : Tendsto (fun i => ((W' i j).D (W i j)).toReal / Real.log (u i)) Q.Z.U (𝓝 0))
    {c : ℕ} {U : Ultrafilter (Stage u v c)} (hU : Tendsto Stage.world U.toFilter World.good)
    (hl : indices hU = Q.Z.U) (hz : PreservesZero U Q.Z.U) :
    ∀ᶠ (q : Stage u v c) in U.toFilter, let : World := q.world
      ∀ {c' : ℕ} (m : GridSystem (value u q.i) (Q.arenaAt q.i) c'),
        m.Sound (I := Unit) (cellAt (Q.sheetAt W' q.i) j) (m.node j) →
          m.Sound (I := Unit) (cellAt (Q.sheetAt W q.i) j) (m.node j) := by
  have ht : ∀ᶠ q in U.toFilter,
      test (M := q.world) {i | (W i j).Localized ∧ (W i j).Maxwell} q.i :=
    (mem hU).1 (hl ▸ hv)
  filter_upwards [hz _ h₁, hz _ h₂, ht, hU.eventually (Q.viable_cellAt W j),
    hU.eventually (Q.sample_D_div_log W W' j u), hU.eventually (Q.sample_D_div_log W' W j u),
    hU.eventually rig_good] with q d₁ d₂ hq hvia e₁ e₂ hg
  intro _ c' m hs
  obtain ⟨X, hX⟩ := m.sound_for Unit (hvia q.i hq)
  have g₁ : gap X (m.node j) = 0 := by
    rw [PadCalculus.Sound.gap hX hs, hg.zoom_unit_zero, ← e₁ q.i]
    exact d₁
  have g₂ : gap (m.node j) X = 0 := by
    rw [PadCalculus.Sound.gap hs hX, hg.zoom_unit_zero, ← e₂ q.i]
    exact d₂
  rw [gap_zero] at g₁ g₂
  rwa [le_antisymm g₁ g₂] at hX

/-- `Proof-ProbeGrids` §3: at almost every stage of a stage ultrafilter with good worlds, index
filter the ultrafilter of the thermal input and `PreservesZero`, the raw states of a marked layer
of radius `N` are sound on the square of radius `P < N` for the nodes of every grid system on which
the certified sheet is sound on that square. -/
theorem Layer.sound (G : Layer Q N vr) (hu : ∀ i, u i = sch.scale i ^ 2) {n : ℕ → ℕ}
    (hn : Tendsto n Q.Z.U atTop) {x : ∀ i, Tuning.Path (Q.engine i)}
    (hx : ∀ᶠ i in (Q.Z.U : Filter ℕ), Tuning.Ellipse (Q.engine i) (n i) (x i)) {P : ℕ}
    (hP : P + 1 ≤ N) {c : ℕ} {U : Ultrafilter (Stage u v c)}
    (hU : Tendsto Stage.world U.toFilter World.good) (hl : indices hU = Q.Z.U)
    (hz : PreservesZero U Q.Z.U) :
    ∀ᶠ (q : Stage u v c) in U.toFilter, let : World := q.world
      ∀ {c' : ℕ} (m : GridSystem (value u q.i) (Q.arenaAt q.i) c'),
        (∀ j, Grid.In P j → m.Sound (I := Unit)
          (cellAt (Q.sheetAt (fun i => Tuning.wave (x i)) q.i) j) (m.node j)) →
        ∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt (Q.sheetAt G.sheet q.i) j) (m.node j) := by
  have hfin : {j : ℤ × ℤ | Grid.In P j}.Finite :=
    ((Set.finite_Icc (-(P : ℤ)) P).prod (Set.finite_Icc (-(P : ℤ)) P)).subset
      fun j hj => ⟨hj.1, hj.2⟩
  have hlog (i : ℕ) : Real.log (Q.Z.K.height i) = Real.log (u i) := by
    rw [Q.height i, hu i]
  have key : ∀ j ∈ {j : ℤ × ℤ | Grid.In P j}, ∀ᶠ (q : Stage u v c) in U.toFilter,
      let : World := q.world
      ∀ {c' : ℕ} (m : GridSystem (value u q.i) (Q.arenaAt q.i) c'),
        m.Sound (I := Unit) (cellAt (Q.sheetAt (fun i => Tuning.wave (x i)) q.i) j) (m.node j) →
          m.Sound (I := Unit) (cellAt (Q.sheetAt G.sheet q.i) j) (m.node j) := by
    intro j hj
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hj
    have hj' : Grid.In (N - 1) j := ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    have hN : Grid.In N j := ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    obtain ⟨e₁, e₂⟩ := G.tendsto_defect hn hx hj'
    have hg := G.data.good hN
    exact Q.sound_of_tendsto (hg.localized.and hg.maxwell)
      (e₁.congr fun i => by rw [hlog i]) (e₂.congr fun i => by rw [hlog i]) hU hl hz
  filter_upwards [(Filter.eventually_all_finite hfin).2 key] with q hq
  intro _ c' m hm j hj
  exact hq j hj m (hm j hj)

end GridInputs

end
end SectionConjecture.LogBound
