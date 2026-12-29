import SectionConjecture.LogBound.LegendreBlock.CMRouted
import SectionConjecture.LogBound.LegendreBlock.CMRouteTransfer
import SectionConjecture.LogBound.TorusCharts.CommonRoutes

/-!
# One route family for all ordinary blocks on the CM line

Trmark 163–209. On the enlarged central punctured line take a single
starting mark in each fibre. For every ordinary coordinate choose
generators for the identity and trace there. Interpolate their union
once. On the resulting moving cage a single placement works for all
these generators and the scalar block, with the same initial marks
across all the ordinary blocks of that placement.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.BlockModel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open TorusCharts TorusCharts.Centre SAV AV Vertical Polynomial LegendreBlock

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {A : Type}

section Paths

variable {Q : Type} {D : B.LineData Q Unit} {σ : k →+* ℂ} {w : ℂ}

local notation "Names" => Fin (Fintype.card (Ix × Ix)) × Unit

private def combine (p : A → Bool → D.Paths σ w (fun _ : Names => ())) :
    D.Paths σ w (fun _ : A × Bool × Names => ()) where
  γ x j := (p j.1 j.2.1).γ x j.2.2
  cont x j := (p j.1 j.2.1).cont x j.2.2
  source x j := (p j.1 j.2.1).source x j.2.2
  finish x j := (p j.1 j.2.1).finish x j.2.2
  mem x j t := (p j.1 j.2.1).mem x j.2.2 t

private def restrictTo (p : D.Paths σ w (fun _ : A × Bool × Names => ())) (i : A)
    (hot : Bool) : D.Paths σ w (fun _ : Names => ()) where
  γ x j := p.γ x (i, hot, j)
  cont x j := p.cont x (i, hot, j)
  source x j := p.source x (i, hot, j)
  finish x j := p.finish x (i, hot, j)
  mem x j t := p.mem x (i, hot, j) t

end Paths

variable [TopologicalSpace B.Fibre] [Finite A]
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {P : PuncturedLineData B.ring} {y : A → B.ring}

local notation "Commands" => A × Bool × Fin (Fintype.card (Ix × Ix)) × Unit

/-- Choose all routes on the central line, before selecting the
translated cover, the displacements or the marked moving line. -/
theorem cm_central_paths (d : Common P (2 : E)⁻¹ y) (σ : k →+* ℂ)
    (cont : ∀ t : B.ring, Continuous (fun x : B.Fibre => σ (x t)))
    (a : LegendreBlock.Pair (2 : E)⁻¹)
    (w : ℂ) (hw : ∀ x : B.Fibre, ∀ j : ↥P.holes, w ≠ σ (x j)) :
    let F : B.Fibre → B.ring →+* ℂ := fun x => σ.comp x.toRingHom
    let P₀ := d.lines F cont
    let D := LineData.ofPunctured (B := B) P d.cusp
    ∃ (y₀ : B.Fibre → P₀.Y) (paths : D.Paths σ w (fun _ : Commands => ())),
      (∀ x, P₀.co (y₀ x) = (x, D.basePoint σ w x)) ∧ Nonempty (paths.routes.Auxiliary σ) ∧
      ∀ i hot, LineData.Generates
        (LineData.noteTransport P₀ ((d.block F cont a i).bell (fun _ => rfl) hot) y₀)
        (fun x j => paths.γ x (i, hot, j)) := by
  intro F P₀ D
  have base (x : B.Fibre) : D.basePoint σ w x = w := by
    change σ (x (0 : B.ring)) + w = w
    rw [map_zero, map_zero, zero_add]
  have start (x : B.Fibre) : ∃ t : P₀.Y, P₀.co t = (x, D.basePoint σ w x) := by
    rw [base]
    exact P₀.exists_over (P₀.mem_U.mp ((d.mem F cont x w).mpr (hw x)))
  choose y₀ hy using start
  have hU (x : B.Fibre) : (P₀.U x : Set ℂ) = D.line σ x :=
    Set.ext fun z => d.mem F cont x z
  have aux (x : B.Fibre) : P₀.aux x = σ (x (D.aux ())) := by
    change 1 = σ (x P.aux)
    rw [d.aux, map_one, map_one]
  have choosePath (i : A) (hot : Bool) :
      ∃ p : D.Paths σ w (fun _ : Fin (Fintype.card (Ix × Ix)) × Unit => ()),
        LineData.Generates
          (LineData.noteTransport P₀ ((d.block F cont a i).bell (fun _ => rfl) hot) y₀) p.γ := by
    have both := (d.block F cont a i).both (fun _ => rfl)
    have spans : ((d.block F cont a i).bell (fun _ => rfl) hot).Spans := by
      cases hot
      · exact both.1
      · exact both.2
    exact LineData.exists_generates (D := D) (P := P₀) (y₀ := y₀) (σ := σ) (c := w)
      (gen := (d.block F cont a i).bell (fun _ => rfl) hot) () hU aux spans hy
  choose p generate using choosePath
  have two : ∃ j j' : ↥P.holes, j ≠ j' := by
    have : Nontrivial ↥P.holes :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; exact d.large)
    exact exists_pair_ne _
  exact ⟨y₀, combine p, hy, ⟨(combine p).auxiliary two⟩, generate⟩

/-- One interpolation for all the blocks. The columns at the path
ends span subgroups of finite index for both sections, on the
placement that also carries the scalar system. -/
theorem cm_generating_family [CharZero k] [IsAlgClosed k]
    (d : Common P (2 : E)⁻¹ y) (σ : k →+* ℂ)
    (cont : ∀ t : B.ring, Continuous (fun x : B.Fibre => σ (x t)))
    (a : LegendreBlock.Pair (2 : E)⁻¹)
    (w : ℂ) (hw : ∀ x : B.Fibre, ∀ j : ↥P.holes, w ≠ σ (x j)) :
    let D := LineData.ofPunctured (B := B) P d.cusp
    ∃ paths : D.Paths σ w (fun _ : Commands => ()), Nonempty (paths.routes.Auxiliary σ) ∧
      ∀ {m : ℕ} {ε : ℝ} {O : OriginChart G} {s : V.family.Normalized O}
        {ι : Type} {z : ι → O.R}
        (b : PathBoxes paths.routes.path paths.routes.patches ε (m + 2))
        (r : (paths.routes.diagram b).OnCover s z σ)
        {T : Type} [CommRing T] [IsDomain T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
        {Q : PuncturedLineData T} {Y : A → T}
        {M : BlockModel r p q P Q Y} {hc : M.HasCMHoles} (W : M.CMFibre hc),
        ∀ le : E ≤ M.hall.E, (∀ j, q (Y j) = y j) →
        ∃ (f : A → Pass M.cage.W (LegendreBlock.chart (2 : E)⁻¹).U)
          (_ : ∀ j, BlockFrames M.cage a (f j))
          (l : A → LegendreBlock.Lines W.lines a) (y₁ : B.Fibre → W.lines.Y),
          (∀ j, (f j).toHom = (M.holes.common E).toChart (H := M.hall) le j ∧
            (∀ t, (l j).mark t = (f j).lift (W.placement.mark t)) ∧
            (∀ x, (l j).y x = σ (x (q (Y j))))) ∧
          (∀ x, W.lines.co (y₁ x) = (x, w)) ∧
          (∀ x j, let t := liftEnd W.lines (y₁ x) ((paths.interpolated b r).γ x j)
            t = liftEnd W.lines (y₁ x) (paths.γ x j) ∧ t ∈ W.lines.landing ∧
            (line M.hall.E).H.loc W.scalar.s =
              (line M.hall.E).H.loc (W.scalar.f.lift (W.placement.mark t))) ∧
          ∀ i hot, LineData.Generates (LineData.noteTransport W.lines ((l i).bell W.aux hot) y₁)
            (fun x j => (paths.interpolated b r).γ x (i, hot, j)) := by
  intro D
  let F : B.Fibre → B.ring →+* ℂ := fun x => σ.comp x.toRingHom
  let P₀ := d.lines F cont
  obtain ⟨y₀, paths, start, aux, generates⟩ := cm_central_paths d σ cont a w hw
  refine ⟨paths, aux, ?_⟩
  intro m ε O s ι z b r T _ _ p q Q Y M hc W le read
  obtain ⟨f, frames, l, eq⟩ := W.ordinary a le
  obtain ⟨y₁, start₁, ends⟩ := W.route_ends d.cusp d.aux paths b r hw
  refine ⟨f, frames, l, y₁, eq, start₁, ends, ?_⟩
  intro i hot
  have base (x : B.Fibre) : D.basePoint σ w x = w := by
    change σ (x (0 : B.ring)) + w = w
    rw [map_zero, map_zero, zero_add]
  have same : (d.block F cont a i).y = (l i).y := by
    funext x
    rw [(eq i).2.2 x, read]
    rfl
  have hU (x : B.Fibre) : (P₀.U x : Set ℂ) = D.line σ x :=
    Set.ext fun z => d.mem F cont x z
  have carry := LegendreBlock.Lines.generates_across
    (d.block F cont a i) (l i) same (fun _ => rfl) W.aux hU (W.central d.cusp)
    d.aux y₀ y₁ start (fun x => by rw [base]; exact start₁ x)
    hot (restrictTo paths i hot) (generates i hot)
  intro x
  let g := (l i).bell W.aux hot
  have he : (fun j => LineData.noteTransport W.lines g y₁ x j
      ((paths.interpolated b r).γ x (i, hot, j))) =
      (fun j => LineData.noteTransport W.lines g y₁ x j (paths.γ x (i, hot, j))) := by
    funext j
    exact congrArg (g.note j.2) (ends x (i, hot, j)).1
  rw [he]
  exact carry x

end SectionConjecture.LogBound.TraceCharts.BlockModel
end
