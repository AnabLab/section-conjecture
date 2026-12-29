import SectionConjecture.LogBound.LegendreBlock.CMRouteFamily
import SectionConjecture.LogBound.GeneratingLine.GroundLift

/-!
# Keeping the original generators when installing the CM family

Trmark 163–209. Choose the paths and the initial marks on the enlarged
central line. The choice is independent of the mesh, polynomial
displacements and field retained in the descent. On the installed
cover, both the original lifts and the polygonal lifts generate. They
have identical endpoints in that cover for each lift of the centre.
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
    {B : Centre U N K L} {A : Type} [Finite A] {y : A → B.ring}
    {P : PuncturedLineData B.ring} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

abbrev CMNames := Fin (Fintype.card (Ix × Ix)) × Unit

/-- One start on each lift of the centre, used for every coordinate
and for both the identity and trace. -/
structure ChosenCM [TopologicalSpace B.Fibre] (H : Holes P y) (σ : k →+* ℂ)
    (cont : ∀ z : B.ring, Continuous fun x : B.Fibre => σ (x z))
    (a : LegendreBlock.Pair (2 : E)⁻¹) (w : ℂ) where
  clear : ∀ x : B.Fibre, ∀ j : ↥P.holes, w ≠ σ (x j)
  paths : (LineData.ofPunctured (B := B) P H.cusp).Paths σ w
    (fun _ : A × Bool × CMNames => ())
  auxiliary : Nonempty (paths.routes.Auxiliary σ)
  start : B.Fibre → ((H.common E).lines (fun x : B.Fibre => σ.comp x.toRingHom) cont).Y
  point : ∀ x, ((H.common E).lines (fun x : B.Fibre => σ.comp x.toRingHom) cont).co (start x) =
    (x, (LineData.ofPunctured (B := B) P H.cusp).basePoint σ w x)
  generates : ∀ i hot, LineData.Generates
    (LineData.noteTransport ((H.common E).lines (fun x : B.Fibre => σ.comp x.toRingHom) cont)
      (((H.common E).block (fun x : B.Fibre => σ.comp x.toRingHom) cont a i).bell
        (fun _ => rfl) hot) start) (fun x j => paths.γ x (i, hot, j))

namespace ChosenCM

variable [TopologicalSpace B.Fibre] {H : Holes P y} {σ : k →+* ℂ}
    {cont : ∀ z : B.ring, Continuous fun x : B.Fibre => σ (x z)}
    {a : LegendreBlock.Pair (2 : E)⁻¹} {w : ℂ}

theorem exists_of_clear (H : Holes P y) (σ : k →+* ℂ)
    (cont : ∀ z : B.ring, Continuous fun x : B.Fibre => σ (x z))
    (a : LegendreBlock.Pair (2 : E)⁻¹) (w : ℂ)
    (hw : ∀ x : B.Fibre, ∀ j : ↥P.holes, w ≠ σ (x j)) :
    Nonempty (ChosenCM H σ cont a w) := by
  obtain ⟨start, paths, point, aux, gen⟩ := cm_central_paths (H.common E) σ cont a w hw
  exact ⟨⟨hw, paths, aux, start, point, gen⟩⟩

variable (S : ChosenCM H σ cont a w)

private def part (i : A) (hot : Bool) :
    (LineData.ofPunctured (B := B) P H.cusp).Paths σ w (fun _ : CMNames => ()) where
  γ x j := S.paths.γ x (i, hot, j)
  cont x j := S.paths.cont x (i, hot, j)
  source x j := S.paths.source x (i, hot, j)
  finish x j := S.paths.finish x (i, hot, j)
  mem x j t := S.paths.mem x (i, hot, j) t

variable [CharZero k] [IsAlgClosed k] {O : OriginChart G} {s : V.family.Normalized O}
    {ι : Type} {z : ι → O.R} {m : ℕ} {ε : ℝ}
    (b : PathBoxes S.paths.routes.path S.paths.routes.patches ε (m + 2))
    (r : (S.paths.routes.diagram b).OnCover s z σ)

section Placed

variable {T : Type} [CommRing T] [IsDomain T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
    {Q : PuncturedLineData T} {Y : A → T}
    {M : BlockModel r p q P Q Y} {cm : M.HasCMHoles} (W : M.CMFibre cm)

/-- Simultaneous placement, including the two generation statements
on the new markings and the pointwise agreement of the path ends. -/
def Placed : Prop :=
  ∃ (le : E ≤ M.hall.E)
    (f : A → Pass M.cage.W (LegendreBlock.chart (2 : E)⁻¹).U)
    (_ : ∀ j, BlockFrames M.cage a (f j))
    (l : A → LegendreBlock.Lines W.lines a) (y₁ : B.Fibre → W.lines.Y),
    (∀ j, (f j).toHom = (M.holes.common E).toChart (H := M.hall) le j ∧
      (∀ t, (l j).mark t = (f j).lift (W.placement.mark t)) ∧
      (∀ x, (l j).y x = σ (x (y j)))) ∧
    (∀ x, W.lines.co (y₁ x) = (x, w)) ∧
    (∀ x j, let t := liftEnd W.lines (y₁ x) ((S.paths.interpolated b r).γ x j)
      t = liftEnd W.lines (y₁ x) (S.paths.γ x j) ∧ t ∈ W.lines.landing ∧
      (line M.hall.E).H.loc W.scalar.s =
        (line M.hall.E).H.loc (W.scalar.f.lift (W.placement.mark t))) ∧
    ∀ i hot, let tr := LineData.noteTransport W.lines ((l i).bell W.aux hot) y₁
      LineData.Generates tr (fun x j => S.paths.γ x (i, hot, j)) ∧
      LineData.Generates tr (fun x j => (S.paths.interpolated b r).γ x (i, hot, j))

theorem placed (le : E ≤ M.hall.E) (read : ∀ j, q (Y j) = y j) :
    S.Placed b r W := by
  obtain ⟨f, frames, l, eq⟩ := W.ordinary a le
  obtain ⟨y₁, start₁, ends⟩ := W.route_ends H.cusp H.aux S.paths b r S.clear
  have coord (j x) : (l j).y x = σ (x (y j)) := by rw [(eq j).2.2 x, read]
  refine ⟨le, f, frames, l, y₁, fun j => ⟨(eq j).1, (eq j).2.1, coord j⟩, start₁, ends, ?_⟩
  intro i hot tr
  let F : B.Fibre → B.ring →+* ℂ := fun x : B.Fibre => σ.comp x.toRingHom
  let D := LineData.ofPunctured (B := B) P H.cusp
  let d := H.common E
  have hU (x : B.Fibre) : ((d.lines F cont).U x : Set ℂ) = D.line σ x :=
    Set.ext fun z => d.mem F cont x z
  have same : (d.block F cont a i).y = (l i).y := funext fun x => (coord i x).symm
  have hy (x : B.Fibre) : W.lines.co (y₁ x) = (x, D.basePoint σ w x) := by
    change W.lines.co (y₁ x) = (x, σ (x (0 : B.ring)) + w)
    rw [map_zero, map_zero, zero_add, start₁]
  have carry := LegendreBlock.Lines.generates_across
    (d.block F cont a i) (l i) same (fun _ => rfl) W.aux hU (W.central H.cusp)
    H.aux S.start y₁ S.point hy hot (S.part i hot) (S.generates i hot)
  refine ⟨carry, fun x => ?_⟩
  have sameEnd : (fun j => tr x j ((S.paths.interpolated b r).γ x (i, hot, j))) =
      (fun j => tr x j (S.paths.γ x (i, hot, j))) := by
    funext j
    exact congrArg (((l i).bell W.aux hot).note j.2) (ends x (i, hot, j)).1
  rw [sameEnd]
  exact carry x

end Placed

/-- All coordinate lifts, the actual CM marking and the frame towers
live on one domain, with the required field included in its chart. -/
def Descended (F₀ : IntermediateField ℚ k) (Z : A → B.ring[X]) : Prop :=
  let Y := fun i => Polynomial.C (y i) + Polynomial.X * Z i
  ∃ (T : Type) (_ : CommRing T) (p : B.ring[X] →+* T) (q : T →+* B.ring)
    (Q : PuncturedLineData T) (M : BlockModel r p q P Q (p ∘ Y))
    (_ : IsDomain T) (cm : M.HasCMHoles) (W : M.CMFibre cm),
    p.Etale ∧ q.comp p = evalRingHom 0 ∧
    (∀ i, M.M.D.incl (M.y i) = p (Y i)) ∧
    (∀ i, M.M.D.toSpread (M.y i) = y i) ∧
    F₀ ≤ M.M.A.F ∧ F₀.map σ.toRatAlgHom ≤ M.hall.E ∧ S.Placed b r W

end ChosenCM

section Reading

open PeriodFlags TorusCharts.GenericData LegendreBlock.Sections
open SeedEstimates.GeneratingLine

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    [TopologicalSpace B.Fibre] [DiscreteTopology B.Fibre]
    {F Ω K' R J' : Type} [Field F] [CharZero F] [Field Ω] [CharZero Ω]
    [Field K'] [Algebra K' Ω] [CommRing R] {h d n' : ℕ} {S : FlagData F h}
    {T : FrameData S d n'} {θ : F →+* Ω} {xb : J' → Ω}
    {ρ : R →+* K'} {base : R →+* B.ring}
    {e : B.ring →+* markingField K' (entries T θ xb)}
    {τ : Set (MvPolynomial (ListIndex h d n' J' (Index h)) R)}
    (v : TorusCharts.GenericData.Reading ρ (entries T θ xb) base e τ)
    (u : MvPolynomial (ListIndex h d n' J' (Index h)) R)
    (hu : generic ρ (entries T θ xb) u ^ 2 = -1)
    (sub : MarkedCharts.lineTests (cmListed u) 1 ⊆ τ)

/-- Install the chosen paths after interpolation, retaining an arbitrary
number field of coefficients and the field of the prescribed pair. -/
theorem cm_install {σ : k →+* ℂ}
    {cont : ∀ z : B.ring, Continuous fun x : B.Fibre => σ (x z)}
    {a : LegendreBlock.Pair (2 : E)⁻¹} {w : ℂ} {O : OriginChart G}
    {s : V.family.Normalized O} {ι : Type} {z : ι → O.R} {m : ℕ} {ε : ℝ}
    (hB : Nonempty B.Fibre)
    {H : Holes (cmLine v u hu sub) (LegendreBlock.Sections.coord v)}
    (S₀ : ChosenCM H σ cont a w)
    (boxes : PathBoxes S₀.paths.routes.path S₀.paths.routes.patches ε (m + 2))
    (r : (S₀.paths.routes.diagram boxes).OnCover s z σ)
    (h₀ : r.w (.inl none) = 0)
    (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀] (Z : Fin h → B.ring[X]) :
    S₀.Descended boxes r F₀ Z := by
  obtain ⟨j, F', hF', hj, mem⟩ := exists_ground_lift σ E
  have : FiniteDimensional ℚ ↥(F₀ ⊔ F') := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨T', _, p, q, Q, M, dom, cm, W, et, zero, moving, centre, field, large⟩ :=
    cm_routed v u hu sub (F₀ ⊔ F') hB H.cusp S₀.paths boxes r h₀ Z
  have le : E ≤ M.hall.E := by
    intro x hx
    exact large ⟨j ⟨x, hx⟩, le_sup_right (a := F₀) (mem ⟨x, hx⟩), hj ⟨x, hx⟩⟩
  have keep : F₀ ≤ M.M.A.F := le_sup_left.trans field
  exact ⟨T', inferInstance, p, q, Q, M, dom, cm, W, et, zero, moving, centre, keep,
    IntermediateField.map_mono σ.toRatAlgHom keep,
    S₀.placed boxes r W le (fun i => (M.origin i).symm.trans (centre i))⟩

end Reading

end SectionConjecture.LogBound.TraceCharts.BlockModel
end
