import SectionConjecture.LogBound.LegendreBlock.CMActual
import SectionConjecture.LogBound.LegendreBlock.CMHoleDescent
import SectionConjecture.LogBound.MarkedCharts.DiscretePlacement
import SectionConjecture.LogBound.MarkedCharts.OrderedHall
import SectionConjecture.LogBound.TorusCharts.Listed
import SectionConjecture.LogBound.TorusCharts.PolygonTransport
import SectionConjecture.LogBound.TraceCharts.BlockLevel

/-!
# Ordinary and CM blocks on one family of interpolated lines

Trmark 163–209 and fxstart 10–31. The routes through the expanded
puncture list already test every vertex against every required hole.
Use their translated cover to descend a polynomial displacement.
Over all lifts of the centre, take one placement in the descended cage.
Both the ordinary blocks and the scalar block use its marks. The
polygons and the original paths end at the same marks in this cover.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open MarkedCharts.HallFrames SeedEstimates.GeneratingLine

namespace LegendreBlock.Common

variable {H : Hall} {C : Cage H} {I : Type} {y : I → H.A}
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E}
    {X : Type} [TopologicalSpace X] {P : MarkedLines X} {π : X → H.Pt}

/-- Realize an ordinary block on a supplied placement of the entire
cage. Its mark is the lift of the same mark as for the scalar block. -/
def placedLines (d : Common C c y) (a : Pair c) (i : I)
    (p : Placement C P (fun t => (π t).toRingHom)) (f : Pass C.W (chart c).U)
    (hw : f.ψ ((chart c).open.X none) = C.w)
    (hy : f.ψ ((chart c).open.X (some ())) = algebraMap H.A C.B (y i)) :
    Lines P a where
  toMarking := TateLanding.project (placed p) f
  y t := π t (y i)
  place z := by
    let s := (placed p).base z
    have avoid : ∀ j ∈ C.holes, z.val.2 ≠ π z.val.1 j :=
      fun j hj => (p.mem _ _).mp z.property ⟨j, hj⟩
    have base : C.baseHom.pt s = π z.val.1 := C.ptBase _ _ avoid
    have val : s C.w = z.val.2 := C.ptW _ _ avoid
    funext j
    rcases j with _ | ⟨⟩
    · change s (f.ψ ((chart c).open.X none)) = z.val.2
      rw [hw, val]
    · change s (f.ψ ((chart c).open.X (some ()))) = π z.val.1 (y i)
      rw [hy]
      change C.baseHom.pt s (y i) = _
      rw [base]
  finite t := by
    apply (Set.finite_range (fun h : ↥C.holes => π t h)).subset
    intro w hw
    by_contra hn
    exact hw ((p.mem t w).mpr (fun h e => hn ⟨h, e.symm⟩))
  apart t := d.apart (π t).toRingHom i

end LegendreBlock.Common

namespace TraceCharts.BlockModel

open TorusCharts TorusCharts.Centre SAV AV Vertical MarkedCharts Polynomial LegendreBlock

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {G : AbVar k}
  {n N : ℕ} {V : Universal G n} {U : ScalarOpen V.family}
  {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] [IsDomain T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}
  {A : Type} {Y : A → T}

section Fibre

variable (R : BlockModel C p q P Q Y)

/-- The point of the hall above each lift of the chosen centre. -/
def cmPoint (x : B.Fibre) : R.hall.Pt :=
  ⟨(σ.comp x.toRingHom).comp R.M.D.toSpread, fun r =>
    (R.M.D.orderedHall σ (σ.comp x.toRingHom) (fibre_point_spreadChart x)).a.commutes r⟩

variable [TopologicalSpace B.Fibre]

/-- Use the universal marking on the total punctured line, restricted
to the lifts of the centre. The CM marking uses this placement. -/
structure CMFibre (h : R.HasCMHoles) where
  lines : MarkedLines B.Fibre
  placement : Placement R.cage lines (fun x => (R.cmPoint x).toRingHom)
  scalar : TateLanding.Actual (π := R.cmPoint) h.hi placement R.holes.cusp

theorem exists_cm_fibre [DiscreteTopology B.Fibre] (h : R.HasCMHoles) :
    Nonempty (R.CMFibre h) := by
  obtain ⟨lines, ⟨b⟩⟩ := Placement.exists_of_discrete R.cage R.cmPoint
  obtain ⟨S⟩ := TateLanding.actual R.cage h.hi (π := R.cmPoint) b
    R.holes.cusp R.holes.aux h.pos h.neg
  exact ⟨⟨lines, b, S⟩⟩

namespace CMFibre

variable {R} {h : R.HasCMHoles} (W : R.CMFibre h)

/-- Every hole of the actual cover comes from a central puncture,
and every central puncture occurs. -/
theorem central (hc : P.cusp) (x : B.Fibre) :
    (W.lines.U x : Set ℂ) = (LineData.ofPunctured (B := B) P hc).line σ x := by
  have holes : R.M.D.toSpread '' (R.M.line.holes : Set R.M.D.R) = P.holes :=
    R.M.holes_specialize.trans R.central
  ext w
  change w ∈ W.lines.U x ↔ ∀ t : ↥P.holes, w ≠ σ (x t)
  rw [W.placement.mem]
  constructor
  · intro free t
    have ht : t.val ∈ R.M.D.toSpread '' (R.M.line.holes : Set R.M.D.R) := by
      rw [holes]
      exact t.property
    obtain ⟨j, hj, he⟩ := ht
    rw [← he]
    exact free ⟨j, hj⟩
  · intro free j
    have hj : R.M.D.toSpread j.val ∈ (P.holes : Set B.ring) := by
      rw [← holes]
      exact ⟨j.val, j.property, rfl⟩
    exact free ⟨_, hj⟩

theorem aux (x : B.Fibre) : W.lines.aux x = 1 := by
  rw [← W.placement.aux, show R.cage.aux = 1 from R.holes.aux, map_one]

/-- Every ordinary pair has its frame tower and marked lines on the
same cover as the CM block. The coordinate on every central fibre
is the original reading at that lift. -/
theorem ordinary {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    (a : LegendreBlock.Pair (2 : E)⁻¹) (le : E ≤ R.hall.E) :
    ∃ (f : A → Pass R.cage.W (LegendreBlock.chart (2 : E)⁻¹).U)
      (_ : ∀ i, BlockFrames R.cage a (f i)) (l : A → LegendreBlock.Lines W.lines a), ∀ i,
      (f i).toHom = (R.holes.common E).toChart (H := R.hall) le i ∧
      (∀ t, (l i).mark t = (f i).lift (W.placement.mark t)) ∧
      (∀ x, (l i).y x = σ (x (q (Y i)))) := by
  obtain ⟨f, frames, eq⟩ := R.simultaneous a le
  let l := fun i => (R.holes.common E).placedLines (π := R.cmPoint) a i
    W.placement (f i) (eq i).2.1 (eq i).2.2
  refine ⟨f, frames, l, fun i => ⟨(eq i).1, fun _ => rfl, fun x => ?_⟩⟩
  change σ (x (R.M.D.toSpread (R.y i))) = _
  rw [R.origin]

/-- The interpolated paths reach the very same marks as the original
routes. These are actual landings, so the CM anchor applies there. -/
theorem route_ends (hc : P.cusp) (ha : P.aux = 1)
    {A' : Type} {label : A' → Unit} {w : ℂ} {m : ℕ} {ε : ℝ}
    (d : (LineData.ofPunctured (B := B) P hc).Paths σ w label)
    (b : PathBoxes d.routes.path d.routes.patches ε (m + 2))
    (r : (d.routes.diagram b).OnCover s z σ)
    (hw : ∀ x : B.Fibre, ∀ t : ↥P.holes, w ≠ σ (x t)) :
    ∃ y₀ : B.Fibre → W.lines.Y, (∀ x, W.lines.co (y₀ x) = (x, w)) ∧
      ∀ x a, let t := liftEnd W.lines (y₀ x) ((d.interpolated b r).γ x a)
        t = liftEnd W.lines (y₀ x) (d.γ x a) ∧ t ∈ W.lines.landing ∧
        (line R.hall.E).H.loc W.scalar.s =
          (line R.hall.E).H.loc (W.scalar.f.lift (W.placement.mark t)) := by
  let U₀ := LineData.ofPunctured (B := B) P hc
  have base (x : B.Fibre) : U₀.basePoint σ w x = w := by
    change σ (x (0 : B.ring)) + w = w
    rw [map_zero, map_zero, zero_add]
  have start (x : B.Fibre) : ∃ t : W.lines.Y, W.lines.co t = (x, w) := by
    have mem : w ∈ (W.lines.U x : Set ℂ) := by rw [W.central hc]; exact hw x
    exact W.lines.exists_over (W.lines.mem_U.mp mem)
  choose y₀ hy using start
  have atBase (x : B.Fibre) : W.lines.co (y₀ x) = (x, U₀.basePoint σ w x) := by
    rw [base, hy]
  refine ⟨y₀, hy, ?_⟩
  intro x a t
  have same : t = liftEnd W.lines (y₀ x) (d.γ x a) :=
    d.liftEnd_interpolated b r W.lines y₀ (W.central hc) atBase x a
  have lands : t ∈ W.lines.landing := by
    rw [same]
    have hb : W.lines.base (y₀ x) = x := congrArg Prod.fst (hy x)
    have hz : W.lines.z (y₀ x) = U₀.basePoint σ w x := congrArg Prod.snd (atBase x)
    have lift : Liftable W.lines (y₀ x) (d.γ x a) := by
      refine ⟨d.cont x a, (d.source x a).trans hz.symm, fun u => ?_⟩
      rw [hb]
      apply W.lines.mem_U.mp
      have mem := d.mem x a u
      rw [← W.central hc] at mem
      exact mem
    simp only [liftEnd, lift, ↓reduceDIte]
    obtain ⟨hΓ, -⟩ := (W.lines.cover.exists_path_lifts (domPath W.lines lift)
      (y₀ x) (domPath_zero W.lines lift)).choose_spec
    have endpt := congrArg (fun p : ↥W.lines.dom => p.val.2) (congrFun hΓ 1)
    change W.lines.z _ = d.γ x a 1 at endpt
    change W.lines.z _ = W.lines.aux _
    rw [W.aux, endpt, d.finish]
    change σ (x P.aux) = 1
    rw [ha, map_one, map_one]
  exact ⟨same, lands, W.scalar.anchor t lands⟩

end CMFibre
end Fibre

section Reading

open PeriodFlags TorusCharts.GenericData LegendreBlock.Sections

variable {F Ω K' J' : Type} [Field F] [CharZero F] [Field Ω] [CharZero Ω]
    [Field K'] [Algebra K' Ω] [CommRing A] {h d r : ℕ} {S : FlagData F h}
    {R : FrameData S d r} {θ : F →+* Ω} {xb : J' → Ω}
    {ρ : A →+* K'} {base : A →+* B.ring}
    {e : B.ring →+* markingField K' (entries R θ xb)}
    {τ : Set (MvPolynomial (ListIndex h d r J' (Index h)) A)}
    (v : TorusCharts.GenericData.Reading ρ (entries R θ xb) base e τ)
    (u : MvPolynomial (ListIndex h d r J' (Index h)) A)
    (hu : generic ρ (entries R θ xb) u ^ 2 = -1)
    (sub : lineTests (cmListed u) 1 ⊆ τ)

/-- The interpolated vertices already list the holes of the enlarged
line. Apply descent on that very cover, with arbitrary polynomial
displacements of the ordinary coordinates. -/
theorem cm_routed [Algebra.IsAlgebraic ℚ k]
    [TopologicalSpace B.Fibre] [DiscreteTopology B.Fibre]
    (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀] (hB : Nonempty B.Fibre)
    (hc : (cmLine v u hu sub).cusp) {A' : Type} [Finite A'] {label : A' → Unit}
    {w : ℂ} {m : ℕ} {ε : ℝ}
    (paths : (LineData.ofPunctured (B := B) (cmLine v u hu sub) hc).Paths σ w label)
    (boxes : PathBoxes paths.routes.path paths.routes.patches ε (m + 2))
    (r₀ : (paths.routes.diagram boxes).OnCover s z σ)
    (h₀ : r₀.w (.inl none) = 0) (Z : Fin h → B.ring[X]) :
    let Y : Fin h → B.ring[X] := fun i =>
      Polynomial.C (LegendreBlock.Sections.coord v i) + Polynomial.X * Z i
    ∃ (T' : Type) (_ : CommRing T') (j : B.ring[X] →+* T') (q' : T' →+* B.ring)
      (N : PuncturedLineData T') (M : BlockModel r₀ j q' (cmLine v u hu sub) N (j ∘ Y))
      (_ : IsDomain T') (hcm : M.HasCMHoles) (_ : M.CMFibre hcm),
      j.Etale ∧ q'.comp j = evalRingHom 0 ∧
      (∀ i, M.M.D.incl (M.y i) = j (Y i)) ∧
      (∀ i, M.M.D.toSpread (M.y i) = LegendreBlock.Sections.coord v i) ∧
      F₀ ≤ M.M.A.F ∧ F₀.map σ.toRatAlgHom ≤ M.hall.E := by
  intro Y
  have hlist : r₀.Listed (cmLine v u hu sub) 0 :=
    LineData.listed_of_punctured (cmLine v u hu sub) hc paths boxes r₀.w h₀
  have he : (RingHom.id B.ring[X]).Etale :=
    RingHom.Etale.of_bijective Function.bijective_id
  have heq (i : Fin h) : evalRingHom (0 : B.ring) (Y i) =
      LegendreBlock.Sections.coord v i := by simp [Y]
  obtain ⟨T', _, j, q', N, M, hT, hj, eq, -, hY, hσ, hf, le, hcm⟩ :=
    cm_of_reading v u hu sub F₀ r₀ hB hlist he (q := evalRingHom 0) rfl Y heq
  obtain ⟨W⟩ := M.exists_cm_fibre hcm
  exact ⟨T', inferInstance, j, q', N, M, hT, hcm, W, hj, eq, hY, hσ, hf, le⟩

end Reading

end TraceCharts.BlockModel
end SectionConjecture.LogBound
end
