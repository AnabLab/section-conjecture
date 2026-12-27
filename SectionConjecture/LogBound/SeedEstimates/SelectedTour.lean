import SectionConjecture.LogBound.TorusCharts.ApproximateVertices
import SectionConjecture.LogBound.SeedEstimates.TourDiagram

/-!
# One regular table of lifted detector excursions

Trmark 163–186 and trcal 238–258. Interpolate inside the single open
condition on all marked lifts, keeping the three prescribed functions.
Every column retains the specified integral reading. The walk order is
chosen once, before any level, embedding or choice of frame.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open SAV OAI.NumberTheory.Transcendence
open Vertical AV MvPolynomial TorusCharts Metric PeriodBounds HodgeBounds

variable {k : Type} [Field k] {G : AbVar k} {g N : ℕ} {U₀ : Universal G g}
    {U : ScalarOpen U₀.family} {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} {I Q : Type} [Fintype I] [DecidableEq I]
    (b : Option Bool → H.ring) (hole : Q → H.ring) (q₀ : Q)
    (sep : ∀ x : H.Fibre, ∀ e q, e ≠ none ∨ q ≠ q₀ → x (b e) ≠ x (hole q))
    (σ : k →+* ℂ) {O : OriginChart G} (r₀ : U₀.family.Normalized O)
    {ι : Type} (z₀ : ι → O.R)
    {T : H.Fibre → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {B : ∀ j, MarkedBlock (P j) I}
    {y : ∀ j, (P j).Y} (a : ∀ j, PathDesign (B j).gen (y j))

/-- One table on the spread, including its actual clock and positions. -/
structure SelectedTour where
  m : ℕ
  t : Fin (m + 2 + 1) → unitInterval
  first : t 0 = 0
  last : t (Fin.last _) = 1
  mono : Monotone t
  δ : ℝ
  pos : 0 < δ
  R : (diagram b hole q₀ sep (fun j => sample (a j) t) pos).OnCover r₀ z₀ σ
  start : ∀ j : H.Fibre, (P j).z (y j) = σ (j (b (some false)))
  fixed : ∀ e, R.w (.inl e) = b e
  sings : ∀ j, (routes (a j) m).Sings (fun p => σ (j (R.w (.inr p)))) (y j)
  n : ℕ
  order : ExcursionOrder (fun _ : I => m + 2) n

/-- All positions use the same table, including repeated visits and
columns with the same landing point. No common lift is omitted. -/
theorem select_using [Nonempty I] (eligible : H.ring → Prop)
    (pick : ∀ (m : ℕ) (v : H.Fibre → Places I m → ℂ) {δ : ℝ} (hδ : 0 < δ),
      ∃ R : (diagram b hole q₀ sep v hδ).OnCover r₀ z₀ σ,
        (∀ e, R.w (.inl e) = b e) ∧ ∀ p, eligible (R.w (.inr p)))
    (start : ∀ j : H.Fibre, (P j).z (y j) = σ (j (b (some false))))
    (aux : ∀ j : H.Fibre, (P j).aux ((P j).base (y j)) = σ (j (b (some true)))) :
    ∃ u : SelectedTour b hole q₀ sep σ r₀ z₀ (B := B) a, ∀ p, eligible (u.R.w (.inr p)) := by
  classical
  let : Finite H.Fibre := CentreFibre.finite H.chart.centre H.ring
  let := Fintype.ofFinite H.Fibre
  obtain ⟨m, t, first, last, mono, good⟩ := simultaneous a
  obtain ⟨δ, hδ, close⟩ := Metric.mem_nhds_iff.mp good
  let v := fun j => sample (a j) t
  obtain ⟨R, fixed, allowed⟩ := pick m v hδ
  obtain ⟨o⟩ := ExcursionOrder.exists_order (fun _ : I => m + 2) (fun _ => by omega)
  refine ⟨⟨m, t, first, last, mono, δ, hδ, R, start, fixed, ?_, _, o⟩, allowed⟩
  let f (j : H.Fibre) (e) := σ (j (R.w e))
  let g := fun j : H.Fibre => f j ∘ Sum.inr
  have near : g ∈ ball v δ :=
    (dist_pi_lt_iff hδ).mpr fun j =>
      (dist_pi_lt_iff hδ).mpr fun p => near_sample b hole q₀ sep v hδ R j p
  refine fun j => close near j ?_
  intro i
  have left : f j origin = (P j).z (y j) := by rw [start]; unfold f origin; rw [fixed]
  have right : f j tip = (P j).aux ((P j).base (y j)) := by rw [aux]; unfold f tip; rw [fixed]
  rw [← left, ← right]
  intro h
  change Stop.read (f j ∘ Sum.inr) _ _ _ ≠ Stop.read (f j ∘ Sum.inr) _ _ _
  rw [← read_label, ← read_label]
  exact edge_ne b hole q₀ sep v hδ R j i h

theorem select_tour [Finite Q] [Nonempty I] [CharZero k] [IsAlgClosed k]
    (hz : Algebra.adjoin k (Set.range z₀) = ⊤)
    (start : ∀ j : H.Fibre, (P j).z (y j) = σ (j (b (some false))))
    (aux : ∀ j : H.Fibre, (P j).aux ((P j).base (y j)) = σ (j (b (some true)))) :
    Nonempty (SelectedTour b hole q₀ sep σ r₀ z₀ (B := B) a) := by
  classical
  let := Fintype.ofFinite Q
  obtain ⟨u, _⟩ := select_using b hole q₀ sep σ r₀ z₀ (B := B) a (fun _ => True)
    (by
      intro m v δ hδ
      let D := diagram b hole q₀ sep v hδ
      obtain ⟨R, _, hf, _⟩ := D.translate_fixed σ r₀ z₀ hz (fixedVertex b) (fun _ _ _ => rfl)
      exact ⟨R, fun e => hf _ (by change Sum.inl e ∉ Set.range Sum.inr; simp), fun _ => trivial⟩)
    start aux
  exact ⟨u⟩

/-- When the marked blocks themselves are given, their spanning
property supplies the full-rank designs on all the prescribed lifts. -/
theorem select_spanning [Finite Q] [Nonempty I] [CharZero k] [IsAlgClosed k]
    (blocks : ∀ j, MarkedBlock (P j) I) (punctured : ∀ j, (P j).Punctured)
    (hz : Algebra.adjoin k (Set.range z₀) = ⊤)
    (start : ∀ j : H.Fibre, (P j).z (y j) = σ (j (b (some false))))
    (aux : ∀ j : H.Fibre, (P j).aux ((P j).base (y j)) = σ (j (b (some true)))) :
    ∃ paths : ∀ j, PathDesign (blocks j).gen (y j),
      Nonempty (SelectedTour b hole q₀ sep σ r₀ z₀ (B := blocks) paths) := by
  let paths := fun j =>
    (ShearRoutes.exists_design ((blocks j).spans.every (punctured j) (y j))).some
  exact ⟨paths, select_tour b hole q₀ sep σ r₀ z₀ (B := blocks) paths hz start aux⟩


/-- After choosing the rational model, the path vertices can still
be required to come from it. Keep the precise original functions at
the fixed vertices and use density only for the other positions. -/
theorem select_inside [Finite Q] [Nonempty I] [CharZero k] [IsAlgClosed k]
    (hz : Algebra.adjoin k (Set.range z₀) = ⊤)
    (start : ∀ j : H.Fibre, (P j).z (y j) = σ (j (b (some false))))
    (aux : ∀ j : H.Fibre, (P j).aux ((P j).base (y j)) = σ (j (b (some true))))
    (C : Subring H.ring)
    (dense : DenseRange (fun w : C => fun x : H.Fibre => σ (x w.val)))
    (fixed : ∀ e, b e ∈ C) :
    ∃ u : SelectedTour b hole q₀ sep σ r₀ z₀ (B := B) a, ∀ j, u.R.w j ∈ C := by
  classical
  let := Fintype.ofFinite Q
  have pick (m : ℕ) (v : H.Fibre → Places I m → ℂ) {δ : ℝ} (hδ : 0 < δ) :
      ∃ R : (diagram b hole q₀ sep v hδ).OnCover r₀ z₀ σ,
        (∀ e, R.w (.inl e) = b e) ∧ ∀ p, R.w (.inr p) ∈ C := by
    let D := diagram b hole q₀ sep v hδ
    obtain ⟨R, hf, hi⟩ := D.translate_available σ (fixedVertex b) (fun _ _ _ => rfl) C dense
      r₀ z₀ hz
    exact ⟨R, fun e => hf _ (by change Sum.inl e ∉ Set.range Sum.inr; simp),
      fun p => hi _ ⟨p, rfl⟩⟩
  obtain ⟨u, hu⟩ := select_using b hole q₀ sep σ r₀ z₀ (B := B) a (· ∈ C) pick start aux
  refine ⟨u, ?_⟩
  rintro (e | p)
  · rw [u.fixed]
    exact fixed e
  · exact hu p

open OAI.AlgebraicGeometry.ZilberPink Transport MarkedCharts TraceCharts Filter Topology
open scoped UpperHalfPlane

variable {b hole q₀ sep σ r₀ z₀ a} {S : Bottom} {W : Coords S}
    (u : SelectedTour b hole q₀ sep σ r₀ z₀ (B := B) a)
    (M : OverSpread S W u.R)
    (loc : ∀ j, T j → S.A →+* ℂ) (V : ∀ j, Set (T j))
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (π : X → Y) (y₀ : Y) (p : H.Fibre → X) (t : ∀ j, X × ℂ → T j)
    (N₀ : H.Fibre → Set (X × ℂ)) (read : X × ℂ → S.A →+* ℂ)

local notation "base₀" => (fun j => MarkedLines.base (P j) (y j))

/-- On this very cover one tube suffices for the issued order over
every lift. Both the position map and the middle vertices are fixed. -/
theorem SelectedTour.at_feet
    (horigin : M.centre origin = S.c + 1) (haux : M.centre tip = S.C.aux)
    (hcusp : S.c ∈ S.C.holes)
    (s : ∀ j, HyperbolicMarking (P j) (base₀ j))
    (central : ∀ j : H.Fibre, loc j (base₀ j) = (σ.comp j.toRingHom).comp M.toSpread)
    (cont : ∀ j h, Continuous (fun w => loc j w h))
    (mem : ∀ j, V j ∈ 𝓝 (base₀ j))
    (line : ∀ j, ∀ᶠ w in 𝓝 (base₀ j),
      (P j).aux w = loc j w S.C.aux ∧
      (∀ z : ℂ, z ∈ (P j).U w ↔ ∀ h ∈ S.C.holes, z ≠ loc j w h))
    (hπ : IsProperMap π) (hov : ∀ j, π (p j) = y₀) (cover : π ⁻¹' {y₀} ⊆ Set.range p)
    (near : ∀ j, N₀ j ∈ 𝓝 (p j, 0))
    (ht : ∀ j, Tendsto (t j) (𝓝 (p j, 0)) (𝓝 (base₀ j)))
    (hread : ∀ j, ∀ᶠ q in 𝓝 (p j, 0), loc j (t j q) = read q) :
    ∃ (Ddet : ℕ) (D₀ r ε : ℝ) (U₁ : Set Y), 0 ≤ D₀ ∧ 0 < r ∧ 0 < ε ∧ U₁ ∈ 𝓝 y₀ ∧
      ∀ (q : X × ℂ), π q.1 ∈ U₁ → ‖q.2‖ < ε →
        AtFoot (B := B) (Z := fun _ => Places I u.m) (fun j => routes (a j) u.m)
          (fun _ => u.order) loc V t N₀ (M.centre ∘ word u.order) u.order.pos
          (fun _ => M.centre ∘ Sum.inr) Ddet D₀ r q (read q) := by
  let : Finite H.Fibre := CentreFibre.finite H.chart.centre H.ring
  have start (j) : (P j).z (y j) = loc j (base₀ j) S.c + 1 := by
    rw [← map_one (loc j (base₀ j)), ← map_add, ← horigin, central]
    rw [RingHom.comp_apply, M.centre_eq, origin, u.fixed]
    exact u.start j
  exact reserve (B := B) (Z := fun _ => Places I u.m) (fun j => routes (a j) u.m)
    id (fun _ => Sum.inr) y (fun _ => u.order) loc V π y₀ p t N₀ read
    M (word u.order) u.order.pos origin tip u.sings (fun _ => rfl)
    horigin haux (word_middle u.order (B := B) a) hcusp s start
    central cont mem line hπ hov cover near ht hread

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
