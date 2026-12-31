import SectionConjecture.LogBound.TorusCharts.PolygonBoxes
import SectionConjecture.LogBound.TorusCharts.LiftSegment

/-!
# Transport along interpolated auxiliary paths

In trmark 163–186 the intermediate vertices may move independently, but the
chosen auxiliary sections must still generate after this perturbation. Read
the new polygon at the lift corresponding to the original point of the fibre.
The comparison with the old path takes place in the punctured line at the
working parameter, including at the two fixed endpoints.
-/

set_option autoImplicit false
noncomputable section

open SAV OAI.NumberTheory.Transcendence
namespace SectionConjecture.LogBound.TorusCharts.Centre.LineData.Paths

open Vertical AV PeriodBounds.HodgeBounds PathBoxes Metric

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L] {B : Centre U N K L}
  {Q J A : Type} [Finite Q] {D : B.LineData Q J} {σ : k →+* ℂ}
  {c : ℂ} {target : A → J} {m : ℕ} {ε : ℝ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}
  (d : D.Paths σ c target) (b : PathBoxes d.routes.path d.routes.patches ε (m + 2))
  (R : (d.routes.diagram b).OnCover s z σ)

/-- The regular interior vertices on the translated cover, indexed by the
original point of the fibre. The endpoints are read at the working parameter. -/
def vertices (x : B.Fibre) (a : A) : Fin (m + 2 + 1) → ℂ :=
  d.routes.polygon b R ((R.P.fibreEquiv B.ring).symm x) a

private theorem first_vertex (x : B.Fibre) (a : A) :
    d.vertices b R x a 0 = D.basePoint σ c x := by
  rw [vertices, Routes.polygon_source, Equiv.apply_symm_apply]
  rfl

private theorem last_vertex (x : B.Fibre) (a : A) :
    d.vertices b R x a (Fin.last _) = σ (x (D.aux (target a))) := by
  rw [vertices, Routes.polygon_target, Equiv.apply_symm_apply]
  rfl

/-- At each time the old path, read with a suitable clock, can be joined
to the interpolated polygon by a segment avoiding all the holes. -/
theorem segment_in_line (x : B.Fibre) (a : A) :
    ∃ θ : C(unitInterval, unitInterval), θ 0 = 0 ∧ θ 1 = 1 ∧
      ∀ u, segment ℝ (d.γ x a (θ u)) (brokenLine (d.vertices b R x a) u) ⊆ D.line σ x := by
  have hv (j) : d.vertices b R x a j ∈ b.region x a j := by
    have h := d.routes.polygon_mem b R ((R.P.fibreEquiv B.ring).symm x) a j
    rw [Equiv.apply_symm_apply] at h
    exact h
  obtain ⟨θ, e₀, e₁, ht⟩ := b.segment_in_patch x a hv
  refine ⟨θ, e₀, e₁, fun u => ?_⟩
  obtain ⟨W, ⟨p, r, rfl, hW⟩, h⟩ := ht u
  exact h.trans (ball_subset_closedBall.trans hW)

/-- Interpolation gives another system of paths to the very same sections,
on the same punctured lines. -/
def interpolated : D.Paths σ c target where
  γ x a := brokenLine (d.vertices b R x a)
  cont x a := (brokenLine _).continuous
  source x a := (brokenLine _).source.trans (d.first_vertex b R x a)
  finish x a := (brokenLine _).target.trans (d.last_vertex b R x a)
  mem x a u := by
    obtain ⟨θ, -, -, ht⟩ := d.segment_in_line b R x a
    exact ht u (right_mem_segment ℝ _ _)

variable [TopologicalSpace B.Fibre] (P : MarkedLines B.Fibre)
    (y₀ : B.Fibre → P.Y) (hU : ∀ x, (P.U x : Set ℂ) = D.line σ x)
    (hy : ∀ x, P.co (y₀ x) = (x, D.basePoint σ c x))

include hU hy in
/-- Each interpolated path lifts to the very same marked endpoint as
the original path, starting at its assigned marking. -/
theorem liftEnd_interpolated (x : B.Fibre) (a : A) :
    liftEnd P (y₀ x) ((d.interpolated b R).γ x a) = liftEnd P (y₀ x) (d.γ x a) := by
  have hb : P.base (y₀ x) = x := congrArg Prod.fst (hy x)
  have hz : P.z (y₀ x) = D.basePoint σ c x := congrArg Prod.snd (hy x)
  have line {p : ℂ} (hp : p ∈ D.line σ x) : (P.base (y₀ x), p) ∈ P.dom := by
    rw [hb]
    rw [← hU x] at hp
    exact P.mem_U.mp hp
  have h : Liftable P (y₀ x) (d.γ x a) :=
    ⟨d.cont x a, (d.source x a).trans hz.symm, fun t => line (d.mem x a t)⟩
  obtain ⟨θ, h₀, h₁, ht⟩ := d.segment_in_line b R x a
  let e := d.interpolated b R
  exact (liftEnd_eq_of_segment P h (e.cont x a)
    ((e.source x a).trans (d.source x a).symm)
    ((e.finish x a).trans (d.finish x a).symm)
    θ h₀ h₁ (fun u _ hu => line (ht u hu))).2

variable {I : Type} [Fintype I] (gen : Bell P I)
    {label : Fin (Fintype.card I) × gen.Name → J}
    (p : D.Paths σ c label) (boxes : PathBoxes p.routes.path p.routes.patches ε (m + 2))
    (r : (p.routes.diagram boxes).OnCover s z σ)

include hU hy in
/-- The transported generators at every lift are unchanged. In particular
the original finite-index subgroup in (R4) works after interpolation. -/
theorem generates_interpolated (hg : Generates (noteTransport P gen y₀) p.γ) :
    Generates (noteTransport P gen y₀) (p.interpolated boxes r).γ := by
  intro x
  have eq : (fun a => noteTransport P gen y₀ x a ((p.interpolated boxes r).γ x a)) =
      (fun a => noteTransport P gen y₀ x a (p.γ x a)) := by
    funext a
    exact congrArg (gen.note a.2) (p.liftEnd_interpolated boxes r P y₀ hU hy x a)
  rw [eq]
  exact hg x

end SectionConjecture.LogBound.TorusCharts.Centre.LineData.Paths
