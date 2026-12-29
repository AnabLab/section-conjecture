import SectionConjecture.LogBound.PlaneAnchor.SittingRadii
import SectionConjecture.LogBound.PlaneAnchor.ExteriorLegs
import SectionConjecture.LogBound.PlaneAnchor.CutTraces
import SectionConjecture.LogBound.PlaneAnchor.GraphReturns

/-!
# Radial and exterior pieces of a projected return

In the construction of the adapted basis in trperiod, Lemma `lem:gen`,
shrink the branch disks before joining their rims. Use the prescribed
clock in both directions. On the normalized curve avoid the hyperplane
at infinity along the radii and the exterior path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Analytic Filter Topology Necks
open scoped unitInterval

variable {D X Y O : Type} [TopologicalSpace D] [Plots D] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace O] {S F : Set D}
    {b : S → ℂ → D} {r : ℝ}

/-- Paths at a common radius in all the prescribed branch parameters. -/
structure RadiusArcs (b : S → ℂ → D) (F : Set D) (r : ℝ) where
  radius : ∀ i : S, Path i.val (b i r)
  out : ∀ i, Curves.Sits (radius i)
  back : ∀ i, Curves.Sits (radius i).symm
  clock : ∀ i (t : I), radius i t = b i (r * (Clock.param (t : ℝ) : ℂ)) ∧
    (radius i).symm t = b i (r * (Clock.param (1 - (t : ℝ)) : ℂ))
  avoids : ∀ i t, radius i t ∉ F
  ext : ∀ i j, Path (b i r) (b j r)
  smooth : ∀ i j, Curves.Sits (ext i j)
  outside : ∀ i j t, ext i j t ∉ F ∧ ∀ k, ext i j t ∉ b k '' Metric.ball 0 r

/-- The forbidden set may be empty, as on the joining line. -/
theorem radius_arcs [T2Space D] [PathConnectedSpace D] [Finite S] (dim : PureDim D 1)
    (center : ∀ i : S, b i 0 = i.val) (germ : ∀ i, HolIsoAt (b i) 0)
    (hf : F.Finite) (disj : Disjoint S F) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Nonempty (RadiusArcs b F r) := by
  have good : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i : S, b i z ∉ F := by
    refine eventually_all.mpr fun i => (germ i).holAt.continuousAt.eventually_mem
      (hf.isClosed.isOpen_compl.mem_nhds ?_)
    rw [center]
    exact Set.disjoint_left.mp disj i.property
  obtain ⟨R, hR, hmem⟩ := Metric.nhds_basis_closedBall.mem_iff.mp good
  filter_upwards [sitting_radii b center germ, exterior_legs dim b center germ hf disj,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r rad ex hr hr'
  choose path h₁ h₂ h₃ using rad
  choose leg sm side using ex
  refine ⟨⟨path, h₁, h₂, h₃, ?_, leg, sm, side⟩⟩
  intro i t
  rw [(h₃ i t).1]
  apply hmem
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (show 0 < r from hr).le, Real.norm_of_nonneg (Clock.mem _).1]
  exact (mul_le_of_le_one_right (show 0 < r from hr).le (Clock.mem _).2).trans
    (show r < R from hr').le

namespace RadiusArcs

variable (A : RadiusArcs b F r) {f : C(Y, X)} {k : C(D, X)} {s t : Y}

include A in
/-- Read the part going from the waist to the upper rim. -/
def outgoing (i : S) (p : Path s t)
    (eq : ∀ u, f (p u) = k (b i (r * (Clock.param (u : ℝ) : ℂ)))) :
    AffineArc f k F p i.val (b i r) :=
  ⟨⟨A.radius i, fun u => (eq u).trans (congrArg k (A.clock i u).1.symm)⟩, A.out i, A.avoids i⟩

include A in
/-- Read the part going from the lower rim to the waist. -/
def incoming (i : S) (p : Path s t)
    (eq : ∀ u, f (p u) = k (b i (r * (Clock.param (1 - (u : ℝ)) : ℂ)))) :
    AffineArc f k F p (b i r) i.val :=
  ⟨⟨(A.radius i).symm, fun u => (eq u).trans (congrArg k (A.clock i u).2.symm)⟩,
    A.back i, fun _ => A.avoids i _⟩

include A in
/-- Lift the chosen exterior path to a leg and retain its projected reading. -/
theorem exterior {W : Set D} (c : C(↥W, O)) (near : C(O, Y))
    (outside : ∀ x, (∀ i, x ∉ b i '' Metric.ball 0 r) → x ∈ W)
    (pinch : ∀ z : W, f (near (c z)) = k z.val) (i j : S)
    (first : ∀ z : W, z.val = b i r → near (c z) = s)
    (last : ∀ z : W, z.val = b j r → near (c z) = t) :
    ∃ p : Leg near c s t, Nonempty (AffineArc f k F p.path (b i r) (b j r)) := by
  let a : C(I, ↥W) := ⟨fun u => ⟨A.ext i j u, outside _ (A.outside i j u).2⟩,
    (A.ext i j).continuous.subtype_mk _⟩
  let p : Leg near c s t := ⟨a, first (a 0) (A.ext i j).source, last (a 1) (A.ext i j).target⟩
  exact ⟨p, ⟨⟨⟨A.ext i j, fun u => pinch (a u)⟩, A.smooth i j, fun u => (A.outside i j u).1⟩⟩⟩

end RadiusArcs
end SectionConjecture.LogBound.PlaneAnchor.Smoothing
