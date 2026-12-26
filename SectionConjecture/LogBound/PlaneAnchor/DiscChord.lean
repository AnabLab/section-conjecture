import SectionConjecture.LogBound.PlaneAnchor.DiscFamily
import SectionConjecture.LogBound.PlaneAnchor.DiscTransport

/-!
# A chord with prescribed endpoints in the affine fibre

The projected segment simultaneously supplies a path with fixed endpoints,
the velocity for the affine chart formula and the primitive differences of
all columns. The transported path only enters the comparison on a patch.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Set Metric Topology Filter
open scoped unitInterval

/-- The projection coordinate on the straight piece. -/
def segmentCoord (a b : ℂ) (t : ℝ) : ℂ := a + (t : ℂ) * (b-a)

theorem segmentCoord_mem {a b c : ℂ} {r : ℝ} (ha : a ∈ ball c r) (hb : b ∈ ball c r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : segmentCoord a b t ∈ ball c r := by
  simpa only [segmentCoord, AffineMap.lineMap_apply_module', Complex.real_smul, add_comm] using
    (convex_ball c r).segment_subset ha hb (lineMap_mem_segment ℝ a b ht)

theorem segmentCoord_deriv (a b : ℂ) (t : ℝ) : HasDerivAt (segmentCoord a b) (b-a) t := by
  unfold segmentCoord
  simpa using (((hasDerivAt_id t).ofReal_comp.mul_const (b-a)).const_add a)

namespace LocalDisc

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {F : B × ℂ × ℂ → ℂ} {p s : B} {z : ℂ × ℂ} {k : ℂ × ℂ →L[ℂ] ℂ}
  {D : LocalDisc F p z k} {J : Type} {A : J → B × ℂ × ℂ → ℂ} {w : B → ℂ}

namespace Window

variable (W : D.Window) {x y : {t : ℂ × ℂ // F (s,t) = 0}} (hs : s ∈ W.U)
    (hx : x.val ∈ W.domain) (hy : y.val ∈ W.domain)

/-- Connect the prescribed affine endpoints by the unique branch
in the chosen disc. -/
def chord : Path x y where
  toFun t := W.lift hs ⟨segmentCoord (k x.val) (k y.val) t,
    segmentCoord_mem hx.2 hy.2 t.property⟩
  continuous_toFun := (W.lift hs).continuous.comp (by
    apply Continuous.subtype_mk
    unfold segmentCoord
    fun_prop)
  source' := by
    apply Subtype.ext
    change D.xy (s,segmentCoord (k x.val) (k y.val) 0) = x.val
    simpa [segmentCoord] using W.unique s hs _ hx.1 x.property
  target' := by
    apply Subtype.ext
    change D.xy (s,segmentCoord (k x.val) (k y.val) 1) = y.val
    simpa [segmentCoord] using W.unique s hs _ hy.1 y.property

theorem chord_val (t : I) :
    (W.chord hs hx hy t).val = D.xy (s,segmentCoord (k x.val) (k y.val) t) := rfl

theorem chord_mem (t : I) : (W.chord hs hx hy t).val ∈ W.domain :=
  W.maps hs (segmentCoord_mem hx.2 hy.2 t.property)

include W hs hx hy in
theorem chord_regular (t : I) :
    D.Regular (s,segmentCoord (k x.val) (k y.val) t) :=
  W.regular s hs _ (segmentCoord_mem hx.2 hy.2 t.property)

end Window

/-- Read the chord from its two moving affine endpoints on every column. -/
theorem Family.chord (H : D.Family A w) (W : D.Window) (h : W.r ≤ H.r)
    {a b : B → ℂ × ℂ} (ha : AnalyticAt ℂ a p) (hb : AnalyticAt ℂ b p)
    (ha₀ : a p ∈ W.domain) (hb₀ : b p ∈ W.domain) (j : J) :
    Expansion p w (fun y _ t => D.density (A j) (y,segmentCoord (k (a y)) (k (b y)) t) *
        (k (b y) - k (a y)))
      (fun y => primitive (k z) (D.density (A j)) (y,k (b y)) -
        primitive (k z) (D.density (A j)) (y,k (a y))) 0 :=
  H.arc j (k ∘ a) (k ∘ b) ((k.analyticAt _).comp ha) ((k.analyticAt _).comp hb)
    (ball_subset_ball h ha₀.2) (ball_subset_ball h hb₀.2)

end LocalDisc

end SectionConjecture.LogBound.PlaneAnchor.Arc
