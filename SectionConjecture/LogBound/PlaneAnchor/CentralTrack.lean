import SectionConjecture.LogBound.PlaneAnchor.AnalyticPencil
import SectionConjecture.LogBound.PlaneAnchor.IncidencePlane
import SectionConjecture.LogBound.PlaneAnchor.PlacedCylinder
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.Betti.Path

/-!
# From the affine central track to the complete curve

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. The central
equation gives a point of the original plane family at every point
of the affine fibre, including at a node. Pulling back cochains
along this map carries the comparison to the complete curve.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory PlaneEquation PlaneTest
open OAI.NumberTheory.Transcendence Analytic Betti PeriodBounds MarkedSystems

/-- Equality of readings on affine loops transfers to their images
for every rational class, also when their basepoints differ. -/
theorem central_loopValue {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (k : C(X, Y)) {x y : X} (q : Path x x) (u : Path y y)
    (h : ∀ c : (cochain ℚ X).E 1, (cochain ℚ X).Cycle c → pathEval q c = pathEval u c)
    (w : cohom ℚ Y 1) :
    loopValue (q.map k.continuous) w = loopValue (u.map k.continuous) w := by
  obtain ⟨c, hc, rfl⟩ := Cx.cl_surj w
  rw [loopValue_cl _ hc, loopValue_cl _ hc, ← pathEval_pull, ← pathEval_pull]
  exact h _ (hc.map (pull ℚ k))

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)
    {B : Type} [Fintype B] [DecidableEq B] [DecidableEq S.o] [DecidableEq S.a]
    (e : Rows S B ≃ FrameLabels d) (s : J.Mark) (b : Terms d → J.A) (p : ℂ)

local notation "Z₀" => r.I.Z.pt (J.seat (J.loc s))
local notation "F₀" => (analyticPencil (fun _ : ℂ => J.eval s) (r.p.ψ ∘ W.a) b)
local notation "A₀" => (F₀).fibre (p, 0, 0)

set_option maxHeartbeats 400000 in
/-- The affine track has a unique continuous placement in the
complete central fibre with the given plane coordinates. -/
theorem central_track :
    ∃! k : C(A₀, Z₀), ∀ z, PSpace.Rep ((r.face e).view s (k z))
      ![z.val.2, 1, z.val.1] := by
  let v : A₀ → Fin 3 → ℂ := fun z => ![z.val.2, 1, z.val.1]
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_snd.comp continuous_subtype_val
    · exact continuous_const
    · exact continuous_fst.comp continuous_subtype_val
  have point (z : A₀) : ∃ y, PSpace.Rep ((r.face e).view s y) (v z) := by
    refine r.exists_planeView (J.loc s) (v := v z)
      (PSpace.unimod_of_isUnit (i := 1) isUnit_one) ?_
    exact ((F₀).equation_face p 0 z.val).symm.trans z.property
  choose k hk using point
  let q := (r.z.comp (SFT.Cart.ofIso W.m)).cast (Category.comp_id _)
  have : IsProper r.I.Z.π := MorphismProperty.of_isPullback (P := @IsProper) q.pb
    (inferInstanceAs (IsProper (model W.a).π))
  have : CompactSpace (Z₀) := r.I.Z.π.compactSpace_an (J.seat (J.loc s))
  have emb : Topology.IsEmbedding ((r.face e).view s) :=
    ((r.planeView (J.loc s)).continuous.isClosedEmbedding
      (r.planeView_injective (J.loc s))).isEmbedding
  have cont : Continuous k := by
    apply emb.isInducing.continuous_iff.mpr
    rw [show (r.face e).view s ∘ k = CP.proj ∘ v from
      funext fun z => (CP.proj_of_rep (hk z)).symm]
    exact continuous_iff_continuousAt.mpr fun z =>
      (CP.regAt_proj (k := .hol) (CP.rep_iff_proj.mp (hk z)).1).continuousAt.comp
        (f := v) (x := z) hv.continuousAt
  refine ⟨⟨k, cont⟩, hk, fun l hl => ContinuousMap.ext fun z => ?_⟩
  exact emb.injective ((hl z).unique (hk z))

/-- Normalization of the middle coordinate determines the affine
point too, even at either attachment to the joining line. -/
theorem central_track_injective (k : C(A₀, Z₀))
    (hk : ∀ z, PSpace.Rep ((r.face e).view s (k z)) ![z.val.2, 1, z.val.1]) :
    Function.Injective k := by
  intro x y h
  have cross := ((hk x).eq_iff_cross (hk y)).mp (congrArg ((r.face e).view s) h)
  exact Subtype.ext (Prod.ext (by simpa using cross 2 1) (by simpa using cross 0 1))

/-- A comparison with the original projective return needs only its
pointwise representatives. The affine loop may start at a new vertex. -/
theorem central_loopValue_of_rep (k : C(A₀, Z₀))
    (hk : ∀ z, PSpace.Rep ((r.face e).view s (k z)) ![z.val.2, 1, z.val.1])
    {x y : A₀} (q : Path x x) (u : Path y y) {z : Z₀} (δ : Path z z)
    (hδ : ∀ t, PSpace.Rep ((r.face e).view s (δ t)) ![(u t).val.2, 1, (u t).val.1])
    (h : ∀ c : (cochain ℚ A₀).E 1, (cochain ℚ A₀).Cycle c → pathEval q c = pathEval u c)
    (w : cohom ℚ Z₀ 1) :
    loopValue (q.map k.continuous) w = loopValue δ w := by
  have eq (t) : (u.map k.continuous) t = δ t :=
    r.planeView_injective (J.loc s) ((hk (u t)).unique (hδ t))
  rw [central_loopValue k q u h]
  obtain ⟨c, hc, rfl⟩ := Cx.cl_surj w
  rw [loopValue_cl _ hc, loopValue_cl _ hc, pathEval_congr eq]

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
