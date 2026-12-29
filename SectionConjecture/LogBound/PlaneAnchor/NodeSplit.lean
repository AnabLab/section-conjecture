import SectionConjecture.LogBound.PlaneAnchor.NodeGerm
import SectionConjecture.LogBound.PlaneAnchor.NodeSlope
import SectionConjecture.LogBound.PlaneAnchor.TangentParameter

/-! # The two branch jets in the joined chart

Evaluate the curve equation in the complex local rings of the preimages.
At an attachment the horizontal line provides the other branch.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes

open AlgebraicGeometry Polynomial

variable {K : Type} [Field K] {V : SchFT K} {P Q : V.ratPt} {n : ℕ}
    {J : JoiningSection V P Q n} [Fintype J.ι] {c d : (Fin n → J.ι) → K}
    (hX : (J.L ^ n).Generates (J.axisPair c d))
    (hP : (J.L ^ n).Generates (J.planeTriple c d))
    {D : SchFT ℂ} {σ : K →+* ℂ} (b : SFT.Cart (Sp.map σ) D V)

local instance joinedSlopeFintype : Fintype (J.baseChange b).ι := inferInstanceAs (Fintype J.ι)

private theorem joinedChart_curveBranch [Smooth D.π]
    (T : RowSelection.Tests (J.baseChange b) (σ ∘ c) (σ ∘ d))
    (Vt : RowSelection.Vertical (J.baseChange b) (σ ∘ c) (σ ∘ d))
    {H : K[X][X]} (hH : H.eval₂ (axisAlgebraMap hX) (axisOrdinate hP) = 0)
    (l : Label (J.baseChange_plane_generates c d b hP))
    (hv : Node.VerticalDouble (centered σ (coords (J.baseChange_plane_generates c d b hP) l 0)
      (coords (J.baseChange_plane_generates c d b hP) l 1) (X * H)))
    (p : D.ratPt)
    (hp : (planeMap (J.baseChange_plane_generates c d b hP)).pt p =
      node (J.baseChange_plane_generates c d b hP) l)
    (hd : D.π.rdim p.val.support = 1) (v : D.π.Tangent p.val)
    (hdx : v.raw ((J.baseChange b).movingRatio (σ ∘ c) (σ ∘ d)) ≠ 0) :
    Node.BranchJet (centered σ (coords (J.baseChange_plane_generates c d b hP) l 0)
      (coords (J.baseChange_plane_generates c d b hP) l 1) (X * H))
      (v.raw ((J.baseChange b).ordinate (σ ∘ c)) /
        v.raw ((J.baseChange b).movingRatio (σ ∘ c) (σ ∘ d))) := by
  let g := J.baseChange_plane_generates c d b hP
  let s := coords g l 1
  let z := p.val.support
  let x := parameter g l
  let y := (J.baseChange b).ordinate (σ ∘ c) - D.π.spCoord s
  let φ := (D.π.pt (D.X.ptOs z)).toRingHom
  obtain ⟨hp', ex, ey⟩ := at_value g T Vt l p hp
  have hx : p.val.eval x = 0 := (parameter_zero g l p).mpr ex
  have hy : p.val.eval y = 0 := by
    dsimp only [y]
    rw [map_sub, Scheme.Hom.eval_spCoord, p.property, Sp.toRingHom_pt, RingHom.id_apply,
      sub_eq_zero]
    exact ey
  have hvx : v.raw x = v.raw ((J.baseChange b).movingRatio (σ ∘ c) (σ ∘ d)) :=
    parameter_raw g l p v
  have hvy : v.raw y = v.raw ((J.baseChange b).ordinate (σ ∘ c)) := by
    simp only [y, Scheme.Hom.Tangent.raw_sub, Scheme.Hom.spCoord_def,
      Scheme.Hom.Tangent.raw_base, sub_zero]
  have : IsDomain (D.X.Os z) := D.π.isDomain_os z
  obtain ⟨hnz, hnu, ht⟩ := Node.tangent_parameter p hd v x y hx hy (hvx ▸ hdx)
  refine Node.tangent_test (eval₂RingHom φ (x z)) ?_ ?_ _ hv.linear _ (y z) ?_ ?_
  · simpa only [coe_eval₂RingHom, eval₂_X] using hnz
  · simpa only [coe_eval₂RingHom, eval₂_X] using hnu
  · simpa only [coe_eval₂RingHom, eval₂_X, eval₂_mul, eval₂_C, φ,
      ← Scheme.Hom.spCoord_apply, ← hvx, ← hvy] using ht
  · have hz := (chart_iff b J c z).mpr hp'
    let τ := (D.X.germOs _ z hz).comp (b.hom.app _).hom
    have base : τ.comp (axisAlgebraMap hX) = _ := germ_base hX b z hz
    have ord : τ (axisOrdinate hP) = _ := germ_ordinate hP b z hz
    have he : (X * H).eval₂ (axisAlgebraMap hX) (axisOrdinate hP) = 0 := by
      rw [eval₂_mul, hH, mul_zero]
    rw [centered_eval]
    simp only [x, y, s, parameter, φ, Pi.sub_apply, Scheme.Hom.spCoord_apply, sub_add_cancel]
    erw [← base, ← ord, ← Polynomial.hom_eval₂, he, map_zero]

/-- At each labelled node, the two distinct slopes give branch jets of the joined chart equation.
This is the tangent test in step C2.2 of the plan on issue #2721. -/
theorem joinedChart_splitAt [Smooth V.π]
    (hd : ∀ z, V.π.rdim z = 1)
    (T : RowSelection.Tests (J.baseChange b) (σ ∘ c) (σ ∘ d))
    (Vt : RowSelection.Vertical (J.baseChange b) (σ ∘ c) (σ ∘ d))
    {H : K[X][X]}
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (l : Label (J.baseChange_plane_generates c d b hP))
    (hv : Node.VerticalDouble (centered σ (coords (J.baseChange_plane_generates c d b hP) l 0)
      (coords (J.baseChange_plane_generates c d b hP) l 1) (X * H))) :
    Node.SplitAt (fun z : ℂ × ℂ => (X * H).eval₂ (eval₂RingHom σ z.1) z.2)
      (coords (J.baseChange_plane_generates c d b hP) l 0,
        coords (J.baseChange_plane_generates c d b hP) l 1) := by
  have : Smooth D.π := b.smooth_π
  have hd' (z : D.X) : D.π.rdim z = 1 := (b.rdim_π z).trans (hd _)
  let g := J.baseChange_plane_generates c d b hP
  have hH : H.eval₂ (axisAlgebraMap hX) (axisOrdinate hP) = 0 := (hk H).mpr (dvd_refl _)
  have curve (p : D.ratPt) (hp : (planeMap g).pt p = node g l) (v : D.π.Tangent p.val)
      (hdx : v.raw ((J.baseChange b).movingRatio (σ ∘ c) (σ ∘ d)) ≠ 0) :=
    joinedChart_curveBranch hX hP b T Vt hH l hv p hp (hd' _) v hdx
  refine ⟨centered σ (coords g l 0) (coords g l 1) (X * H), ?_⟩
  rcases l with j | z
  · obtain ⟨v, hdx, hne⟩ := joining_slope g T Vt hd' j
    have hs : Node.BranchJet (centered σ (coords g (.inl j) 0) (coords g (.inl j) 1) (X * H))
        0 := by
      have hy : coords g (.inl j) 1 = 0 := (ordinate_zero_iff g T Vt _).mpr ⟨j, rfl⟩
      have hid : eval₂RingHom (C : ℂ →+* ℂ[X]) X = RingHom.id _ := by
        apply RingHom.ext
        intro t
        exact eval₂_C_X
      have hline := centered_line σ (coords g (.inl j) 0) H
      rw [hid, eval₂_id] at hline
      simpa only [Node.BranchJet, hy, map_zero, zero_mul, hline] using (dvd_zero (X ^ 3 : ℂ[X]))
    exact ⟨0, _, centered_planeEval σ _ _ _, hv, hs, curve j.val rfl v hdx, hne⟩
  · obtain ⟨v, w, hdv, hdw, hne⟩ := double_slopes g T Vt hd' z
    obtain ⟨_, hp, hq⟩ := double_spec g z
    exact ⟨_, _, centered_planeEval σ _ _ _, hv,
      curve (first g z) hp v hdv, curve (second g z) hq w hdw, hne⟩

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes
