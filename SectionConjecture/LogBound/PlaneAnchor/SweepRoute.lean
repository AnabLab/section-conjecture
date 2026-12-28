import SectionConjecture.LogBound.PlaneAnchor.ChooseEdgeChart
import SectionConjecture.LogBound.PlaneAnchor.LocalSail
import SectionConjecture.LogBound.PlaneAnchor.PathFace
import SectionConjecture.LogBound.PlaneAnchor.SectionSquare

/-!
# Finite comparison from radial data at each mark

Choose an affine étale representative of one class. The section for
conjugation uses the first point. For short paths it uses the algebra
of continuous functions on the interval. The two radial sweeps are
independent, and the punctured route joins the prescribed endpoints.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry CategoryTheory Filter
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems IteratedPeriods.Etale
open Smoothing CollapseTower CurveAnchor
open scoped unitInterval Topology

/-- It suffices to sweep each mark back to all its sufficiently short cuts. -/
theorem sweep_route [Current] [ArtinKit] {S J : Hall} {F : Edge S.A J.A}
    {M : SchFT F.A} {Z : SchFT S.A} {V : SchFT J.A} [IsProper M.π]
    (a : SFT.Cart (Sp.map F.base) Z M) (b : SFT.Cart (Sp.map F.loc) V M)
    (q : Sp F.A ⟶ Sp ℚ) [IsSFT q]
    (d : ∀ s : S.Mark, MarkedRay J F (S.eval s))
    (hZ : LisseCohomology (Cell.single Z)) (hV : CompatibleCohomology (Cell.single V))
    (l : ∀ s, (Cell.single Z).Leg (S.port (S.loc s)))
    (m : ∀ s, (Cell.single V).Leg (J.port (J.loc ((d s).lift 1))))
    (c : ∀ s, C(V.pt (J.seat (J.loc ((d s).lift 1))), Z.pt (S.seat (S.loc s))))
    (H : ∀ s, ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r,
      Nonempty (RadialSweep a b (cut (d s) r hr) r (d s) (c s)))
    (n : ℕ) (s t : S.Mark) (r : S.Route (S.loc s) (S.loc t))
    (x : (l s).cell.Het (ZMod (2 ^ n)) 1) :
    hV.transportHet (2 ^ n) 1 (m s) (m t) ((d s).up (d t) r)
        (level (l s) (m s) (c s) 1 (2 ^ n) x) =
      level (l t) (m t) (c t) 1 (2 ^ n) (hZ.transportHet (2 ^ n) 1 (l s) (l t) r x) := by
  let g := fun i => level (l i) (m i) (c i) 1 (2 ^ n)
  refine finite_route d hZ hV.toLisseCohomology l m (2 ^ n) (fun i => g i) ?_ ?_ s t r x
  · intro i j τ hj v
    obtain ⟨B, iB, f, hf, u, hu, z, hz⟩ := first_value a (l i) v
    obtain ⟨C⟩ := choose_edge_chart F f (S.eval i) u hu
    let e := τ.toAlgHom.toRingHom
    have h : e.comp (S.eval i) = S.eval j := RingHom.ext hj
    refine section_square a b (d i) (d j) q hZ hV (l i) (l j) (m i) (m j)
      (c i) (c j) (H i) (H j) C.atOrigin (τ₀ := .id ℂ) (τ := e) C.face
      (C.conjugate e h) (via e rfl) _ (C.send_via e h) n z v (hz _ _ ?_)
    exact (C.atOrigin.faceLift_fac (.id ℂ) C.face).trans (congrArg Sp.map C.point)
  · let A := fun i j => hZ.transportHet (2 ^ n) 1 (l i) (l j)
    let D := fun i j r => hV.transportHet (2 ^ n) 1 (m i) (m j) ((d i).up (d j) r)
    refine local_sail S _ _ (fun i j p => (A i j p).toEquiv)
      (fun i j p => (D i j p).toEquiv) ?_ ?_ ?_ ?_ (fun i => g i) ?_
    · intro i v
      simp [A]
    · intro i v
      have ht : (d i).up (d i) (.refl _) = .refl _ := F.up_refl (d i).runs
      refine Eq.trans (congrArg
        (fun q => hV.transportHet (2 ^ n) 1 (m i) (m i) q v) ht) ?_
      rw [hV.toLisseCohomology.transportHet_refl]
      rfl
    · intro i j k r p v
      exact hZ.transportHet_trans_apply (2 ^ n) 1 (l i) (l j) (l k) r p v
    · intro i j k r p v
      have ht : (d i).up (d k) (r.trans p) =
          ((d i).up (d j) r).trans ((d j).up (d k) p) :=
        F.up_trans (d i).runs (d j).runs (d k).runs r p
      exact (congrArg (fun q => hV.transportHet (2 ^ n) 1 (m i) (m k) q v) ht).trans
        (hV.toLisseCohomology.transportHet_trans_apply (2 ^ n) 1 (m i) (m j) (m k)
          ((d i).up (d j) r) ((d j).up (d k) p) v)
    · intro i v
      obtain ⟨B, iB, f, hf, u, hu, z, hz⟩ := first_value a (l i) v
      obtain ⟨C⟩ := choose_edge_chart F f (S.eval i) u hu
      obtain ⟨U, hU, lift⟩ := path_face F.base C.square.ambient (S.eval i) C.edge.base
        (by rw [← C.square.onFace, C.face])
      refine ⟨Tangent.forget S ⁻¹' U, (Tangent.forget S).continuous.continuousAt hU, ?_⟩
      intro j p hp
      obtain ⟨w, v', a₀, a₁, h₀, h₁, route, hv, ha, hq⟩ :=
        lift (S.eval j) (p.map (Tangent.forget S).continuous)
          (by rintro _ ⟨t, rfl⟩; exact hp ⟨t, rfl⟩)
      let G := C.along w v' hv
      refine section_square a b (d i) (d j) q hZ hV (l i) (l j) (m i) (m j)
        (c i) (c j) (H i) (H j) G (τ₀ := a₀) (τ := a₁) h₀ h₁ route (S.sail ⟦p⟧)
        (hq.trans (sail_forget S p)) n z v (hz _ _ ?_)
      refine (G.faceLift_fac a₀ h₀).trans (congrArg Sp.map ?_)
      change a₀.comp (v'.comp C.i) = u
      rw [← RingHom.comp_assoc, ha, C.point]

end SectionConjecture.LogBound.PlaneAnchor.Transport
