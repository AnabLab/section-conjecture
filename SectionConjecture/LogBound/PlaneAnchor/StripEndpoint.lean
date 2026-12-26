import SectionConjecture.LogBound.PlaneAnchor.StripInertia
import SectionConjecture.LogBound.CurveAnchor.Ray

/-!
# The period and inertia corrections on one ray

At a fixed base position in the strip, compare the ray lift with the
transported marking and then use the change on the connected patch. The
same matrix corrects the periods and conjugates the inertia operation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Filter Set Matrix CurveAnchor
open scoped Topology unitInterval Matrix.Norms.Elementwise

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 H n}
    {X : Type*} [TopologicalSpace X] {x : X} {w : X → ℂ} {S : MarkedStrip V x w}
    {m : (I × I) × I → H.Mark} {W : Set (I × I)}

local notation "ι" => GeneralLinearGroup.map (n := n) (algebraMap ℚ ℚ_[2])

/-- An actual projected turning strip at a ray furnishes both the period
identity and the inverse inertia identity for the plane factor. -/
theorem Patch.inertia [Current] {D U : Hall} {e : Edge D.A U.A} {s : D.Pt}
    (P : S.Patch m W) (hw : IsConnected W) (hm : ContinuousOn m (W ×ˢ univ))
    (overlap : ConstantChanges V) (hp : Continuous (fun a => (V.P a).val))
    (a : MarkedRay U e s.toRingHom) (f : Pass U H) (k : I)
    (near : ∀ᶠ r in 𝓝[>] (0 : I), (k, r) ∈ W)
    (hy : Tendsto (fun r => P.y ((k, r), 0)) (𝓝[>] (0 : I)) (𝓝 x))
    (path : ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r,
      Follows H (f.sendLift _ _ ((cut a r hr).up (cut (turned a) r hr) (.refl _)))
        (fun i => m ((k, r), i))) :
    ∃ B T : GL n ℚ, T.val = 1 + S.N ∧
      ι B * (V.toArithmeticSystem.pull f).tr _ _ a.inertia = ι T⁻¹ * ι B ∧
      ∀ᶠ r in 𝓝[>] (0 : I),
        let y := P.y ((k, r), 0)
        let z := P.z ((k, r), 0)
        (∃ d, V.shift (f.lift (a.lift r)) (S.mark y z) d = B) ∧
        B.val.map (algebraMap ℚ ℂ) * (V.P (f.lift (a.lift r))).val =
          (1 + z • S.N.map (algebraMap ℚ ℂ)) * S.U y := by
  obtain ⟨C, hc⟩ := P.change hw (hp.comp_continuousOn hm) overlap
  let u (r : I) := m ((k, r), 0)
  have cu : ∀ᶠ r in 𝓝[>] (0 : I), ContinuousAt u r := by
    obtain ⟨δ, hδ, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (zero_lt_one : (0 : I) < 1)).mp near
    have ct : ContinuousOn u (Ioo 0 δ) :=
      hm.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
        (fun _ hr => ⟨h hr, mem_univ _⟩)
    filter_upwards [Ioo_mem_nhdsGT (show 0 < δ from hδ)] with r hr
    exact ct.continuousAt (isOpen_Ioo.mem_nhds hr)
  have ca : ∀ᶠ r in 𝓝[>] (0 : I), ContinuousAt (fun j => f.lift (a.lift j)) r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact f.lift.continuous.continuousAt.comp (a.cont.continuousAt (isOpen_Ioi.mem_nhds hr))
  have loc : ∀ᶠ r in 𝓝[>] (0 : I), H.loc (f.lift (a.lift r)) = H.loc (u r) := by
    filter_upwards [path, self_mem_nhdsWithin] with r hp' hr
    obtain ⟨_, p, _, he⟩ := hp' hr
    simpa only [cut, mul_one] using p.source.symm.trans (he 0)
  obtain ⟨A, ha⟩ := final_shift V.toArithmeticSystem _ _ ca cu loc
  let z (r : I) := P.z ((k, r), 0)
  have hq : ∀ᶠ r in 𝓝[>] (0 : I), Puiseux.q (z r) = w (P.y ((k, r), 0)) :=
    near.mono fun r hr => P.time _ ⟨hr, mem_univ _⟩
  have hb : ∀ᶠ r in 𝓝[>] (0 : I), ∃ d,
      V.shift (f.lift (a.lift r)) (S.mark (P.y ((k, r), 0)) (z r)) d = C * A := by
    filter_upwards [near, ha] with r hr h
    obtain ⟨d, hd⟩ := h
    obtain ⟨g, hg⟩ := (hc _ hr).1
    refine ⟨d.trans g, ?_⟩
    rw [V.shift_trans _ _ _ d g, hd, hg]
  obtain ⟨T, ht, inertia⟩ := S.ray_inertia a f hy hq (fun r i => m ((k, r), i))
    (C * A) C hb (near.mono fun r hr => hc _ hr) path
  exact ⟨C * A, T, ht, inertia, hb.and ((S.corrected hy hq _ _ hb).mono fun _ h => h.1)⟩

end SectionConjecture.LogBound.PlaneAnchor.MarkedStrip
