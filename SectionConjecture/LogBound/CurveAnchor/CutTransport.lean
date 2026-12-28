import SectionConjecture.LogBound.CurveAnchor.Cut
import SectionConjecture.LogBound.PlaneAnchor.FiniteRoute

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems IteratedPeriods.Etale
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open scoped unitInterval

attribute [local instance] etaleAnFacts

variable [Current] {D U : Hall} {e : Edge D.A U.A} {x y : D.Pt}
    (a : MarkedRay U e x.toRingHom) (b : MarkedRay U e y.toRingHom)

omit [Current] in
/-- Cuts of one ray at continuously varying positive times form a family. -/
private lemma cut_rays {ρ : I → I} (h : Continuous ρ) (hp : ∀ i, 0 < ρ i) :
    e.Family (fun i => (cut a (ρ i) (hp i)).ray) :=
  let k := (h.comp continuous_fst).mul (continuous_snd (X := I))
  ⟨a.runs.cont.comp k, a.runs.arg.comp k.continuousOn (fun _ hi => hi)⟩

/-- The return from the shortened ray follows its tail in the original marking. -/
theorem cut_return (r : I) (hr : 0 < r) :
    ∃ (ρ : C(I, I)) (γ : Path (U.seat (U.loc ((cut a r hr).lift 1)))
        (U.seat (U.loc (a.lift 1)))),
      ρ 0 = r ∧ ρ 1 = 1 ∧ (∀ i, r ≤ ρ i) ∧
      (∀ i, γ i = U.seat (U.loc (a.lift (ρ i)))) ∧
      (cut a r hr).up a (.refl _) = Arch.path (.id _) (.mk γ) := by
  let ρ (i : I) : I := σ (σ r * σ i)
  have h : Continuous ρ :=
    unitInterval.continuous_symm.comp (continuous_const.mul unitInterval.continuous_symm)
  have hρ (i : I) : r ≤ ρ i := unitInterval.le_symm_comm.mpr unitInterval.mul_le_left
  have hp (i : I) : 0 < ρ i := hr.trans_le (hρ i)
  have h0 : ρ 0 = r := by simp [ρ]
  have h1 : ρ 1 = 1 := by simp [ρ]
  let q : Path ((cut a r hr).lift 1) (a.lift 1) :=
    ⟨⟨fun i => a.lift (ρ i * 1),
      a.cont.comp_continuous (h.mul continuous_const) (fun i => mul_pos (hp i) zero_lt_one)⟩,
      by simp [h0, cut], by simp [h1]⟩
  have t := e.up_hall_sail (cut a r hr).runs a.runs (.refl x) (q.map U.loc.continuous)
    (fun i => (cut a (ρ i) (hp i)).ray)
    (by simp [cut, h0]) (by simp [cut, h1])
    (fun i => (cut a (ρ i) (hp i)).runs) (cut_rays a h hp)
  erw [D.sail_refl] at t
  refine ⟨⟨ρ, h⟩, (q.map U.loc.continuous).map U.seat.continuous, h0, h1, hρ,
    fun i => congrArg (fun j => U.seat (U.loc (a.lift j))) (mul_one (ρ i)), ?_⟩
  unfold MarkedRay.up
  erw [t]
  exact (Arch.path_map U.seat (ContinuousMap.id _) ⟦q.map U.loc.continuous⟧).symm

/-- Transport a finite class along the shortened edge and return at the far end,
or return at the near end and then use the original edge. -/
theorem transport_cuts {A : Cell (SchFT U.A)} (h : LisseCohomology A)
    (r s : I) (hr : 0 < r) (hs : 0 < s) (q : D.Route x y)
    (l : A.Leg (U.port (U.loc ((cut a r hr).lift 1))))
    (m : A.Leg (U.port (U.loc ((cut b s hs).lift 1))))
    (l' : A.Leg (U.port (U.loc (a.lift 1))))
    (m' : A.Leg (U.port (U.loc (b.lift 1))))
    (N : ℕ) [NeZero N] (i : ℤ) (z : l.cell.Het (ZMod N) i) :
    h.transportHet N i l' m' (a.up b q)
        (h.transportHet N i l l' ((cut a r hr).up a (.refl _)) z) =
      h.transportHet N i m m' ((cut b s hs).up b (.refl _))
        (h.transportHet N i l m ((cut a r hr).up (cut b s hs) q) z) := by
  have j := e.up_trans (cut a r hr).runs a.runs b.runs (.refl _) q
  have k := e.up_trans (cut a r hr).runs (cut b s hs).runs b.runs q (.refl _)
  erw [Site.FPath.refl_trans] at j
  erw [Site.FPath.trans_refl] at k
  refine (h.transportHet_trans_apply N i l l' m' _ _ z).symm.trans ?_
  refine Eq.trans ?_ (h.transportHet_trans_apply N i l m m' _ _ z)
  exact congrArg (fun g => h.transportHet N i l m' g z) (j.symm.trans k)

end SectionConjecture.LogBound.CurveAnchor
