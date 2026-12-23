import SectionConjecture.LogBound.ScheduleFields.Holes

/-!
# Meromorphic transport at the chosen two lifts

[M, lines 8021–8047], [A, C.29 and H.9] and Appendix A.
Apply the pinned estimate with exact location and thermal
data. Any subsequent numerical implication preserves both
the active and the passive variants of the estimate.
-/

namespace SectionConjecture.LogBound.ScheduleFields

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds Vec SurfaceMetric LimitStates Schanuel.MovingFlags
open Filter Topology
open scoped UpperHalfPlane
open Flags RetainedTests Variation

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable [Digit] {w : Survey} {r : w.Schedule} {N d : ℕ}

open HodgeBounds HodgeBounds.Lift Amplitude
open Schanuel ShiftedLattice
local instance : Rebate := Rebate.holds

open Schanuel.Presentation Schanuel.Circuit
namespace Frame.Budget.Location

variable {F : Frame r N} {a c C D M : ℝ} {i : ℕ} (v : Location F d a c i)

/-- Specialize the pinned meromorphic transport bound to the
trivializing cover and actual order of a dyadic replica.
The coefficient and the hole exponent precede the amplitude. -/
theorem tally (pay : Refund C D M) (hc : c ≤ C)
    (hl : ‖(v.variation.p v.x : ℂ)‖ ≤ C) (hr : ‖(v.variation.p v.y : ℂ)‖ ≤ C)
    (hd : C + 1 ≤ D) (cof : (v.variation.U : Set ℂ)ᶜ.Finite)
    (hF : (F.Z.fuel i).b.t = (F.Z.fuel i).b.step)
    {j n t : ℕ} (ht : 0 < t) (small : (t : ℝ) ≤ C)
    {X : Safe (F.Z.fuel i).C.mood} {ρ : Labels X v.cover.r}
    {A : Bridge X (beats (F.Z.fuel i) (dyadic j) n)}
    (h : Written (F.Z.fuel i).C.mood X v.cover.r (v.cover.r.q v.x) (v.cover.r.q v.y)
      (fun k => beats (F.Z.fuel i) (dyadic j) n k) t ρ A) :
    Tallied v.cover.r (v.cover.r.q v.x) (v.cover.r.q v.y)
      (-D * F.Z.K.height i) ρ A
      (Receipt M (F.Z.K.height i) (dyadic j) n
        (reach (F.Z.fuel i) n (beats (F.Z.fuel i) (dyadic j) n))) := by
  have hf : Lift.Scale (F.Z.fuel i) := ⟨F.one i, hF⟩
  have he : 0 < dyadic j := by unfold dyadic; positivity
  obtain ⟨ed, tw⟩ := v.coords hc hl hr hd
  exact pay.pay hf he (Rebate.beats_tuned hf he n) cof ed tw ht small h

end Frame.Budget.Location


omit [Digit] in
/-- A numeric implication on the costs is valid also with
an arbitrary passive register in the experiment. -/
theorem pass {G : ThermalInput} {Ω : TopologicalSpace.Opens ℂ}
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
    {q : Roof p} {x y : q.T} {l : ℝ} {X : Safe G.C.mood} {ρ : Labels X q}
    {d : G.ι → ℕ+} {A : Bridge X d} {f g : ℝ → ℝ → Prop}
    (t : Tallied q x y l ρ A f) (h : ∀ {ℓ J}, f ℓ J → g ℓ J) : Tallied q x y l ρ A g := by
  refine ⟨t.easy, ?_, ?_⟩
  · intro Y _ _ _ _ loc host a b ha hb f₀ g₀ hf hg
    exact h (t.bound host ha hb hf hg)
  · intro Z Y _ _ _ _ loc host a b ha hb f₀ g₀ hf hg
    exact h (t.aid host ha hb hf hg)

/-- Energy test at a fixed index and replica. This uses the
actual modified energy divided by the degree of its cover. -/
def Test (x : Holes.FieldEnergy) (k η : ℝ) (n : ℕ) (J : ℝ) : Prop :=
  J / 2 ^ n ≤ x.modified / x.degree + η ^ 2 * (k * Real.log k) / 2

omit [Digit] in
/-- If normalized realized fees converge to the actual value,
this test holds at every sufficiently large replica. -/
theorem ready {x : Holes.FieldEnergy} {k η : ℝ} (hk : 1 < k) (hη : 0 < η)
    {J : ℕ → ℝ} (h : Tendsto (fun n => J n / 2 ^ n) atTop (𝓝 (x.modified / x.degree))) :
    ∀ᶠ n in atTop, Test x k η n (J n) := by
  have hk' := zero_lt_one.trans hk
  have hr := Real.log_pos hk
  exact h.eventually (ge_mem_nhds (lt_add_of_pos_right _ (by positivity)))

end
end SectionConjecture.LogBound.ScheduleFields
