import SectionConjecture.LogBound.JointPlan.Centres.Readings

/-!
# Comparing full products on the retained measured grid

A common representative comparison gives an infinitesimal distance
at the actual transferred indices. Pull this back along the stage filter
and select one violating marking per index to obtain uniformity.
The marking sets can grow with the index.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.ProbeReadings

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice Filter Topology
open Active Active.Stage Realization MeasuredFlags
open scoped Alphabet

section Measured

variable [M : World] [Arith M] [BandRules M] {B : Wire} {a : ★ Arena}

/-- A comparison on one measured grid. The two points use the same
identification of arenas and represent the very same object. -/
def Together (ρ : ★ ℝ) (x y : B.Register a) : Prop :=
  ∃ (a' : ★ Arena) (e : a = a') (t : Temp) (b : RegisterModel ρ a' t) (X : b.Obj B),
    b.Rep (cast (congrArg (fun d => B.Register d) e) x) X ∧
      b.Rep (cast (congrArg (fun d => B.Register d) e) y) X

theorem Together.near {ρ : ★ ℝ} {x y : B.Register a} (h : Together ρ x y) :
    Grid.Near ρ x y := by
  obtain ⟨_, e, _, _, _, hx, hy⟩ := h
  have hn := hx.near hy
  rw [Grid.Near, rd_cast e] at hn
  exact hn

end Measured

theorem sample_normalized (f : ℕ → ℝ) (u : ℕ → ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, Active.Stage.sample (fun j => f j / √(Real.log (u j))) i =
      Active.Stage.sample f i / sSqrt (sLog (Active.value u i)) := by
  eventually M =>
  intro i
  unfold Active.Stage.sample Active.value sSqrt sLog
  transfer +merge
  rfl

variable {V : Flags.Survey} {sch : V.Schedule} {u v : ℕ → ℕ} {c : ℕ}
  {U : Ultrafilter (Active.Stage u v c)} {L : Ultrafilter ℕ}
  (hU : Tendsto Active.Stage.world U.toFilter World.good) (he : indices hU = L.toFilter)
  (Q : GridInputs.Input sch) {A : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, Alphabet (A i)]

include he in
/-- The error vanishes at the scale of the readings. No a priori
bound on the ordinary distances is needed. -/
theorem tendsto_of_together
    (x y : ∀ i, (Q.engine i).arena (DigitWindows.PairedData.ofW (A i)).X)
    (same : ∀ᶠ q in U.toFilter, let : World := q.world
      Together (sLog (Active.value u q.i)) (Q.pointAt x q.i) (Q.pointAt y q.i)) :
    Tendsto (fun i => dist (x i) (y i) / (ScaleCap.width * √(Real.log (u i))))
      L.toFilter (𝓝 0) := by
  let f (i : ℕ) := dist (x i) (y i)
  let g (i : ℕ) := f i / √(Real.log (u i))
  have tiny : ∀ᶠ q in U.toFilter, let : World := q.world
      Tiny (Active.Stage.sample g q.i) := by
    filter_upwards [same, hU.eventually (rd_pointAt Q x y),
      hU.eventually (sample_normalized f u)] with q hq hr hn
    let : World := q.world
    have h := hq.near
    rw [Grid.Near, hr q.i] at h
    change Tiny (Active.Stage.sample (fun j => f j / √(Real.log (u j))) q.i)
    rw [hn q.i]
    exact h
  have lim : Tendsto g L.toFilter (𝓝 0) := by
    rw [← he, limit_iff hU]
    exact ⟨tiny.mono fun q h => let : World := q.world; h.limited,
      tendsto_const_nhds.congr' (tiny.mono fun q h => let : World := q.world; h.st_zero.symm)⟩
  have h := lim.div_const ScaleCap.width
  rw [zero_div] at h
  exact h.congr fun i => by simp only [g, f, div_div, mul_comm]

/-- A single varying choice of a bad marking contradicts convergence
for every sequence of choices on the large set. No bound on the
number or weight of the markings enters here. -/
theorem uniform_of_all {Ω : ℕ → Type} [∀ i, Nonempty (Ω i)]
    (good : ∀ i, Set (Ω i)) (d : ∀ i, Ω i → ℝ)
    (vanish : ∀ z : ∀ i, Ω i, (∀ᶠ i in L.toFilter, z i ∈ good i) →
      Tendsto (fun i => d i (z i)) L.toFilter (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L.toFilter, ∀ a ∈ good i, d i a ≤ ε := by
  classical
  by_contra h
  have fail : ∀ᶠ i in L.toFilter, ∃ a ∈ good i, ε < d i a := by
    filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi
    push Not at hi
    exact hi
  obtain ⟨s, hs, hz⟩ := fail.exists_mem
  choose! z h₁ h₂ using hz
  have large := eventually_mem_set.mpr hs
  obtain ⟨i, hi, hi'⟩ := (large.and
    ((vanish z (large.mono h₁)).eventually (gt_mem_nhds hε))).exists
  exact (h₂ i hi).not_ge hi'.le

include he in
/-- The shared measured representative controls the full band,
uniformly over the lifts and markings that are compared. -/
theorem uniform_of_together {Ω : ℕ → Type} [∀ i, Nonempty (Ω i)]
    (good : ∀ i, Set (Ω i))
    (x y : ∀ i, Ω i → (Q.engine i).arena (DigitWindows.PairedData.ofW (A i)).X)
    (same : ∀ z : ∀ i, Ω i, (∀ᶠ i in L.toFilter, z i ∈ good i) →
      ∀ᶠ q in U.toFilter, let : World := q.world
        Together (sLog (Active.value u q.i)) (Q.pointAt (fun i => x i (z i)) q.i)
          (Q.pointAt (fun i => y i (z i)) q.i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L.toFilter, ∀ a ∈ good i,
      dist (x i a) (y i a) / (ScaleCap.width * √(Real.log (u i))) ≤ ε :=
  uniform_of_all good _ (fun z hz => tendsto_of_together hU he Q _ _ (same z hz)) hε

end

end SectionConjecture.LogBound.JointPlan.ProbeReadings
