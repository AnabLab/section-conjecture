import SectionConjecture.LogBound.PriceChange.CalendarGate
import SectionConjecture.LogBound.PriceChange.PlayedPath

/-!
# Measured scalar paths

Use the full flags at the middle vertices, as in trcal 449–475 and
pojunction 154–201. A pair of adjacent codes can present the same
vertex by different matrices. The entrywise error at the disk scale
disappears on measurement. The capped representative, play and endpoint
markings can then be shared before forming either ordered product.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence
open Schanuel Presentation Circuit CAT MovingFlags Growth
open PeriodBounds HodgeBounds HodgeBounds.DiagramBounds RecoveryOrders Matrix
open ShiftedLattice Leakage
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames
open ScalarSteps PriceBounds
open scoped Alphabet Topology

attribute [local instance] binaryDigit registerAlphabet

variable {n : ℕ} {s : Shape} {b : ℕ} {A : Schanuel.StateSpace}

/-- Record the target of the first edge, then the source of each edge.
The order agrees with `stepVertex`. -/
def pathVertices {X : Type*} (x : Fin (n + 1) → Bool → X) : Fin (n + 2) → X :=
  Fin.cons (α := fun _ => X) (x 0 true) (fun l => x l false)

/-- Matching the two readings of each intermediate vertex recovers both
ends of every edge, including the endpoints of a one-step path. -/
theorem pathVertices_step {X : Type*} {x : Fin (n + 1) → Bool → X}
    (join : ∀ l : Fin n, x l.castSucc false = x l.succ true)
    (l : Fin (n + 1)) (a : Bool) : pathVertices x (stepVertex l a) = x l a := by
  cases a
  · exact Fin.cons_succ ..
  · refine Fin.cases ?_ (fun j => ?_) l
    · exact Fin.cons_zero ..
    · exact (show pathVertices x j.castSucc.succ = x j.castSucc false from
        Fin.cons_succ ..).trans (join j)

/-- Compare both products for any one system of plays on the vertices.
The price and both sets of endpoint markings are chosen only after
passing to a common replica. -/
def PaidCalendarPath (k ε M : ℝ) (w : Fin (n + 1) → s.Code)
    (i : Fin (n + 1) → s.Q) (u : Fin (n + 2) → s.Q → ℂ)
    (x : Fin (n + 2) → A (ComplexDigits b s.Wire)) : Prop :=
  ∀ [OriginalSpaceLaws] (g : GateScale k) [g.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws g.fuel.C)] [(binaryArena A).Fold]
    (p : g.fuel.SynchronizedShift (binaryArena A)),
    ∀ {J : ℝ}, 0 ≤ J → 1 + J ≤ M →
    ∀ v : Fin (n + 2) → ℕ → s.Q → ℂ, (∀ a, Tendsto (v a) g.pod.W.thermalScale.U (𝓝 (u a))) →
    (∀ l, ∀ᶠ j in g.pod.W.thermalScale.U, EqOutside (i l) (v l.succ j) (v l.castSucc j)) →
    ∀ y : Fin (n + 2) → ∀ c : Visor.Window p, Dome g.fuel.C g.fuel.Bin
      (g.fuel.page c.n (ComplexDigits b s.Wire)),
    (∀ a, p.season.Plays (thaw p.G J (x a)) (y a)) →
    ∀ {P : ℕ} (orders : SharedOrders k P) (μ : AbsoluteValue ℂ ℝ), (∀ z, μ z = ‖z‖) →
    ∀ᶠ c : Visor.Window p in p.season.L,
      ScalarPathPayment g ε w i ComplexDigits.dual v orders μ c.n (fun a => y a c)

/-- Sum the error budget in source signal units. The same choice of play
at each intermediate vertex works for its two incident edges. -/
theorem paid_path_of_steps {k ε M : ℝ} {w : Fin (n + 1) → s.Code}
    {i : Fin (n + 1) → s.Q} {u : Fin (n + 2) → s.Q → ℂ}
    {x : Fin (n + 2) → A (ComplexDigits b s.Wire)}
    (steps : ∀ l, PaidCalendarStep k (ε / ((n + 1 : ℕ) : ℝ)) M (w l) (i l)
      (u ∘ stepVertex l) (x ∘ stepVertex l)) :
    PaidCalendarPath k ε M w i u x := by
  intro _ g _ _ _ p J hJ hM v drift fixed y hy P orders μ hμ
  have step (l : Fin (n + 1)) := steps l g p hJ hM (v ∘ stepVertex l)
    (fun a => drift (stepVertex l a)) (fun a b => (fixed l).mono fun j hj =>
      (step_agree_iff (u := fun t => v t j) (l := l)).mpr hj a b)
    (y ∘ stepVertex l) (fun a => hy _) orders μ hμ
  filter_upwards [eventually_all.mpr step] with c hc
  exact scalar_path_of_payments g ε w i ComplexDigits.dual v orders μ c.n (fun a => y a c) hc

/-- The measured flags of the scalar path, in the order of `stepVertex`.
Each representative depends on the full flag at the chosen vertex,
independently of prices, markings and replica. -/
def calendarVertices [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
    {K S : LogScale B.U} {N R : ℕ} {η : ℝ} (F : Measurement B K S N R η) (E : ℕ)
    (c : ι → Fin (n + 1) → s.Code) (u : ι → Fin (n + 2) → s.Q → ℂ) (i : ι) :=
  pathVertices (n := n) fun l a =>
    calendarFlag F E (fun j => c j l) (fun j => u j (stepVertex l a)) i

/-- The measured choices satisfy the unit cap on the binary arena, also
at the two outside vertices needed for the target comparison. -/
theorem calendarVertices_caps [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
    {K S : LogScale B.U} {N R : ℕ} {η : ℝ} (F : Measurement B K S N R η) (E : ℕ)
    (c : ι → Fin (n + 1) → s.Code) (u : ι → Fin (n + 2) → s.Q → ℂ) (i : ι)
    (t : Fin (n + 2)) :
    Arena.Caps (A := binaryArena (B.arena i)) 0 1 (calendarVertices F E c u i t) := by
  apply binary_caps
  refine Fin.cases ?_ (fun j => ?_) t
  · rw [calendarVertices, pathVertices, Fin.cons_zero]
    exact calendarPoint_caps _ _
  · rw [calendarVertices, pathVertices, Fin.cons_succ]
    exact calendarPoint_caps _ _

/-- On the given synchronized shift, one play per vertex suffices for
all choices of paired orders. Use the original shift on its own arena. -/
theorem PaidCalendarPath.on_shift [OriginalSpaceLaws] {k ε M J : ℝ}
    (g : GateScale k) [g.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws g.fuel.C)]
    {A : Arena} [A.Fold] (p : g.fuel.SynchronizedShift A)
    {w : Fin (n + 1) → s.Code} {i : Fin (n + 1) → s.Q} {u : Fin (n + 2) → s.Q → ℂ}
    {x : Fin (n + 2) → A (ComplexDigits b s.Wire)}
    (path : PaidCalendarPath (A := binaryState A) k ε M w i u x)
    (hJ : 0 ≤ J) (hM : 1 + J ≤ M) :
    ∃ y : Fin (n + 2) → ∀ c : Visor.Window p, Dome g.fuel.C g.fuel.Bin
        (g.fuel.page c.n (ComplexDigits b s.Wire)),
      (∀ a, p.season.Plays (thaw p.G J (x a)) (y a)) ∧
      ∀ v : Fin (n + 2) → ℕ → s.Q → ℂ, (∀ a, Tendsto (v a) g.pod.W.thermalScale.U (𝓝 (u a))) →
      (∀ l, ∀ᶠ j in g.pod.W.thermalScale.U, EqOutside (i l) (v l.succ j) (v l.castSucc j)) →
      ∀ {P : ℕ} (orders : SharedOrders k P) (μ : AbsoluteValue ℂ ℝ), (∀ z, μ z = ‖z‖) →
      ∀ᶠ c : Visor.Window p in p.season.L,
        ScalarPathPayment g ε w i ComplexDigits.dual v orders μ c.n (fun a => y a c) := by
  let y (a : Fin (n + 2)) (c : Visor.Window p) := c.act (thaw p.G J (x a))
  have hy (a) : p.season.Plays (thaw p.G J (x a)) (y a) := p.season.plays_act _
  exact ⟨y, hy, fun v drift fixed => path g p hJ hM v drift fixed y hy⟩

/-- Codes meeting at a full flag give the same chosen representative
when the junction error decays faster than every exponential in the
base height. The graded bounds still use the height of the disks. -/
theorem calendar_junction [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
    {K S : LogScale B.U} {N R E : ℕ} {η ρ : ℝ} (F : Measurement B K S N R η)
    (hρ : 0 < ρ) (hk : ∀ i, 0 < K.height i) (room : 10 * E + 10 * s.R ≤ N)
    {c d : ι → s.Code} {u : ι → s.Q → ℂ}
    (hx : ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) E (s.flag (c i) (u i)))
    (hy : ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) E (s.flag (d i) (u i)))
    {H : ι → ℝ} (grow : Tendsto (fun i => H i / K.height i) B.U atTop)
    (close : ∀ᶠ i in B.U, s.Close (H i) (s.flag (c i) (u i)) (s.flag (d i) (u i))) :
    calendarFlag F E c u = calendarFlag F E d u := by
  have eq := calendar_relabel_of_rate F hρ hk room hx hy (fun _ => 1) grow
    (by simpa only [map_one, one_mul] using close)
  simp only [map_one] at eq
  exact congrArg calendarPoint (eq.trans (LimitState.relabel_refl _)).symm

/-- Retain the single-step estimate at the same measurement exponent.
After the walk, extra shutter steps must still measure the shared endpoint
with this exponent. The disk height is common to all these steps. -/
def CalendarControl (s : Shape) (C E : ℕ) (ε : ℝ) : Prop :=
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
      {K S : LogScale B.U} {N R : ℕ} {η M L : ℝ} (F : Measurement B K S N R η),
      MatrixModels.Fits B K N R → 10 * E + 10 * s.R ≤ N → 0 ≤ M →
      ∀ (c : ι → s.Code) (j : ι → s.Q) (u : ι → Bool → s.Q → ℂ),
      (∀ᶠ i in B.U, s.CodeBounds (c i) (K.height i ^ C)) →
      (∀ᶠ i in B.U, ∀ t q, ‖u i t q‖ ≤ L * K.height i ^ 4) →
      (∀ᶠ i in B.U, ∀ t, ∀ d ∈ s.support (c i), ‖spin (dot d (u i t))‖ ≤ 1 / 2) →
      (∀ᶠ i in B.U, ∀ a b, EqOutside (j i) (u i a) (u i b)) →
      ∀ᶠ i in B.U, PaidCalendarStep (K.height i) ε M (c i) (j i) (u i)
        (fun a => calendarFlag F E c (fun i => u i a) i) ∧
        ∀ a, s.GradedGLBounds (2 * ρ * K.height i ^ 9) E (s.flag (c i) (u i a))

/-- Individual step estimates on a shared family of vertices. Keeping these
estimates allows further steps to be attached before summing the errors. -/
def CalendarSteps (k δ M : ℝ) (w : Fin (n + 1) → s.Code)
    (i : Fin (n + 1) → s.Q) (u : Fin (n + 2) → s.Q → ℂ)
    (x : Fin (n + 2) → A (ComplexDigits b s.Wire)) : Prop :=
  ∀ l, PaidCalendarStep k δ M (w l) (i l) (u ∘ stepVertex l) (x ∘ stepVertex l)

/-- Scalar transport through a fixed number of measured steps (trcal
449–475 and pojunction 154–201). It suffices to compare the full flags
at the interior vertices with any negative log error growing faster
than the height. Codes, coordinates and endpoints can change with the index.
Both products have total error at most `ε` times the source signal. -/
theorem calendar_path_of_rate (s : Shape) (C n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ E : ℕ, CalendarControl s C E (ε / ((n + 1 : ℕ) : ℝ)) ∧
      ∀ [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
      {K S : LogScale B.U} {N R : ℕ} {η M L : ℝ} (F : Measurement B K S N R η),
      MatrixModels.Fits B K N R → 10 * E + 10 * s.R ≤ N → 0 ≤ M →
      ∀ (c : ι → Fin (n + 1) → s.Code) (j : ι → Fin (n + 1) → s.Q)
        (u : ι → Fin (n + 2) → s.Q → ℂ),
      (∀ᶠ i in B.U, ∀ l, s.CodeBounds (c i l) (K.height i ^ C)) →
      (∀ᶠ i in B.U, ∀ t q, ‖u i t q‖ ≤ L * K.height i ^ 4) →
      (∀ᶠ i in B.U, ∀ l a, ∀ d ∈ s.support (c i l),
        ‖spin (dot d (u i (stepVertex l a)))‖ ≤ 1 / 2) →
      (∀ᶠ i in B.U, ∀ l, EqOutside (j i l) (u i l.succ) (u i l.castSucc)) →
      ∀ {H : ι → ℝ}, Tendsto (fun i => H i / K.height i) B.U atTop →
      (∀ᶠ i in B.U, ∀ l : Fin n, s.Close (H i)
        (s.flag (c i l.castSucc) (u i l.castSucc.succ))
        (s.flag (c i l.succ) (u i l.succ.castSucc))) →
      ∀ᶠ i in B.U, CalendarSteps (K.height i) (ε / ((n + 1 : ℕ) : ℝ)) M
        (c i) (j i) (u i)
        (calendarVertices F E c u i) := by
  obtain ⟨ρ, E, hr, step⟩ :=
    calendar_gate_bounds s C (show 0 < ε / ((n + 1 : ℕ) : ℝ) by positivity)
  refine ⟨E, ⟨ρ, hr, step⟩, ?_⟩
  intro _ ι B K S N R η M L F fit room hm c j u code size letters off H grow close
  have work (l : Fin (n + 1)) := step F fit room hm (fun i => c i l) (fun i => j i l)
    (fun i => u i ∘ stepVertex l) (code.mono fun _ h => h l)
    (size.mono fun _ h a => h (stepVertex l a)) (letters.mono fun _ h => h l)
    (off.mono fun i h => (step_agree_iff (u := u i) (l := l)).mpr (h l))
  let x (l : Fin (n + 1)) (a : Bool) :=
    calendarFlag F E (fun i => c i l) (fun i => u i (stepVertex l a))
  have join (l : Fin n) : x l.castSucc false = x l.succ true := by
    have pos (i) := zero_lt_two.trans_le (fit.two_le i)
    exact calendar_junction F hr pos room
      (c := fun i => c i l.castSucc) (d := fun i => c i l.succ)
      (u := fun i => u i l.castSucc.succ)
      ((work l.castSucc).mono fun _ h => h.2 false)
      ((work l.succ).mono fun _ h => h.2 true)
      grow (close.mono fun _ h => h l)
  filter_upwards [eventually_all.mpr work] with i hi
  intro l
  have eq : calendarVertices F E c u i ∘ stepVertex l = fun a => x l a i := by
    funext a
    exact pathVertices_step (x := fun l a => x l a i) (fun t => congrFun (join t) i) l a
  rw [eq]
  intro _ g
  exact (hi l).1 g

/-- Scalar transport through a fixed number of measured steps (trcal
449–475 and pojunction 154–201). It suffices to compare the full flags
at the interior vertices at any power greater than one, as in the two-stage
encoding. Codes, coordinates and endpoints can change with the index.
Both products have total error at most `ε` times the source signal. -/
theorem calendar_path (s : Shape) (C n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ E : ℕ, ∀ [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
      {K S : LogScale B.U} {N R : ℕ} {η M L : ℝ} (F : Measurement B K S N R η),
      MatrixModels.Fits B K N R → 10 * E + 10 * s.R ≤ N → 0 ≤ M →
      ∀ (c : ι → Fin (n + 1) → s.Code) (j : ι → Fin (n + 1) → s.Q)
        (u : ι → Fin (n + 2) → s.Q → ℂ),
      (∀ᶠ i in B.U, ∀ l, s.CodeBounds (c i l) (K.height i ^ C)) →
      (∀ᶠ i in B.U, ∀ t q, ‖u i t q‖ ≤ L * K.height i ^ 4) →
      (∀ᶠ i in B.U, ∀ l a, ∀ d ∈ s.support (c i l),
        ‖spin (dot d (u i (stepVertex l a)))‖ ≤ 1 / 2) →
      (∀ᶠ i in B.U, ∀ l, EqOutside (j i l) (u i l.succ) (u i l.castSucc)) →
      ∀ {r : ℝ}, 1 < r →
      (∀ᶠ i in B.U, ∀ l : Fin n, s.Close (K.height i ^ r)
        (s.flag (c i l.castSucc) (u i l.castSucc.succ))
        (s.flag (c i l.succ) (u i l.succ.castSucc))) →
      ∀ᶠ i in B.U, PaidCalendarPath (K.height i) ε M (c i) (j i) (u i)
        (calendarVertices F E c u i) := by
  obtain ⟨E, _, path⟩ := calendar_path_of_rate s C n he
  refine ⟨E, ?_⟩
  intro _ ι B K S N R η M L F fit room hm c j u code size letters off r hr close
  refine (path F fit room hm c j u code size letters off (H := fun i => K.height i ^ r) ?_
    close).mono fun _ steps => paid_path_of_steps steps
  refine ((tendsto_rpow_atTop (sub_pos.mpr hr)).comp K.grows).congr' (.of_forall fun i => ?_)
  exact Real.rpow_sub_one (zero_lt_two.trans_le (fit.two_le i)).ne' _

end

end SectionConjecture.LogBound.PriceChange
