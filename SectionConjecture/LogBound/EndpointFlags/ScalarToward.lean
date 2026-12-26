import SectionConjecture.LogBound.EndpointFlags.ScalarPath

/-!
# The scalar run toward the junction

Part of #2101. `blueprint/Proof-OrdinaryRun.md` §9.2: begin with all roots one, and visit every
coordinate once, in a fixed order, giving it its final value and both final roots. The ramp
coordinate is the exception: its visit gives it the start value `u₀` of the ramp. A single ramp
step at the shared code then moves the ramp coordinate from `u₀` to its final value. The visits
are pure steps (code `0`), so only the ramp step needs smallness, at the tuples before and after
it.

* `ScalarStep.assign`, `ScalarStep.toward`: the steps.
* `ScalarStep.toward_junction`: they reach the final vertex after one visit of every
  coordinate and the ramp step.
* `ScalarStep.toward_before`: the tuple before the ramp step is the final tuple with the ramp
  coordinate at `u₀`.
* `ScalarStep.toward_left`, `ScalarStep.toward_right`: smallness at both ends of every step,
  from smallness of the shared code at the two ends of the ramp step.
* `ScalarStep.toward_size_le`: the size bound of `ScalarRun.fits`.
* `ScalarStep.toward_D_le`, `ScalarRun.toward_bounds`: the bounds that `ScalarRun.fits` needs.
* `ScalarRun.toward`: the ordered scalar run along these steps.
* `ScalarRun.Toward`, `ScalarRun.Toward.fits`: the data of such runs, and the cost bound of a
  cloud of them.
-/

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups
open OAI.NumberTheory.Transcendence.PadicSchanuel
open MarkedWires TorusCovariance TerminalFrames LocalWeights
open UltrametricAbsoluteValue
open Polylogarithm TorusActions Schanuel.Presentation
open scoped Classical

namespace EndpointFlags

namespace ScalarStep

variable {s : Polylogarithm.Shape} {n : ℕ} {y : s.Q → ℂˣ}

/-- The step that gives the coordinate `a` its value in `y` and its roots in the endpoints `e₁`
and `e₂`, with the code `c` and the Taylor cutoff `D`. -/
def assign (e₁ e₂ : Endpoint n y) (a : s.Q) (c : s.Code) (D : ℕ+) : ScalarStep s n :=
  ⟨a, c, D, y a, e₁.r a, e₂.r a, e₁.power a, e₂.power a⟩

/-- **The steps toward the final vertex** (Proof-OrdinaryRun §9.2). The coordinates are visited
in the order `e` by pure steps (code `0`, cutoff `1`), each giving the coordinate its value in `y`
and its roots in `e₁`, `e₂`; only the ramp coordinate `a₀` receives the start value `u₀` with
the roots `ρ₁`, `ρ₂`. The step `q` is the ramp step, at the code `c` with the cutoff `D`, giving
`a₀` its final value and roots. -/
def toward {q : ℕ} (e : Fin q ≃ s.Q) (e₁ e₂ : Endpoint n y) (a₀ : s.Q) (u₀ ρ₁ ρ₂ : ℂˣ)
    (h₁ : ρ₁ ^ n = u₀) (h₂ : ρ₂ ^ n = u₀) (c : s.Code) (D : ℕ+) (k : ℕ) : ScalarStep s n :=
  if hk : k < q then
    if e ⟨k, hk⟩ = a₀ then ⟨a₀, 0, 1, u₀, ρ₁, ρ₂, h₁, h₂⟩ else assign e₁ e₂ (e ⟨k, hk⟩) 0 1
  else assign e₁ e₂ a₀ c D

variable {q : ℕ} (e : Fin q ≃ s.Q) (e₁ e₂ : Endpoint n y) (a₀ : s.Q) (u₀ ρ₁ ρ₂ : ℂˣ)
  (h₁ : ρ₁ ^ n = u₀) (h₂ : ρ₂ ^ n = u₀) (c : s.Code) (D : ℕ+)

/-- A visit is a pure step on the coordinate of its place in the order. -/
theorem toward_lt {k : ℕ} (hk : k < q) :
    (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D k).code = 0 ∧
      (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D k).axis = e ⟨k, hk⟩ := by
  unfold toward
  rw [dite_eq_left_of_eq_true (eq_true hk)]
  split_ifs with h
  · exact ⟨rfl, h.symm⟩
  · exact ⟨rfl, rfl⟩

/-- The value given by a visit. -/
theorem toward_lt_w {k : ℕ} (hk : k < q) :
    toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D k =
      if e ⟨k, hk⟩ = a₀ then ⟨a₀, 0, 1, u₀, ρ₁, ρ₂, h₁, h₂⟩ else assign e₁ e₂ (e ⟨k, hk⟩) 0 1 := by
  unfold toward
  rw [dite_eq_left_of_eq_true (eq_true hk)]

/-- The step `q` is the ramp step. -/
theorem toward_q : toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D q = assign e₁ e₂ a₀ c D := by
  unfold toward
  rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl q))]

/-- A coordinate is not visited again after its place in the order. -/
theorem toward_last (a : s.Q) (k : ℕ) (h : (e.symm a : ℕ) < k) (hk : k < q) :
    (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D k).axis ≠ a := by
  rw [(toward_lt e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D hk).2]
  intro ha
  rw [← ha, Equiv.symm_apply_apply] at h
  exact lt_irrefl k h

/-- **The steps reach the final vertex** after the `q` visits and the ramp step, if both final
markings have the generator `ζ`. -/
theorem toward_junction (ζ : ℂˣ) (hζ : IsPrimitiveRoot ζ n) (hz₁ : e₁.ζ = ζ) (hz₂ : e₂.ζ = ζ) :
    path ζ hζ (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D) (q + 1) = ⟨y, e₁, e₂⟩ := by
  refine path_eq_vertex ζ hζ _ e₁ e₂ hz₁ hz₂ (q + 1) fun a => ?_
  by_cases ha : a = a₀
  · subst ha
    refine ⟨q, Nat.lt_succ_self q, by rw [toward_q]; rfl,
      fun k' hk hq => absurd hq (by omega), ?_⟩
    rw [toward_q]
    exact ⟨rfl, rfl, rfl⟩
  · have hk := (e.symm a).isLt
    have he : e ⟨(e.symm a : ℕ), hk⟩ = a := by rw [Fin.eta, Equiv.apply_symm_apply]
    refine ⟨e.symm a, Nat.lt_succ_of_lt hk, ?_, fun k' hk' hq => ?_, ?_⟩
    · rw [(toward_lt e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D hk).2, he]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
      · exact toward_last e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D a k' hk' hq
      · rw [toward_q]
        exact fun h => ha h.symm
    · rw [toward_lt_w e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D hk, he,
        ite_eq_right_of_eq_false _ _ (eq_false ha)]
      exact ⟨rfl, rfl, rfl⟩

/-- **The tuple before the ramp step** is the final tuple with the ramp coordinate at `u₀`. -/
theorem toward_before (ζ : ℂˣ) (hζ : IsPrimitiveRoot ζ n) :
    (path ζ hζ (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D) q).y = Function.update y a₀ u₀ := by
  funext a
  have hk := (e.symm a).isLt
  have he : e ⟨(e.symm a : ℕ), hk⟩ = a := by rw [Fin.eta, Equiv.apply_symm_apply]
  have hp := ((path_spec ζ hζ (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D) q a).2 (e.symm a) hk
    (by rw [(toward_lt e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D hk).2, he])
    (toward_last e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D a)).1
  rw [hp, toward_lt_w e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D hk, he]
  by_cases ha : a = a₀
  · subst ha
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Function.update_self]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), Function.update_of_ne ha]
    rfl

variable [HasFullValueGroup]

/-- **Smallness at the start of every step**: vacuous for the visits, and for the ramp step the
smallness of the shared code at the tuple before it. -/
theorem toward_left (ζ : ℂˣ) (hζ : IsPrimitiveRoot ζ n)
    (hl : Small ν c a₀ (Function.update y a₀ u₀)) :
    ∀ j < q + 1, Small ν (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D j).code
      (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D j).axis
      (path ζ hζ (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D) j).y := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · rw [(toward_lt e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D hj).1]
    exact small_zero _ _
  · rw [toward_before, toward_q]
    exact hl

/-- **Smallness at the end of every step**: vacuous for the visits, and for the ramp step the
smallness of the shared code at the final tuple. -/
theorem toward_right (ζ : ℂˣ) (hζ : IsPrimitiveRoot ζ n) (hz₁ : e₁.ζ = ζ) (hz₂ : e₂.ζ = ζ)
    (hr : Small ν c a₀ y) :
    ∀ j < q + 1, Small ν (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D j).code
      (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D j).axis
      (path ζ hζ (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D) (j + 1)).y := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · rw [(toward_lt e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D hj).1]
    exact small_zero _ _
  · rw [toward_junction e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D ζ hζ hz₁ hz₂, toward_q]
    exact hr

/-- **The size bound of the steps**: if every final coordinate and the start value of the ramp
have size at most `B`, so do all steps. -/
theorem toward_size_le (ζ : ℂˣ) (hζ : IsPrimitiveRoot ζ n) {B : ℝ}
    (hy : ∀ a, |Real.log (ν (y a).val)| ≤ B) (hu : |Real.log (ν u₀.val)| ≤ B) (hB : 0 ≤ B)
    (j : ℕ) :
    OrderedBounds.size ((path ζ hζ (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D) j).y
        (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D j).axis)
      ((path ζ hζ (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D) (j + 1)).y
        (toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D j).axis) ≤ B := by
  refine size_le ζ hζ _ (fun k => ?_) hB j
  unfold toward
  split_ifs
  · exact hu
  · exact hy _
  · exact hy _

omit [HasFullValueGroup] in
/-- The Taylor cutoffs of the steps are at most the cutoff `D` of the ramp step. -/
theorem toward_D_le (j : ℕ) : ((toward e e₁ e₂ a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D j).D : ℕ) ≤ D := by
  unfold toward
  split_ifs
  · exact D.2
  · exact D.2
  · exact le_rfl

end ScalarStep

variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
    {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ} [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

namespace ScalarRun

/-- **The ordered scalar run toward the junction** (Proof-OrdinaryRun §9.2): all roots one with
the generator `ζ`, one visit of every coordinate in the order `e` with the value and roots of the
junction `b.vertex common final.reference.left` (the ramp coordinate `a₀` with its start value
`u₀`), then the ramp step at the shared code `c`. It needs the generator `ζ` in both markings of
the junction, and smallness of `c` before and after the ramp step. -/
def toward (final : Correction C i K.len) (aligned : final.Aligned)
    (common : TorusActions.Endpoint (2 ^ K.len) final.start) (ζ : ℂˣ)
    (hζ : IsPrimitiveRoot ζ (2 ^ K.len)) {q : ℕ} (e : Fin q ≃ b.shape.Q) (a₀ : b.shape.Q)
    (u₀ ρ₁ ρ₂ : ℂˣ) (h₁ : ρ₁ ^ 2 ^ K.len = u₀) (h₂ : ρ₂ ^ 2 ^ K.len = u₀) (c : b.shape.Code)
    (D : ℕ+) (hz₁ : common.ζ = ζ) (hz₂ : final.reference.left.ζ = ζ)
    (hl : Small ν c a₀ (Function.update final.start a₀ u₀)) (hr : Small ν c a₀ final.start) :
    ScalarRun b K C i :=
  ofSteps final aligned common ζ hζ
    (ScalarStep.toward e common final.reference.left a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D) (q + 1)
    (ScalarStep.toward_junction e common final.reference.left a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D ζ hζ hz₁ hz₂)
    (ScalarStep.toward_left e common final.reference.left a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D ζ hζ hl)
    (ScalarStep.toward_right e common final.reference.left a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D ζ hζ hz₁ hz₂ hr)

/-- **The cost bounds of the run toward the junction**, the hypotheses of `ScalarRun.fits` at one
index: it has `q + 1` steps, their Taylor cutoffs are at most `D`, and their sizes are at most
`B` if the final coordinates and the start value of the ramp are. -/
theorem toward_bounds (final : Correction C i K.len) (aligned : final.Aligned)
    (common : TorusActions.Endpoint (2 ^ K.len) final.start) (ζ : ℂˣ)
    (hζ : IsPrimitiveRoot ζ (2 ^ K.len)) {q : ℕ} (e : Fin q ≃ b.shape.Q) (a₀ : b.shape.Q)
    (u₀ ρ₁ ρ₂ : ℂˣ) (h₁ : ρ₁ ^ 2 ^ K.len = u₀) (h₂ : ρ₂ ^ 2 ^ K.len = u₀) (c : b.shape.Code)
    (D : ℕ+) (hz₁ : common.ζ = ζ) (hz₂ : final.reference.left.ζ = ζ)
    (hl : Small ν c a₀ (Function.update final.start a₀ u₀)) (hr : Small ν c a₀ final.start)
    {B : ℝ} (hy : ∀ a, |Real.log (ν (final.start a).val)| ≤ B) (hu : |Real.log (ν u₀.val)| ≤ B)
    (hB : 0 ≤ B) :
    let a := toward final aligned common ζ hζ e a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D hz₁ hz₂ hl hr
    a.n = q + 1 ∧ (∀ j < a.n, (a.D j : ℝ) ≤ D) ∧
      ∀ j < a.n, OrderedBounds.size ((a.x j).y (a.axis j)) ((a.x (j + 1)).y (a.axis j)) ≤ B :=
  ⟨rfl, fun j _ => by
    exact_mod_cast ScalarStep.toward_D_le e common final.reference.left a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D j,
    fun j _ => ScalarStep.toward_size_le e common final.reference.left a₀ u₀ ρ₁ ρ₂ h₁ h₂ c D ζ hζ
      hy hu hB j⟩

/-- **The data of a run toward the junction** (Proof-OrdinaryRun §9.2), as `ScalarRun.toward`
takes it: the final correction and the common endpoint, the generator, the order of the visits,
the ramp coordinate with its start value and roots, the shared code and the cutoff of the ramp
step, and smallness of the shared code before and after the ramp step. -/
structure Toward (b : RegisterMatch.Layout Z S I d₀) (K : Region) (C : b.shape.Code) (i : S.Q)
    where
  /-- The final correction. -/
  final : Correction C i K.len
  aligned : final.Aligned
  /-- The common endpoint at the final point. -/
  common : TorusActions.Endpoint (2 ^ K.len) final.start
  /-- The generator of both markings. -/
  ζ : ℂˣ
  hζ : IsPrimitiveRoot ζ (2 ^ K.len)
  /-- The number of coordinates. -/
  q : ℕ
  /-- The order of the visits. -/
  e : Fin q ≃ b.shape.Q
  /-- The ramp coordinate. -/
  a₀ : b.shape.Q
  /-- The start value of the ramp. -/
  u₀ : ℂˣ
  /-- Its root in the first marking. -/
  ρ₁ : ℂˣ
  /-- Its root in the second marking. -/
  ρ₂ : ℂˣ
  h₁ : ρ₁ ^ 2 ^ K.len = u₀
  h₂ : ρ₂ ^ 2 ^ K.len = u₀
  /-- The shared code of the ramp step. -/
  c : b.shape.Code
  /-- The Taylor cutoff of the ramp step. -/
  D : ℕ+
  hz₁ : common.ζ = ζ
  hz₂ : final.reference.left.ζ = ζ
  hl : Small ν c a₀ (Function.update final.start a₀ u₀)
  hr : Small ν c a₀ final.start

/-- The ordered scalar run of the data. -/
def Toward.run (T : Toward b K C i) : ScalarRun b K C i :=
  toward T.final T.aligned T.common T.ζ T.hζ T.e T.a₀ T.u₀ T.ρ₁ T.ρ₂ T.h₁ T.h₂ T.c T.D T.hz₁ T.hz₂
    T.hl T.hr

/-- **The cost bound of a cloud of runs toward the junction** (`ScalarRun.fits`): eventually the
number of coordinates is bounded, the temperature times the cutoff of the ramp step is at most
`A`, and the final coordinates and the start values of the ramp have size at most `B`. -/
theorem Toward.fits {W : ValuedEnvironment ℕ} (T : ℕ → Toward b K C i) (τ : ℕ → ℕ) (l : ℕ)
    (first second : ℕ → ℕ+) {N : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : ∀ᶠ k in W.U, (T k).q + 1 ≤ N) (hD : ∀ᶠ k in W.U, W.t k * ((T k).D : ℝ) ≤ A)
    (hy : ∀ᶠ k in W.U, (∀ a, |Real.log (ν ((T k).final.start a).val)| ≤ B) ∧
      |Real.log (ν (T k).u₀.val)| ≤ B) :
    OrderedBounds.Fits W (cloud (fun k => (T k).run) τ l first second).cost := by
  refine ScalarRun.fits (fun k => (T k).run) τ l first second hA hB hq ?_ ?_
  · filter_upwards [hD] with k hk j hj
    have hb : (((T k).run.D j : ℕ) : ℝ) ≤ (T k).D := by
      exact_mod_cast ScalarStep.toward_D_le (T k).e (T k).common (T k).final.reference.left
        (T k).a₀ (T k).u₀ (T k).ρ₁ (T k).ρ₂ (T k).h₁ (T k).h₂ (T k).c (T k).D j
    exact le_trans (mul_le_mul_of_nonneg_left hb (W.t_pos k).le) hk
  · filter_upwards [hy] with k hk j hj
    exact (toward_bounds (T k).final (T k).aligned (T k).common (T k).ζ (T k).hζ (T k).e
      (T k).a₀ (T k).u₀ (T k).ρ₁ (T k).ρ₂ (T k).h₁ (T k).h₂ (T k).c (T k).D (T k).hz₁ (T k).hz₂
      (T k).hl (T k).hr hk.1 hk.2 hB).2.2 j hj

end ScalarRun

end EndpointFlags

end

end SectionConjecture.LogBound
