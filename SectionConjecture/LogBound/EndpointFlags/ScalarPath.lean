import SectionConjecture.LogBound.EndpointFlags.ScalarRun

/-!
# The vertices of an ordered scalar run

Part of #2101. `blueprint/Proof-OrdinaryRun.md` §9.2 (trwindow.tex 314–358, pojunction.tex
119–164): begin with all roots one, and at each step replace the coordinate on the axis of the step
and its two marked roots by their assigned values, leaving every other coordinate and root
unchanged. The two generators stay fixed. The steps that only move a coordinate to its value
(the pure steps) use the code `0`, whose active set is empty, so their smallness holds vacuously.
Other steps (the ramp) carry their own code and need smallness at both ends.

* `TorusCovariance.Vertex.ones`, `TorusCovariance.Vertex.update`: the vertex with all roots one,
  and the replacement of one coordinate.
* `EndpointFlags.ScalarStep`: the data of one step.
* `EndpointFlags.ScalarStep.path`: the vertices visited.
* `EndpointFlags.ScalarRun.ofSteps`: the ordered scalar run along these vertices.
* `EndpointFlags.ScalarStep.small_zero`: smallness for the code `0`.
* `EndpointFlags.ScalarStep.path_eq_vertex`: the junction is reached when every coordinate
  receives its final value and both final roots at its last step.
* `EndpointFlags.ScalarStep.size_le`: the size bound of `ScalarRun.fits` from bounds on the
  assigned values.
-/

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups
open OAI.NumberTheory.Transcendence.PadicSchanuel
open MarkedWires TorusCovariance TerminalFrames LocalWeights
open UltrametricAbsoluteValue
open Polylogarithm TorusActions
open scoped Classical

namespace TorusCovariance.Vertex

variable {s : Polylogarithm.Shape} {n : ℕ}

/-- The vertex with all coordinates and all marked roots one, and the generator `ζ` in both
markings. -/
def ones (ζ : ℂˣ) (hζ : IsPrimitiveRoot ζ n) : Vertex s n where
  y := 1
  first := ⟨ζ, hζ, 1, fun _ => one_pow _⟩
  second := ⟨ζ, hζ, 1, fun _ => one_pow _⟩

/-- Replace the coordinate `a` by `w` and its two marked roots by `r₁` and `r₂`. The generators and
all other coordinates and roots are unchanged. -/
def update (x : Vertex s n) (a : s.Q) (w r₁ r₂ : ℂˣ) (h₁ : r₁ ^ n = w) (h₂ : r₂ ^ n = w) :
    Vertex s n where
  y := Function.update x.y a w
  first :=
    { ζ := x.first.ζ
      primitive := x.first.primitive
      r := Function.update x.first.r a r₁
      power := fun j => by
        by_cases hj : j = a
        · subst hj
          simp only [Function.update_self, h₁]
        · simp only [Function.update_of_ne hj, x.first.power j] }
  second :=
    { ζ := x.second.ζ
      primitive := x.second.primitive
      r := Function.update x.second.r a r₂
      power := fun j => by
        by_cases hj : j = a
        · subst hj
          simp only [Function.update_self, h₂]
        · simp only [Function.update_of_ne hj, x.second.power j] }

/-- Two vertices with the same coordinates, generators and marked roots are equal. -/
theorem ext' {x z : Vertex s n} (hy : x.y = z.y) (h₁ : x.first.ζ = z.first.ζ)
    (h₂ : x.second.ζ = z.second.ζ) (r₁ : x.first.r = z.first.r) (r₂ : x.second.r = z.second.r) :
    x = z := by
  obtain ⟨y, ⟨ζ₁, p₁, f₁, q₁⟩, ⟨ζ₂, p₂, f₂, q₂⟩⟩ := x
  obtain ⟨y', ⟨ζ₁', p₁', f₁', q₁'⟩, ⟨ζ₂', p₂', f₂', q₂'⟩⟩ := z
  dsimp only at hy h₁ h₂ r₁ r₂
  subst hy h₁ h₂ r₁ r₂
  rfl

end TorusCovariance.Vertex

namespace EndpointFlags

/-- **One step of an ordered scalar run** (Proof-OrdinaryRun §9.2): the axis, its code and Taylor
cutoff, and the new value of the coordinate with its two marked roots. -/
structure ScalarStep (s : Polylogarithm.Shape) (n : ℕ) where
  /-- The coordinate that moves. -/
  axis : s.Q
  /-- The code of the step: `0` for a pure step. -/
  code : s.Code
  /-- The Taylor cutoff of the step. -/
  D : ℕ+
  /-- The new value of the coordinate. -/
  w : ℂˣ
  /-- The new root in the first marking. -/
  r₁ : ℂˣ
  /-- The new root in the second marking. -/
  r₂ : ℂˣ
  pow₁ : r₁ ^ n = w
  pow₂ : r₂ ^ n = w

namespace ScalarStep

variable {s : Polylogarithm.Shape} {n : ℕ}

/-- **The vertices of the run**: all roots one with the generator `ζ` at the start, and the step
`j` replaces the coordinate on its axis. -/
def path (ζ : ℂˣ) (hζ : IsPrimitiveRoot ζ n) (st : ℕ → ScalarStep s n) : ℕ → Vertex s n
  | 0 => Vertex.ones ζ hζ
  | j + 1 => (path ζ hζ st j).update (st j).axis (st j).w (st j).r₁ (st j).r₂ (st j).pow₁
      (st j).pow₂

variable (ζ : ℂˣ) (hζ : IsPrimitiveRoot ζ n) (st : ℕ → ScalarStep s n)

@[simp] theorem path_zero : path ζ hζ st 0 = Vertex.ones ζ hζ := rfl

theorem path_succ (j : ℕ) : path ζ hζ st (j + 1) =
    (path ζ hζ st j).update (st j).axis (st j).w (st j).r₁ (st j).r₂ (st j).pow₁ (st j).pow₂ :=
  rfl

/-- Both generators stay `ζ` along the path. -/
theorem path_ζ (j : ℕ) : (path ζ hζ st j).first.ζ = ζ ∧ (path ζ hζ st j).second.ζ = ζ := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih => exact ih

/-- A step changes only the coordinate on its axis. -/
theorem path_fixed (j : ℕ) (a : s.Q) (ha : a ≠ (st j).axis) :
    (path ζ hζ st j).y a = (path ζ hζ st (j + 1)).y a :=
  (Function.update_of_ne ha _ _).symm

/-- The value after a step on its own axis. -/
theorem path_axis (j : ℕ) : (path ζ hζ st (j + 1)).y (st j).axis = (st j).w :=
  Function.update_self _ _ _

/-- The coordinates, generators and roots after `j` steps: those of the last step before `j` on the
axis, and one on an axis not yet visited. -/
theorem path_spec (j : ℕ) (a : s.Q) :
    ((∀ k < j, (st k).axis ≠ a) → (path ζ hζ st j).y a = 1 ∧ (path ζ hζ st j).first.r a = 1 ∧
      (path ζ hζ st j).second.r a = 1) ∧
    (∀ k < j, (st k).axis = a → (∀ k', k < k' → k' < j → (st k').axis ≠ a) →
      (path ζ hζ st j).y a = (st k).w ∧ (path ζ hζ st j).first.r a = (st k).r₁ ∧
        (path ζ hζ st j).second.r a = (st k).r₂) := by
  induction j with
  | zero => exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ j ih =>
    by_cases ha : (st j).axis = a
    · subst ha
      refine ⟨fun h => absurd rfl (h j (Nat.lt_succ_self j)), fun k hk he hl => ?_⟩
      obtain rfl : k = j := by
        by_contra hkj
        exact hl j (lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj) (Nat.lt_succ_self j) rfl
      exact ⟨Function.update_self _ _ _, Function.update_self _ _ _, Function.update_self _ _ _⟩
    · have hy : (path ζ hζ st (j + 1)).y a = (path ζ hζ st j).y a :=
        Function.update_of_ne (Ne.symm ha) _ _
      have h₁ : (path ζ hζ st (j + 1)).first.r a = (path ζ hζ st j).first.r a :=
        Function.update_of_ne (Ne.symm ha) _ _
      have h₂ : (path ζ hζ st (j + 1)).second.r a = (path ζ hζ st j).second.r a :=
        Function.update_of_ne (Ne.symm ha) _ _
      rw [hy, h₁, h₂]
      refine ⟨fun h => ih.1 fun k hk => h k (Nat.lt_succ_of_lt hk), fun k hk he hl => ?_⟩
      have hkj : k < j := lt_of_le_of_ne (Nat.le_of_lt_succ hk) fun h => ha (h ▸ he)
      exact ih.2 k hkj he fun k' h₁ h₂ => hl k' h₁ (Nat.lt_succ_of_lt h₂)

variable [HasFullValueGroup]

/-- The pure steps: the code `0` has no active monomial, so smallness holds at every point. -/
theorem small_zero (a : s.Q) (y : s.Q → ℂˣ) : TorusCovariance.Small ν (0 : s.Code) a y :=
  fun u hu => by simp [Shape.active] at hu

omit [HasFullValueGroup] in
/-- **The junction is reached** when every coordinate is visited, and its last step before `N`
assigns the coordinate of the final point and the two final roots, with the generator `ζ` of both
final markings. -/
theorem path_eq_vertex {y : s.Q → ℂˣ} (e₁ e₂ : Endpoint n y) (h₁ : e₁.ζ = ζ) (h₂ : e₂.ζ = ζ)
    (N : ℕ) (hv : ∀ a, ∃ k < N, (st k).axis = a ∧ (∀ k', k < k' → k' < N → (st k').axis ≠ a) ∧
      (st k).w = y a ∧ (st k).r₁ = e₁.r a ∧ (st k).r₂ = e₂.r a) :
    path ζ hζ st N = ⟨y, e₁, e₂⟩ := by
  choose k hk ha hl hw hr₁ hr₂ using hv
  have h a := (path_spec ζ hζ st N a).2 (k a) (hk a) (ha a) (hl a)
  exact Vertex.ext' (funext fun a => (h a).1.trans (hw a)) ((path_ζ ζ hζ st N).1.trans h₁.symm)
    ((path_ζ ζ hζ st N).2.trans h₂.symm) (funext fun a => (h a).2.1.trans (hr₁ a))
    (funext fun a => (h a).2.2.trans (hr₂ a))

/-- **The coordinates of the path have bounded size** if all assigned values have: every
coordinate is one or a value assigned before. This gives the hypothesis `hc` of
`ScalarRun.fits`. -/
theorem size_le {B : ℝ} (hw : ∀ k, |Real.log (ν (st k).w.val)| ≤ B) (hB : 0 ≤ B) (j : ℕ) :
    OrderedBounds.size ((path ζ hζ st j).y (st j).axis) ((path ζ hζ st (j + 1)).y (st j).axis) ≤
      B := by
  have hy : ∀ m a, |Real.log (ν ((path ζ hζ st m).y a).val)| ≤ B := by
    intro m
    induction m with
    | zero => intro a; simpa [Vertex.ones] using hB
    | succ m ih =>
      intro a
      by_cases ha : a = (st m).axis
      · subst ha
        rw [path_axis]
        exact hw m
      · rw [← path_fixed ζ hζ st m a ha]
        exact ih a
  exact max_le (hy j _) (hy (j + 1) _)

end ScalarStep

variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
    {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ} [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

namespace ScalarRun

/-- **The ordered scalar run along the vertices of the steps** (Proof-OrdinaryRun §9.2). Begin with
all roots one and the generator `ζ`, take the first `N` steps, and end at the junction
`b.vertex common final.reference.left`. The pure steps have the code `0` (`ScalarStep.small_zero`).
Every step needs smallness of its code at both of its ends. -/
def ofSteps (final : Correction C i K.len) (aligned : final.Aligned)
    (common : TorusActions.Endpoint (2 ^ K.len) final.start) (ζ : ℂˣ)
    (hζ : IsPrimitiveRoot ζ (2 ^ K.len)) (st : ℕ → ScalarStep b.shape (2 ^ K.len)) (N : ℕ)
    (junction : ScalarStep.path ζ hζ st N = b.vertex common final.reference.left)
    (left : ∀ j < N, Small ν (st j).code (st j).axis (ScalarStep.path ζ hζ st j).y)
    (right : ∀ j < N, Small ν (st j).code (st j).axis (ScalarStep.path ζ hζ st (j + 1)).y) :
    ScalarRun b K C i where
  final := final
  aligned := aligned
  common := common
  n := N
  x := ScalarStep.path ζ hζ st
  initial := rfl
  junction := junction
  axis j := (st j).axis
  code j := (st j).code
  D j := (st j).D
  fixed j _ a ha := ScalarStep.path_fixed ζ hζ st j a ha
  left := left
  right := right

end ScalarRun

end EndpointFlags

end

end SectionConjecture.LogBound
