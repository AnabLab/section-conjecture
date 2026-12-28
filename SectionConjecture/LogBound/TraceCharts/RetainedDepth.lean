import SectionConjecture.LogBound.TraceCharts.ReadNear
import SectionConjecture.LogBound.LocalSplitting.ReceiverMarks
import SectionConjecture.LogBound.TraceCharts.FreeInputs

/-!
# Convergence at the retained sample depths

Trmark 124–149 and trmean 243–250. Price each retained coordinate at
its actual sample depth, measured with its own root order. The slope
on the paired chart constrains just the ordinary arguments. Their depth
can increase without changing either sample.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts MovingGates Specialize
open LocalSplitting Receiver Filter Topology
open Real (exp)
open scoped Classical

variable {S : Bottom} {W : Coords S} {J I : Type} [Fintype J] [Fintype I]
  {d : Axes J} {E : IntermediateField ℚ qbar} {u : Axes.Inputs d E I}
  {o : Emb qbar} {z : J → completedAt o.base} {D C : ℝ}
  {M : MarkedChart S} {w : Ink W.Var} {Y : Type}
  {R : Route S Y} {γ : R.Markings M W}

private theorem rad_strict {K : Type} {e : K → ℕ+} {a b : K → ℝ} {i : K}
    (hi : a i < b i) : rad e b i < rad e a i := by
  rw [rad, rad, Real.exp_lt_exp, neg_lt_neg_iff]
  exact (div_lt_div_iff_of_pos_right (by exact_mod_cast (e i).pos : 0 < ((e i).val : ℝ))).mpr hi

/-- The same majorant supplies the strict inequalities on the substituted
point and convergence of all the sheet functions. The radius at the
rooted variable is exact so that poles at the cusp are allowed. -/
theorem marks_at_depth (hw : Within o z u (chartDepth I C D)) (hD : w.s o < D)
    (f : Axes.Increments W I)
    (hf : ∀ j ∈ Axes.moved W, ∀ i ∈ (f.val j).support,
      o.abv ((f.val j).coeff i) ≤ exp (C * ∑ k, (i k : ℝ)))
    {s t : ℝ} (hs : w.h o (some 0) < s) (ht : w.h o none < t)
    (hσ : ‖z d.sigma‖ = exp (-s)) (hκ : ‖z d.cusp‖ = exp (-(t / (M.e.val : ℝ))))
    (hγ : Lit w R γ) :
    (∀ j, ‖subPt (u.plug f) o.cHom z j‖ < rad (rootOrders M W) (w.h o) j) ∧
    (∀ i y, RunConv (u.plug f) o.cHom z ((γ i).1 y)) := by
  let r : W.Var → ℝ := fun j => j.elim t fun i => if i = 0 then s else D
  have hr (j) : w.h o j < r j := by
    rcases j with _ | j
    · exact ht
    by_cases h : j = 0
    · subst j
      simpa [r] using hs
    simpa [r, h] using (w.hs o (some j)).trans_lt hD
  have h₀ := (w.s.nonneg o).trans hD.le
  have hm (j) (hj : j ∈ Axes.moved W) : exp (-D) = rad (rootOrders M W) r j := by
    rcases j with _ | j
    · exact absurd rfl ((Axes.mem_moved W _).mp hj).1
    have h : j ≠ 0 := fun h => ((Axes.mem_moved W _).mp hj).2 (congrArg some h)
    simp [r, h, rootOrders, rad]
  have hk (j) (hj : j ∉ Axes.moved W) :
      ‖z ((u.plug f).ι j)‖ = rad (rootOrders M W) r j := by
    rcases Axes.kept W hj with rfl | rfl
    · exact hκ
    change ‖z d.sigma‖ = _
    simp [r, rad, rootOrders, hσ]
  constructor
  · intro j
    refine lt_of_le_of_lt ?_ (rad_strict (e := rootOrders M W) (hr j))
    rw [subPt]
    split
    · rename_i hj
      obtain ⟨hc, hle⟩ := hw.increment h₀ f hf hj
      have ha := (hc.value (fun i hi k _ => f.nonneg j hj i hi k)).1
      exact (norm_tsum_le_tsum_norm ha.summable).trans (hle.trans_eq (hm j hj))
    · exact (hk j ‹_›).le
  intro i y
  have hy := (hγ i).2.rooted (u.plug f)
    (fun h => ((Axes.mem_moved W _).mp h).1 rfl) y
  obtain ⟨a, ha, hb⟩ := (hγ i).2
  obtain ⟨p, b, hp⟩ := hb y
  have h := hp o 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ha.center] at h
  refine (hw.marking h₀ f hf (fun j hj => ⟨?_, (hm j hj).le⟩)
    (fun j hj => ⟨(hk j hj).le, fun _ => hk j hj⟩) h hy hr).1
  simp [pin, ((Axes.mem_moved W j).mp hj).1]


variable {k A X : Type} [CommRing k] [CommRing A] [Algebra (MvPolynomial X k) A]
  [Algebra.Etale (MvPolynomial X k) A] {q : A →+* qbar} {η : X → Option I}
  (l : Receiver.Lift k q η) (π : S.A →+* A) (τ : qbar →+* ℂ)

local notation "v₀" => Emb.ofCompleted none τ
local notation "s₀" => u.plug (l.increments W π)

/-- At one fixed pair of sample depths, convergence and the strict
price inequalities hold together near the free origin. No uniform
radius in the block or the chosen marking is needed. -/
theorem eventually_marks_at_depth (hu : ∀ i, (u.val i).support.Finite)
    {z₀ : J → ℂ} (hz : ∀ j ∈ d.free, z₀ j = 0)
    {s t : ℝ} (hs : w.h v₀ (some 0) < s) (ht : w.h v₀ none < t)
    (hγ : Lit w R γ) :
    ∀ᶠ z in 𝓝 z₀, ‖z d.sigma‖ = exp (-s) → ‖z d.cusp‖ = exp (-(t / (M.e.val : ℝ))) →
      (∀ j, ‖subPt s₀ τ z j‖ < rad (rootOrders M W) (w.h v₀) j) ∧
      (∀ i y, RunConv s₀ τ z ((γ i).1 y)) := by
  obtain ⟨B⟩ := l.control W π
  let D := w.s v₀ + 1
  let H := chartDepth I (B.slope v₀) D
  filter_upwards [eventually_inputs u hu τ H hz] with z h hσ hκ
  have hw : Within v₀ z u H := by
    unfold Within
    rw [Emb.cHom_ofCompleted]
    exact h
  have h' := marks_at_depth hw (lt_add_one _) (l.increments W π)
    (B.increments_bound W l π v₀) hs ht hσ hκ hγ
  rw [Emb.cHom_ofCompleted] at h'
  exact h'


/-- A single connected neighbourhood for the displaced marking.
The only identities required of the paired lift are its ground
values and its polynomial coordinates. -/
theorem exists_mark_neighbourhood {P : Type} [TopologicalSpace P]
    [LocallyConnectedSpace P] {D : Set P} {y₀ : P} (hD : D ∈ 𝓝 y₀)
    (z : P → J → ℂ) (hz : ContinuousOn z D) (hz₀ : ∀ j ∈ d.free, z y₀ j = 0)
    (hf : ∀ i, (u.val i).support.Finite)
    (χ : P → A →+* ℂ) (hχ : ∀ x, ContinuousOn (fun y => χ y x) D)
    (hg : ∀ y ∈ D, ∀ a, χ y (algebraMap (MvPolynomial X k) A (MvPolynomial.C a)) =
      τ (ground X q a))
    (hu : ∀ y ∈ D, ∀ i, χ y (coord k A i) =
      τ (q (coord k A i)) + (η i).elim 0 (fun j => eval τ (z y) (u.val j)))
    (h₀ : χ y₀ = τ.comp q)
    {s t : ℝ} (hs : w.h v₀ (some 0) < s) (ht : w.h v₀ none < t)
    {a b : ℂ} (ha : ‖a‖ = exp (-s)) (hb : ‖b‖ = exp (-(t / (M.e.val : ℝ))))
    (hσ : ∀ y ∈ D, z y d.sigma = a) (hκ : ∀ y ∈ D, z y d.cusp = b)
    (hγ : Lit w R γ) :
    ∃ V ⊆ D, IsOpen V ∧ y₀ ∈ V ∧ IsConnected V ∧
      ContinuousOn (fun y => subPt s₀ τ (z y)) V ∧
      ∀ y ∈ V, (∀ x, Absolute τ (z y) (l.read u x) ∧ eval τ (z y) (l.read u x) = χ y x) ∧
        subPt s₀ τ (z y) none = b ∧
        (∀ j, ‖subPt s₀ τ (z y) j‖ < rad (rootOrders M W) (w.h v₀) j) ∧
        (∀ i f, RunConv s₀ τ (z y) ((γ i).1 f)) := by
  obtain ⟨U, hU, ho, hy, -, he⟩ := eval_read_near l u τ hD z hz
    (fun r => eventually_inputs u hf τ r hz₀) χ hχ hg hu hz₀ h₀
  have hm := (hz.continuousAt hD).eventually
    (eventually_marks_at_depth l π τ hf hz₀ hs ht hγ)
  obtain ⟨V, ⟨ho', hv, hc⟩, hV⟩ := (LocallyConnectedSpace.open_connected_basis y₀).mem_iff.mp
    (inter_mem (ho.mem_nhds hy) hm)
  have hsub : V ⊆ D := fun y h => hU (hV h).1
  refine ⟨V, hsub, ho', hv, hc, ?_, fun y h => ⟨he y (hV h).1, ?_, ?_⟩⟩
  · exact continuousOn_plug l u τ W π z (fun y h => hσ y (hsub h)) (fun y h => hκ y (hsub h))
      (fun y => (χ y).comp π) (fun x => (hχ (π x)).mono hsub)
      (fun y h x => (he y (hV h).1 (π x)).1) (fun y h x => (he y (hV h).1 (π x)).2)
  · have hn : none ∉ (s₀).moved := fun h => ((Axes.mem_moved W _).mp h).1 rfl
    rw [subPt, ite_eq_right hn]
    exact hκ _ (hsub h)
  · exact (hV h).2 ((congrArg norm (hσ _ (hsub h))).trans ha)
      ((congrArg norm (hκ _ (hsub h))).trans hb)

end SectionConjecture.LogBound.TraceCharts
