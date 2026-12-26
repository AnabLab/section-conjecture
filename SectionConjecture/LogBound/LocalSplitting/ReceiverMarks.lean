import SectionConjecture.LogBound.LocalSplitting.CorrectedArc

/-!
# Absolute convergence on every marked sheet at the auxiliary tuple

Trperiod 982–1013. Keep the time and error roots fixed throughout.
The common coordinates can be chosen nonzero before any common units
are prescribed. At the cusp use its exact radius to allow all poles.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts MovingGates Specialize
open Radial Ground
open Real (exp log)
open scoped Classical

variable {S : Bottom} {W : Coords S} {J I : Type} [Fintype J] [Fintype I]
  {d : Axes J} {E : IntermediateField ℚ qbar} {u : Axes.Inputs d E I}
  {o : Emb qbar} {z : J → completedAt o.base} {D C : ℝ}
  {M : MarkedChart S} {w : Ink W.Var} {Y : Type}
  {R : Route S Y} {γ : R.Markings M W}

/-- Convergence before specialization. All functions of all sheets have the
same admissible radii. At a zero of the sigma argument no pole is allowed. -/
theorem marks_of_within (hw : Within o z u (chartDepth I C D)) (hD : w.s o < D)
    (f : Axes.Increments W I)
    (hf : ∀ j ∈ Axes.moved W, ∀ i ∈ (f.val j).support,
      o.abv ((f.val j).coeff i) ≤ exp (C * ∑ k, (i k : ℝ)))
    (hc : ‖z d.cusp‖ ≤ exp (-D)) (hn : z d.cusp ≠ 0) (hs : ‖z d.sigma‖ ≤ exp (-D))
    (hγ : Lit w R γ) (i : Fin (R.n + 1)) (y : M.F.A) :
    RunConv (u.plug f) o.cHom z ((γ i).1 y) ∧
      Absolute o.cHom z ((u.plug f).run ((γ i).1 y)) := by
  let e := rootOrders M W
  let ρ := -log ‖z d.cusp‖
  let r : W.Var → ℝ := fun j => if j = none then ρ * (e none : ℕ) else D
  have h₀ := (w.s.nonneg o).trans hD.le
  have hpos := norm_pos_iff.mpr hn
  have hρ : D ≤ ρ := by
    have hh := (Real.log_le_log hpos hc).trans_eq (Real.log_exp _)
    exact le_neg.mpr hh
  have hr : ∀ j, w.h o j < r j := by
    intro j
    refine (w.hs o j).trans_lt (hD.trans_le ?_)
    unfold r
    split
    · exact hρ.trans (le_mul_of_one_le_right (h₀.trans hρ) (by exact_mod_cast (e none).pos))
    · exact le_rfl
  have he : rad e r none = ‖z d.cusp‖ := by
    have hn₀ : ((e none : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (e none).ne_zero
    simp only [rad, r, ite_true, mul_div_cancel_right₀ _ hn₀]
    exact (congrArg exp (neg_neg _)).trans (Real.exp_log hpos)
  have he' (j : W.Var) (hj : j ≠ none) : rad e r j = exp (-D) := by
    cases j with
    | none => contradiction
    | some j => simp [rad, r, e, rootOrders]
  have hy := (hγ i).2.rooted (u.plug f)
    (fun h => ((Axes.mem_moved W _).mp h).1 rfl) y
  obtain ⟨t, ht, ht'⟩ := (hγ i).2
  obtain ⟨p, a, ha⟩ := ht' y
  have h := ha o 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ht.center] at h
  have hconv : RunConv (u.plug f) o.cHom z ((γ i).1 y) := by
    refine (hw.marking h₀ f hf ?_ ?_ h hy hr).1
    · intro j hj
      have hj' := ((Axes.mem_moved W j).mp hj).1
      simp [pin, hj', he' j hj', e]
    · intro j hj
      rcases Axes.kept W hj with rfl | rfl
      · rw [he]
        exact ⟨le_rfl, fun _ => rfl⟩
      · rw [he' (some 0) (by simp)]
        exact ⟨hs, fun hp => by simp [pin] at hp⟩
  exact ⟨hconv, (hconv.value hy).1⟩

section Corrected

variable {k X A F G V H : Type} [CommRing k] [Field F] [CommRing G]
    [Algebra (MvPolynomial (X ⊕ I) k) G] [Fintype X] [Fintype A]
    {qa : G →+* qbar} (l : Lift k qa (some : X ⊕ I → Option (X ⊕ I)))
    (π : S.A →+* G)
    (U : Control l.map (π ∘ W.u)) (B : Control (marked W (qa.comp π)) W.u)
    {ψ : F →+* qbar} {v : Emb qbar} {p : Nat.Primes} {b : ℕ}
    (P : Rule ψ v p b) [Fintype H] {a : ℕ} {N L : ℝ}
    (weight : V → ℕ) (c : ℕ) (chart : Chart ψ V H a N L) (y : H → Small ψ v P.t b)
    {z₀ : A → completedAt o.base}

/-- One nonzero auxiliary tuple works simultaneously for every lift
at the prescribed depth. The controls and ink may vary with the lift. -/
theorem Corrected.common_marks (hE : ∀ x, ψ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+)
    (t : A) (err : X → A) (n : ℕ) (index : X → V) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
    (θ : completedAt o.base) (x : X → completedAt o.base)
    (hL : 0 ≤ L) (ho : o.base = some p) {r R₀ k₀ ε : ℝ}
    (h : Corrected p c n R₀ k₀ ε (o.cHom.comp ψ)
      (P.arc weight c chart y ∘ index) t err eA θ x z₀) :
    let u := Axes.arc P weight c chart y E eA e t err n index δ hE hd
    ∃ b : J → completedAt o.base, (∀ j, b j ≠ 0) ∧
      (∀ i, Absolute o.cHom (Sum.elim z₀ b) (u.val i)) ∧
      ∀ {qa : G →+* qbar} (l : Lift k qa (some : X ⊕ I → Option (X ⊕ I)))
        (U : Control l.map (π ∘ W.u)) (B : Control (marked W (qa.comp π)) W.u) {w : Ink W.Var},
        chartDepth W.Var (B.slope o) 0 ≤ r → chartDepth (X ⊕ I) (U.slope o) r ≤ R₀ →
        w.s o < r →
      let s := u.plug (l.increments W π)
      (∀ x, Absolute o.cHom (Sum.elim z₀ b) (l.read u x)) ∧
      (∀ x, Absolute o.cHom (Sum.elim z₀ b) (s.run (W.baseSeries (qa.comp π) x))) ∧
      ∀ {Y : Type} {M : MarkedChart S} {R : Route S Y} {γ : R.Markings M W},
        Lit w R γ → ∀ i y, RunConv s o.cHom (Sum.elim z₀ b) ((γ i).1 y) ∧
          Absolute o.cHom (Sum.elim z₀ b) (s.run ((γ i).1 y)) := by
  intro u
  obtain ⟨ρ, hp, hρ⟩ := NormedField.exists_norm_lt (completedAt o.base)
    (lt_min (lt_min (Real.exp_pos (-R₀)) (Real.exp_pos (-r))) zero_lt_one)
  obtain ⟨ha, hb⟩ := lt_min_iff.mp hρ
  obtain ⟨hρ₀, hρr⟩ := lt_min_iff.mp ha
  have hs := fun i : I =>
    (pow_le_of_le_one (norm_nonneg ρ) hb.le (e (δ i)).ne_zero).trans hρ₀.le
  have h₀ : Within o (Sum.elim z₀ (fun _ : J => ρ)) u R₀ :=
    arc_within P weight c chart y hE eA e t err n index δ hd hL ho _
      h.small h.scale h.bound hs
  refine ⟨fun _ => ρ, fun _ => norm_pos_iff.mp hp, fun i => (h₀ i).1, ?_⟩
  intro qa l U B w hB hU hw s
  have hf : Within o (Sum.elim z₀ (fun _ : J => ρ)) u (chartDepth (X ⊕ I) (U.slope o) r) :=
    fun i => ⟨(h₀ i).1, (h₀ i).2.trans (Real.exp_le_exp.mpr (neg_le_neg hU))⟩
  obtain ⟨hh, hg⟩ := U.both_absolute W l π u B o _ ((w.s.nonneg o).trans hw.le) hB hf
    hρr.le hρr.le
  have he : (inferInstance : DecidableEq (A ⊕ J)) =
      (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  refine ⟨hh, ?_, ?_⟩
  · intro x
    let test (dec : DecidableEq (A ⊕ J)) : Prop :=
      letI := dec
      Absolute o.cHom (Sum.elim z₀ (fun _ : J => ρ)) (s.run (W.baseSeries (qa.comp π) x))
    exact (congrArg test he).mpr (hg x)
  intro Y M R γ hγ i a
  let test (dec : DecidableEq (A ⊕ J)) : Prop :=
    letI := dec
    RunConv s o.cHom (Sum.elim z₀ (fun _ : J => ρ)) ((γ i).1 a) ∧
      Absolute o.cHom (Sum.elim z₀ (fun _ : J => ρ)) (s.run ((γ i).1 a))
  exact (congrArg test he).mpr (marks_of_within hf hw (l.increments W π)
    (U.increments_bound W l π o) hρr.le (norm_pos_iff.mp hp) hρr.le hγ i a)

/-- On the actual corrected roots, one nonzero common tuple works on
both chart rings and every marking at this level. It is independent of
the subsequent choices of units, vertices and functions. -/
theorem Corrected.marks (hE : ∀ x, ψ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+)
    (t : A) (err : X → A) (n : ℕ) (index : X → V) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
    (θ : completedAt o.base) (x : X → completedAt o.base)
    (hL : 0 ≤ L) (ho : o.base = some p) {r R₀ k₀ ε : ℝ}
    (hB : chartDepth W.Var (B.slope o) 0 ≤ r)
    (hU : chartDepth (X ⊕ I) (U.slope o) r ≤ R₀)
    (hw : w.s o < r)
    (h : Corrected p c n R₀ k₀ ε (o.cHom.comp ψ)
      (P.arc weight c chart y ∘ index) t err eA θ x z₀) :
    let u := Axes.arc P weight c chart y E eA e t err n index δ hE hd
    let s := u.plug (l.increments W π)
    ∃ b : J → completedAt o.base, (∀ j, b j ≠ 0) ∧
      (∀ i, Absolute o.cHom (Sum.elim z₀ b) (u.val i)) ∧
      (∀ x, Absolute o.cHom (Sum.elim z₀ b) (l.read u x)) ∧
      (∀ x, Absolute o.cHom (Sum.elim z₀ b) (s.run (W.baseSeries (qa.comp π) x))) ∧
      ∀ {Y : Type} {M : MarkedChart S} {R : Route S Y} {γ : R.Markings M W},
        Lit w R γ → ∀ i y, RunConv s o.cHom (Sum.elim z₀ b) ((γ i).1 y) ∧
          Absolute o.cHom (Sum.elim z₀ b) (s.run ((γ i).1 y)) := by
  obtain ⟨b, hb, hf, hall⟩ := Corrected.common_marks (k := k) (W := W) (r := r) π P
    weight c chart y hE eA e t err n index δ hd θ x hL ho h
  exact ⟨b, hb, hf, hall l U B hB hU hw⟩

end Corrected

end SectionConjecture.LogBound.LocalSplitting.Receiver
