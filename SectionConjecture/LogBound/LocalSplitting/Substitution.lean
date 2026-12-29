import SectionConjecture.LogBound.Specialize.Run
import SectionConjecture.LogBound.Specialize.Basic
import SectionConjecture.LogBound.MovingGates.Eval
import SectionConjecture.LogBound.MovingGates.Substituted
import SectionConjecture.LogBound.FourierPump.LocalEval

/-!
# The common argument after specializing the time and error roots

Proof-InternalSpecialization §1 (`trmark.tex` l.119–140 and 257–267): on the split
neighbourhood the arc calculation uses the argument `x_a(t, e, Δ) = Q_a(t, e) + ξ_A(Δ)` and the
common calculation the argument `x_b(Δ) = Q_ϖ + ξ_A(Δ)`, with `Q_a(t*, e*) = Q_ϖ`. So putting the
time root and the error roots equal to `(t*, e*)` turns the arc argument into the common one, on
the small displacement disk and at every phased argument of the Fourier conjugation, with the
same cusp root. Here this is proved for the moving leaf gates at a finite place.

The two arguments are substitutions of the chart coordinates `V` (`MovingGates.Substituted`):
`s : Subst V (A ⊕ B) qbar` for the arc, where `A` are the time root and the error roots and `B`
the common variables (the displacement, the sampling variable and the cusp root), and
`s' : Subst V B qbar` for the common argument. `Q_a(t*, e*) = Q_ϖ` is the hypothesis that
specializing the `A`-variables at `a = (t*, e*)` (`Specialize.spec`) turns each series of `s`
into the one of `s'`, with the same kept variables.

* `absolute_congr_norm`, `RunConv.of_norm`: absolute convergence and the convergence hypotheses
  `RunConv` of `Specialize.eval_run` depend only on the norms of the coordinates, so they hold at
  every phased argument (`norm_phase`).
* `subPt_sumElim`, `eval_eq_of_spec`: the substituted arc point at `Sum.elim a z` is the
  substituted common point at `z`.
* `phase_comp_sumElim`: the phased arc argument at `(t*, e*, z)` is `(t*, e*)` together with the
  phased common argument at `z`; the phase moves only the sampling variable and the cusp root.
* `absoluteM_gate_subst`, `absoluteM_gate_inv_subst`, `evalM_gate_subst_congr`: moving gates of
  substituted markings converge absolutely, and have equal evaluations when the markings have
  equal values at the substituted points.
* `evalM_phase_gate_subst_eq`: **the evaluated moving identity at every phased argument**, in
  the form of the inputs `eqM` of `FullRows.leafGate_matched`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize

/-! ## Convergence only sees the norms of the coordinates -/

section Norms

variable {L K W : Type*} [Fintype L] [Field K] [NormedField W] {σ : K →+* W} {z z' : L → W}

/-- The norms of the terms of a series depend only on the norms of the coordinates. -/
theorem norm_term_congr (h : ∀ j, ‖z j‖ = ‖z' j‖) (g : Puiseux L K) (i : L → ℤ) :
    ‖term σ z g i‖ = ‖term σ z' g i‖ := by
  have hz : (fun j => ‖z j‖) = fun j => ‖z' j‖ := funext h
  rw [term, term, norm_mul, norm_mul, norm_mon_eq_mon_norm, norm_mon_eq_mon_norm, hz]

omit [Fintype L] in
theorem eq_zero_congr_norm (h : ∀ j, ‖z j‖ = ‖z' j‖) (j : L) : z j = 0 ↔ z' j = 0 := by
  rw [← norm_eq_zero, h j, norm_eq_zero]

/-- Absolute convergence depends only on the norms of the coordinates. -/
theorem absolute_congr_norm {g : Puiseux L K} (h : ∀ j, ‖z j‖ = ‖z' j‖) (hg : Absolute σ z g) :
    Absolute σ z' g where
  regular i hi j hj := hg.regular i hi j ((eq_zero_congr_norm h j).mpr hj)
  summable := hg.summable.congr fun i => norm_term_congr h g i

end Norms

/-! ## The phased arguments -/

section Phase

variable {J W : Type} [DecidableEq J] [NormedField W] (js jc : J) (n d : ℕ)

/-- Phasing by roots of unity keeps the norms of the coordinates. -/
theorem norm_phase {ω θ : W} (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) (z : J → W) (u : Fin n) (b : Fin d)
    (j : J) : ‖FourierPump.phase js jc n d ω θ z u b j‖ = ‖z j‖ := by
  simp only [FourierPump.phase, norm_mul]
  split_ifs <;> simp [hω, hθ]

variable {A B J' : Type} [DecidableEq J'] (js' jc' : J')

/-- **The phased arc argument.** If the arc variables `A ⊕ B` sit in `J` by `ψ`, the
`A`-variables (the time and error roots) with the values `a` and away from the sampling variable
and the cusp root, and the `B`-variables as the common variables sit in `J'` by `ψ'`, then the
phased arc argument is `a` together with the phased common argument. -/
theorem phase_comp_sumElim (ω θ : W) {y : J → W} {y' : J' → W} {a : A → W} {ψ : A ⊕ B → J}
    {ψ' : B → J'} (ha : ∀ x, y (ψ (.inl x)) = a x) (hb : ∀ i, y (ψ (.inr i)) = y' (ψ' i))
    (hsA : ∀ x, ψ (.inl x) ≠ js) (hcA : ∀ x, ψ (.inl x) ≠ jc)
    (hs : ∀ i, ψ (.inr i) = js ↔ ψ' i = js') (hc : ∀ i, ψ (.inr i) = jc ↔ ψ' i = jc')
    (u : Fin n) (b : Fin d) :
    FourierPump.phase js jc n d ω θ y u b ∘ ψ =
      Sum.elim a (FourierPump.phase js' jc' n d ω θ y' u b ∘ ψ') := by
  funext x
  cases x with
  | inl x => simp [FourierPump.phase, ha, hsA x, hcA x]
  | inr i => simp [FourierPump.phase, hb, hs i, hc i]

end Phase

/-! ## The convergence hypotheses of the substitution -/

section Run

variable {V I K : Type} {W : Type*} [Field K] [NormedField W] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] (s : Subst V I K) (σ : K →+* W)

/-- The convergence hypotheses of `Specialize.eval_run` for the series `f` at the point `z`: the
substituted series converge absolutely, the kept exponents are regular where `z` vanishes, and
the majorant series converges. -/
structure RunConv (z : I → W) (f : Puiseux V K) : Prop where
  U : ∀ j ∈ s.moved, Absolute σ z (s.U j)
  reg : ∀ i ∈ f.support, ∀ j, j ∉ s.moved → z (s.ι j) = 0 → 0 ≤ i j
  maj : Summable fun i => ‖σ (f.coeff i)‖ * mon (majPt s σ z) i

variable {s σ}

omit [Fintype V] [DecidableEq I] in
/-- The majorant point depends only on the norms of the coordinates. -/
theorem majPt_congr_norm {z z' : I → W} (h : ∀ j, ‖z j‖ = ‖z' j‖) :
    majPt s σ z = majPt s σ z' := by
  funext j
  simp only [majPt]
  split_ifs
  · exact tsum_congr fun a => norm_term_congr h _ a
  · exact h _

omit [DecidableEq I] in
/-- The convergence hypotheses depend only on the norms of the coordinates. -/
theorem RunConv.of_norm {z z' : I → W} {f : Puiseux V K} (h : ∀ j, ‖z j‖ = ‖z' j‖)
    (hf : RunConv s σ z f) : RunConv s σ z' f where
  U j hj := absolute_congr_norm h (hf.U j hj)
  reg i hi j hj h0 := hf.reg i hi j hj ((eq_zero_congr_norm h _).mpr h0)
  maj := by
    rw [← majPt_congr_norm h]
    exact hf.maj

/-- Under the convergence hypotheses the substituted series converges absolutely at `z`, with the
value of `f` at the substituted point (`Specialize.eval_run`). -/
theorem RunConv.value [CompleteSpace W] {z : I → W} {f : Puiseux V K} (hf : f ∈ s.Rooted)
    (hc : RunConv s σ z f) :
    Absolute σ z (s.run f) ∧ eval σ z (s.run f) = eval σ (subPt s σ z) f :=
  eval_run s f hf hc.U hc.reg hc.maj

end Run

/-! ## The arc point after specializing the time and error roots -/

section Common

variable {V A B K : Type} {W : Type*} [Field K] [NormedField W] [DecidableEq V]
  [Fintype A] [Fintype B] (σ : K →+* W) (a : A → W)

omit [Fintype A] in
/-- Evaluating a series with mapped coefficients. -/
theorem eval_up (z : B → W) (g : Puiseux B K) : eval (RingHom.id W) z (up σ g) = eval σ z g :=
  tsum_congr fun i => by rw [term, term, coeff_up, RingHom.id_apply]

/-- If specializing the `A`-variables of `f` at `a` gives `g`, the value of `f` at `(a, z)` is the
value of `g` at `z`. -/
theorem eval_eq_of_spec [CompleteSpace W] {f : Puiseux (A ⊕ B) K} {g : Puiseux B K}
    (h : spec σ a f = up σ g) {z : B → W} (hf : Absolute σ (Sum.elim a z) f) :
    eval σ (Sum.elim a z) f = eval σ z g := by
  rw [← eval_spec hf, h, eval_up]

/-- **The substituted arc point is the substituted common point** once the moved series agree
at `(a, z)` and the kept variables are the common ones. -/
theorem subPt_sumElim (s : Subst V (A ⊕ B) K) (s' : Subst V B K) (hm : s.moved = s'.moved)
    (hι : ∀ v, v ∉ s.moved → s.ι v = .inr (s'.ι v)) {z : B → W}
    (hU : ∀ v ∈ s.moved, eval σ (Sum.elim a z) (s.U v) = eval σ z (s'.U v)) :
    subPt s σ (Sum.elim a z) = subPt s' σ z := by
  funext v
  simp only [subPt, ← hm]
  split_ifs with hv
  · exact hU v hv
  · rw [hι v hv, Sum.elim_inr]

end Common

/-! ## The moving gates of substituted markings -/

section Gate

variable {V I I' : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype I'] [DecidableEq I'] {W : Type} [NormedField W] [CompleteSpace W] (σ : qbar →+* W)
  {S : Bottom} {M : MarkedChart S} {L : Type} [Fintype L] [DecidableEq L]
  (ρ : M.G → Equiv.Perm L) (D m : ℕ) {q : ℕ} (shear : Fin (q + 1) → Equiv.Perm L)

/-- The substituted markings converge absolutely under the convergence hypotheses. -/
theorem absolute_substMarking (s : Subst V I qbar)
    {γ : Fin (q + 1) → (M.F.A →+* Puiseux V qbar)} (hγ : ∀ i f, γ i f ∈ s.Rooted) {z : I → W}
    (hc : ∀ i f, RunConv s σ z (γ i f)) (i : Fin (q + 1)) (f : M.F.A) :
    Absolute σ z (substMarking s (γ i) (hγ i) f) := by
  rw [substMarking_apply]
  exact ((hc i f).value (hγ i f)).1

/-- The moving gate of substituted markings converges absolutely. -/
theorem absoluteM_gate_subst (s : Subst V I qbar)
    {γ : Fin (q + 1) → (M.F.A →+* Puiseux V qbar)} (hγ : ∀ i f, γ i f ∈ s.Rooted) {z : I → W}
    (hc : ∀ i f, RunConv s σ z (γ i f)) :
    AbsoluteM σ z (gate HahnSeries.C ρ D m shear fun i => substMarking s (γ i) (hγ i)).val :=
  absoluteM_gate σ z ρ D m shear (absolute_substMarking σ s hγ hc)

/-- The inverse moving gate of substituted markings converges absolutely. -/
theorem absoluteM_gate_inv_subst (s : Subst V I qbar)
    {γ : Fin (q + 1) → (M.F.A →+* Puiseux V qbar)} (hγ : ∀ i f, γ i f ∈ s.Rooted) {z : I → W}
    (hc : ∀ i f, RunConv s σ z (γ i f)) :
    AbsoluteM σ z (gate HahnSeries.C ρ D m shear fun i => substMarking s (γ i) (hγ i))⁻¹.val :=
  absoluteM_gate_inv σ z ρ D m shear (absolute_substMarking σ s hγ hc)

/-- **Moving gates of substituted markings have equal evaluations** when the markings have equal
values at the substituted points. The chart variables, the substitutions and the markings may
differ on the two sides. -/
theorem evalM_gate_subst_congr {V' : Type} [Fintype V'] [DecidableEq V'] (s : Subst V I qbar)
    (s' : Subst V' I' qbar) {γ : Fin (q + 1) → (M.F.A →+* Puiseux V qbar)}
    {γ' : Fin (q + 1) → (M.F.A →+* Puiseux V' qbar)} (hγ : ∀ i f, γ i f ∈ s.Rooted)
    (hγ' : ∀ i f, γ' i f ∈ s'.Rooted) {z : I → W} {z' : I' → W}
    (hc : ∀ i f, RunConv s σ z (γ i f)) (hc' : ∀ i f, RunConv s' σ z' (γ' i f))
    (h : ∀ i f, eval σ (subPt s σ z) (γ i f) = eval σ (subPt s' σ z') (γ' i f)) :
    evalM σ z (gate HahnSeries.C ρ D m shear fun i => substMarking s (γ i) (hγ i)).val =
      evalM σ z' (gate HahnSeries.C ρ D m shear fun i => substMarking s' (γ' i) (hγ' i)).val := by
  have he : evalMarkings σ z (absolute_substMarking σ s hγ hc) =
      evalMarkings σ z' (absolute_substMarking σ s' hγ' hc') := by
    funext i
    ext f
    rw [evalMarkings_apply, evalMarkings_apply, substMarking_apply, substMarking_apply,
      ((hc i f).value (hγ i f)).2, ((hc' i f).value (hγ' i f)).2, h]
  rw [evalM_gate σ z ρ D m shear (absolute_substMarking σ s hγ hc),
    evalM_gate σ z' ρ D m shear (absolute_substMarking σ s' hγ' hc'), he]

/-- **The evaluated moving identity at every phased argument.** The moving gate of the markings
`γ` substituted at the arc argument `s` (variables `A ⊕ B`) and at the common argument `s'`
(variables `B`), with `spec σ a (s.U v) = up σ (s'.U v)`: at the leaf tuples `y` and `y'`, which
agree on the common variables and give the time and error roots the values `a`, the two gates
have the same evaluation at every phased argument, for the same cusp determination `θ = θ'`.
This is the input `eqM` of `FullRows.leafGate_matched`. The convergence is only assumed at the
unphased tuples. -/
theorem evalM_phase_gate_subst_eq {A B J J' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [DecidableEq J] [DecidableEq J'] (s : Subst V (A ⊕ B) qbar)
    (s' : Subst V B qbar) (hm : s.moved = s'.moved)
    (hι : ∀ v, v ∉ s.moved → s.ι v = .inr (s'.ι v)) {a : A → W}
    (hspec : ∀ v ∈ s.moved, spec σ a (s.U v) = up σ (s'.U v))
    {γ : Fin (q + 1) → (M.F.A →+* Puiseux V qbar)} (hγ : ∀ i f, γ i f ∈ s.Rooted)
    (hγ' : ∀ i f, γ i f ∈ s'.Rooted) (js jc : J) (js' jc' : J') (n d : ℕ) {ω θ θ' : W}
    (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) (hθθ : θ = θ') {y : J → W} {y' : J' → W} {ψ : A ⊕ B → J}
    {ψ' : B → J'} (ha : ∀ x, y (ψ (.inl x)) = a x) (hb : ∀ i, y (ψ (.inr i)) = y' (ψ' i))
    (hsA : ∀ x, ψ (.inl x) ≠ js) (hcA : ∀ x, ψ (.inl x) ≠ jc)
    (hs : ∀ i, ψ (.inr i) = js ↔ ψ' i = js') (hc : ∀ i, ψ (.inr i) = jc ↔ ψ' i = jc')
    (hconv : ∀ i f, RunConv s σ (y ∘ ψ) (γ i f)) (hconv' : ∀ i f, RunConv s' σ (y' ∘ ψ') (γ i f))
    (u : Fin n) (b : Fin d) :
    evalM σ (FourierPump.phase js jc n d ω θ y u b ∘ ψ)
        (gate HahnSeries.C ρ D m shear fun i => substMarking s (γ i) (hγ i)).val =
      evalM σ (FourierPump.phase js' jc' n d ω θ' y' u b ∘ ψ')
        (gate HahnSeries.C ρ D m shear fun i => substMarking s' (γ i) (hγ' i)).val := by
  subst hθθ
  have hpt := phase_comp_sumElim js jc n d js' jc' ω θ ha hb hsA hcA hs hc u b
  have hn (j : A ⊕ B) : ‖(y ∘ ψ) j‖ = ‖(FourierPump.phase js jc n d ω θ y u b ∘ ψ) j‖ :=
    (norm_phase js jc n d hω hθ y u b (ψ j)).symm
  have hn' (j : B) : ‖(y' ∘ ψ') j‖ = ‖(FourierPump.phase js' jc' n d ω θ y' u b ∘ ψ') j‖ :=
    (norm_phase js' jc' n d hω hθ y' u b (ψ' j)).symm
  have hca : ∀ i f, RunConv s σ (Sum.elim a (FourierPump.phase js' jc' n d ω θ y' u b ∘ ψ'))
      (γ i f) := fun i f => hpt ▸ (hconv i f).of_norm hn
  have hcb : ∀ i f, RunConv s' σ (FourierPump.phase js' jc' n d ω θ y' u b ∘ ψ') (γ i f) :=
    fun i f => (hconv' i f).of_norm hn'
  rw [hpt]
  refine evalM_gate_subst_congr σ ρ D m shear s s' hγ hγ' hca hcb fun i f => ?_
  rw [subPt_sumElim σ a s s' hm hι fun v hv => eval_eq_of_spec σ a (hspec v hv)
    ((hca i f).U v hv)]

end Gate

end SectionConjecture.LogBound.LocalSplitting
