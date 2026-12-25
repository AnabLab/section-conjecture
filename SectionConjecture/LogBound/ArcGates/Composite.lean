import SectionConjecture.LogBound.ArcGates.Monomials
import SectionConjecture.LogBound.FullRows.Combine

/-!
# The two final arc steps as one composite on two fresh mode slots

trchoice §23.1 item 3, `pocode.tex` l.98–105 and l.222–242, `pojunction.tex` l.128–130: the
moving object's last gate contains the two final arc transports `D_e = T₂ T₁`. They are built
on **one** underlying label register `Λ`, with the same translation `T`, the same root of unity
`ζ` (order `N`) and the same middle endpoint (`midCentre`). The code of the second step extends
that of the first (`stored_arcGates`). They do **not** act on independent copies of the labels.
Each step has its own fresh mode slot, even when the two cutoffs coincide:

* `T₁` (cutoff `D`) acts on `Λ × Fin D`, and is the identity on the second slot `Fin E`;
* `T₂` (cutoff `E`) acts on `Λ × Fin E`, and is the identity on the first slot `Fin D`
  (`slotSwap` moves it there).

The composite `arcPairUnit = T₂ · T₁` on `(Λ × Fin D) × Fin E` is the shape of
`TerminalFrames.actual` and `ArcGates.evaluated_pair`: there `T₂` acts on `Fin E × Fin D × Λ`
through the label action `extend p D`, which fixes the first slot, and the composite is
`T₂ · (1_E ⊗ T₁)`. The first Taylor slot is never reused for the second step.

* `upU_arcPairUnit`: carrying along `φ` commutes with the construction.
* `Stored.arcPair`: if both steps are stored, so is the composite, for the merged budget.
  `Stored.arcPair_wired` gives the same after one positioning of the whole composite,
  `glReindex eS (glTens (·, 1))`, in a larger register.
* `stored_arcPairUnit_of_ramp`: the composite of the two final arc gates from the exponent data
  (`stored_arcGateOne_of_ramp` with cutoff `D` and code `A`, `stored_arcGateTwo_of_ramp` with
  cutoff `E` and code `A ⊕ B'`), stored for `s.merge s`.
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open ScalarGates FullRows
open Groups (glTens glReindex)
open Equiv (Perm)

set_option autoImplicit false

/-- The slot exchange `(Λ × Fin E) × Fin D ≃ (Λ × Fin D) × Fin E`: it puts a step acting on
`Λ × Fin E` into the second mode slot, next to the first slot `Fin D`. -/
def slotSwap (Λ : Type) (D E : ℕ) : (Λ × Fin E) × Fin D ≃ (Λ × Fin D) × Fin E :=
  (Equiv.prodAssoc Λ (Fin E) (Fin D)).trans
    ((Equiv.prodCongr (Equiv.refl Λ) (Equiv.prodComm (Fin E) (Fin D))).trans
      (Equiv.prodAssoc Λ (Fin D) (Fin E)).symm)

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {N : ℕ} [NeZero N]
  {A₁ A₂ Λ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂] [Fintype Λ]
  [DecidableEq Λ]

/-- **The composite of the two final arc steps** on two fresh mode slots: the first step
`T₁ = T_{pm}` (cutoff `D`, code `P₁`) on `Λ × Fin D`, then the second step `T₂ = T_{mq}`
(cutoff `E`, code `P₂`) on `Λ × Fin E`. They share the label register `Λ`, the translation
`T`, the root of unity `ζ` and the middle endpoint `m`. -/
def arcPairUnit (D E : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {P₁ : (A₁ × ZMod N → ZMod N) → Perm Λ} (hP₁ : ∀ d d', P₁ (d + d') = P₁ d * P₁ d')
    {P₂ : (A₂ × ZMod N → ZMod N) → Perm Λ} (hP₂ : ∀ d d', P₂ (d + d') = P₂ d * P₂ d')
    {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d')
    (mon₁ : A₁ → Puiseux L K) (deg₁ : A₁ → ℕ) (mon₂ : A₂ → Puiseux L K) (deg₂ : A₂ → ℕ)
    (p m q : ArcCentre L K) : Air L K ((Λ × Fin D) × Fin E) :=
  glReindex (slotSwap Λ D E) (glTens (arcGateUnit E hζ hP₂ hT mon₂ deg₂ m q, 1)) *
    glTens (arcGateUnit D hζ hP₁ hT mon₁ deg₁ p m, 1)

section Up

variable (D E : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
  {P₁ : (A₁ × ZMod N → ZMod N) → Perm Λ} (hP₁ : ∀ d d', P₁ (d + d') = P₁ d * P₁ d')
  {P₂ : (A₂ × ZMod N → ZMod N) → Perm Λ} (hP₂ : ∀ d d', P₂ (d + d') = P₂ d * P₂ d')
  {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d')
  (mon₁ : A₁ → Puiseux L K) (deg₁ : A₁ → ℕ) (mon₂ : A₂ → Puiseux L K) (deg₂ : A₂ → ℕ)
  (p m q : ArcCentre L K)

/-- Carrying along `φ` commutes with the composite. -/
theorem upU_arcPairUnit (φ : K →+* qbar) :
    upU φ (arcPairUnit D E hζ hP₁ hP₂ hT mon₁ deg₁ mon₂ deg₂ p m q) =
      glReindex (slotSwap Λ D E)
          (glTens (upU φ (arcGateUnit E hζ hP₂ hT mon₂ deg₂ m q), 1)) *
        glTens (upU φ (arcGateUnit D hζ hP₁ hT mon₁ deg₁ p m), 1) := by
  rw [arcPairUnit, map_mul, upU_glReindex, upU_glTens, upU_glTens, map_one, map_one]

/-- **The composite is stored** once both steps are: for the merged budget of the second and the
first step. -/
theorem Stored.arcPair [NumberField K] {φ : K →+* qbar} {e : L → ℕ+} {s₁ s₂ : GrowthBudget K e}
    (h₁ : Stored φ s₁ (upU φ (arcGateUnit D hζ hP₁ hT mon₁ deg₁ p m)))
    (h₂ : Stored φ s₂ (upU φ (arcGateUnit E hζ hP₂ hT mon₂ deg₂ m q))) :
    Stored φ (s₂.merge s₁) (upU φ (arcPairUnit D E hζ hP₁ hP₂ hT mon₁ deg₁ mon₂ deg₂ p m q)) := by
  rw [upU_arcPairUnit]
  have k₁ := h₁.kron (Stored.one (s := 0) (X := Fin E))
  have k₂ := (h₂.kron (Stored.one (s := 0) (X := Fin D))).reindex (slotSwap Λ D E)
  rw [GrowthBudget.merge_zero] at k₁ k₂
  exact k₂.mul k₁

/-- **One positioning of the whole composite**: reindexed, with the identity on the rest `R'`,
into a register `S`, the composite stays stored for the same budget. -/
theorem Stored.arcPair_wired [NumberField K] {φ : K →+* qbar} {e : L → ℕ+}
    {s₁ s₂ : GrowthBudget K e} {R' S : Type} [Fintype R'] [DecidableEq R'] [Fintype S]
    [DecidableEq S] (eS : ((Λ × Fin D) × Fin E) × R' ≃ S)
    (h₁ : Stored φ s₁ (upU φ (arcGateUnit D hζ hP₁ hT mon₁ deg₁ p m)))
    (h₂ : Stored φ s₂ (upU φ (arcGateUnit E hζ hP₂ hT mon₂ deg₂ m q))) :
    Stored φ (s₂.merge s₁) (glReindex eS
      (glTens (upU φ (arcPairUnit D E hζ hP₁ hP₂ hT mon₁ deg₁ mon₂ deg₂ p m q), 1))) := by
  have k := (Stored.arcPair D E hζ hP₁ hP₂ hT mon₁ deg₁ mon₂ deg₂ p m q h₁ h₂).kron
    (Stored.one (s := 0) (X := R'))
  rw [GrowthBudget.merge_zero] at k
  exact k.reindex eS

end Up

/-! ### The two final arc gates from the exponent data -/

section Stored

variable {J : Type} [Fintype J] [NumberField K] {B' : Type} [Fintype B'] [DecidableEq B']
  {A : Type} [Fintype A] [DecidableEq A]
  (φ : K →+* qbar) {e : L → ℕ+} (s : GrowthBudget K e) (D E : ℕ) {ζ : K}
  (hζ : IsPrimitiveRoot ζ N)
  {P : (A × ZMod N → ZMod N) → Perm Λ} (hP : ∀ d d', P (d + d') = P d * P d')
  {P₂ : ((A ⊕ B') × ZMod N → ZMod N) → Perm Λ} (hP₂ : ∀ d d', P₂ (d + d') = P₂ d * P₂ d')
  {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d') (d : ℕ)
  (hdiff : ∀ χ, projector ζ P χ ≠ 0 →
    ∀ a, Radicals.cyclicDifference^[d] (fun b => χ (a, b)) = 0)
  (hdiff₂ : ∀ χ, projector ζ P₂ χ ≠ 0 →
    ∀ a, Radicals.cyclicDifference^[d] (fun b => χ (a, b)) = 0)
  (u : L) {i : A → L → ℤ} (hi : ∀ a, 0 ≤ i a) {iB : B' → L → ℤ} (hiB : ∀ c, 0 ≤ iB c)
  (x : J → K) {b : A → J → ℤ} {bB : B' → J → ℤ} {B : J → ℝ} {deg : A → ℕ} {degB : B' → ℕ}
  {r₀ W : ℝ} (hr₀ : 0 < r₀) (hr : ∀ a, r₀ ≤ rampDeg e u (i a))
  (hrB : ∀ c, r₀ ≤ rampDeg e u (iB c))
  (hb : ∀ a j, |(b a j : ℝ)| ≤ rampDeg e u (i a) * B j)
  (hbB : ∀ c j, |(bB c j : ℝ)| ≤ rampDeg e u (iB c) * B j)
  (hdeg : ∀ a, (deg a : ℝ) ≤ W * rampDeg e u (i a))
  (hdegB : ∀ c, (degB c : ℝ) ≤ W * rampDeg e u (iB c))
  [DecidableEq L] {t : L} {θ ρ c₂ : K} (hρ : ρ ≠ 0) (h1 : 1 + θ ≠ 0) (hc₂ : c₂ ≠ 0)
  (ht : ∀ v σ, 10 * wild v N + log ‖σ (1 + θ)⁻¹‖ ≤ s.h v σ t)
  (hu : ∀ v (σ : K →+* completedAt v),
    rampSlope v N d r₀ W (digitEnvelope B x σ) (arcCentreBound N c₂ ρ v σ) ≤ s.h v σ u)

include hζ hdiff hdiff₂ hi hiB hr₀ hr hrB hb hbB hdeg hdegB h1 ht hu in
/-- **The two final arc steps, as one composite, are stored** (`pocode.tex` l.98–105,
l.222–242). The first step from `2` to `1 + θ − t` has cutoff `D`, code `A` and marked
monomials `arcMon (i a) x (b a)`. The second step from `1 + θ − t` to `1` has cutoff `E` and
extends the code by `B'` (frame `P₂` on `A ⊕ B'`, monomials and degrees `Sum.elim`). They share
the middle root `midCentre e t N θ ρ hρ`, the translation `T` and the label register `Λ`, and
act on the two fresh mode slots `Fin D` and `Fin E`. With the cost hypotheses of the two steps,
the composite is stored for `s.merge s`. -/
theorem stored_arcPairUnit_of_ramp
    (hbo₁ : ∀ v σ, arcGateCost v N A D (10 * wild v N) (log ‖σ c₂⁻¹‖)
      (log ‖σ ρ‖ + infinity v / N) ≤ s.b v σ)
    (hbo₁' : ∀ v σ, arcGateCost v N A D (10 * wild v N) (log ‖σ ρ⁻¹‖ + infinity v / N)
      (log ‖σ c₂‖) ≤ s.b v σ)
    (hbo₂ : ∀ v σ, arcGateCost v N (A ⊕ B') E (10 * wild v N)
      (log ‖σ ρ⁻¹‖ + infinity v / N) 0 ≤ s.b v σ)
    (hbo₂' : ∀ v σ, arcGateCost v N (A ⊕ B') E (10 * wild v N) 0
      (log ‖σ ρ‖ + infinity v / N) ≤ s.b v σ) :
    Stored φ (s.merge s) (upU φ (arcPairUnit D E hζ hP hP₂ hT
      (fun a => arcMon (i a) x (b a)) deg
      (fun a => arcMon (Sum.elim i iB a) x (Sum.elim b bB a)) (Sum.elim deg degB)
      (twoCentre c₂ hc₂) (midCentre e t N θ ρ hρ) oneCentre)) :=
  Stored.arcPair D E hζ hP hP₂ hT _ _ _ _ _ _ _
    (stored_arcGateOne_of_ramp φ s D hζ hP hT d hdiff u hi x hr₀ hr hb hdeg hρ h1 hc₂ ht hu
      hbo₁ hbo₁')
    (stored_arcGateTwo_of_ramp φ s E hζ hP₂ hT d hdiff₂ u (Sum.forall.2 ⟨hi, hiB⟩) x hr₀
      (Sum.forall.2 ⟨hr, hrB⟩) (Sum.forall.2 ⟨hb, hbB⟩) (Sum.forall.2 ⟨hdeg, hdegB⟩) hρ h1 ht
      hu hbo₂ hbo₂')

end Stored

end

end SectionConjecture.LogBound.ArcGates
