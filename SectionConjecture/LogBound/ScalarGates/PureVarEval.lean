import SectionConjecture.LogBound.ScalarGates.PureRoots
import SectionConjecture.LogBound.ScalarGates.ArcEval

/-!
# The evaluated pure step between a constant and an endpoint variable

The pure step `pureVarUnit` of `PureVar.lean` (trchoice.tex l.82–88, pojunction.tex l.159–164)
moves one torus coordinate `i` from the constant root `c` to the ramp root `X_a^{k/e_a}`,
`N k = e_a`. On the arc it is the initial motion of time, from `1` to `X_t^{kₜ/e_t}`, whose
inverse root has a negative exponent, so that it is not an arc gate between two `ArcCentre`s.
On the common list the time moves instead between two constants (from `1` to a root `c_N` of
`θ`), a pure step between two centres, not this one.

Here the evaluated step is identified with the relative port of `RelativeRun.lean`, for a code
`c₀` with no active monomial in `i` (for instance the code `0`, `active_zero`), so that the
gate has no sheets:

* `pureVarUnit_eq_relPort`: at every place and for every tame absolute value, the evaluated step
  is `relPort A A.left A.right`, if `A` starts at `ι(σ c)`, ends at `ι(z_a^k)` and carries the
  generator `ι(σ ζ)`, with `z_a ≠ 0`. No slope, radius or cost condition: the two roots
  converge everywhere (`arcRootsConverge_constUnit`, `arcRootsConverge_rampRoot`).
* `pureVarUnit_inv_eq_relPort`: the same for the step back from `X_a` to `c^N`.
* `pureArcGate_eq_relPort`: the pure step between two centres of the J run (the arc gate with
  no marked monomials over `PEmpty`, as on the common list from `1` to `c_N`) is the relative
  port for the same code `c₀`, if both roots and their inverses converge absolutely at `z`
  (`arcGate_congr_isEmpty` replaces the empty set of marked monomials by that of `c₀`).

The time root `ι(z_t^{kₜ})` at the end of the step is the one that the shared ramp step with the
stationary time coordinate (`MixedEval.lean`, `mixedGate_eq_relPort`) reads at the start of the
ramp; that both use the same root is a hypothesis of the run, not derived here.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open ArcGates TorusActions TorusCovariance
open Equiv (Perm)
open scoped Kronecker

/-- The code `0` has no active monomial. -/
theorem active_zero (S : Shape) (i : S.Q) : S.active (0 : S.Code) i = ∅ := by
  rw [Shape.active, Finset.filter_eq_empty_iff]
  intro u hu
  obtain ⟨o, j, h⟩ := S.mem_support.mp hu
  simp at h

section Congr

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {N : ℕ} [NeZero N] {Λ : Type}
  [Fintype Λ] [DecidableEq Λ]

/-- With no marked monomials, the arc gate depends neither on the (empty) set of marked
monomials nor on its sheet action. -/
theorem arcGate_congr_isEmpty {ζ : K} (hζ : IsPrimitiveRoot ζ N) {A A' : Type} [Fintype A]
    [DecidableEq A] [IsEmpty A] [Fintype A'] [DecidableEq A'] [IsEmpty A']
    {P : (A × ZMod N → ZMod N) → Perm Λ} (hP : ∀ d d', P (d + d') = P d * P d')
    {P' : (A' × ZMod N → ZMod N) → Perm Λ} (hP' : ∀ d d', P' (d + d') = P' d * P' d')
    (T : (Unit → ZMod N) → Perm Λ) (D : ℕ) (mon : A → Puiseux L K) (deg : A → ℕ)
    (mon' : A' → Puiseux L K) (deg' : A' → ℕ) (p q : ArcCentre L K) :
    arcGate D ζ P T mon deg p q = arcGate D ζ P' T mon' deg' p q := by
  simp only [arcGate, arcPhi, arcPsi, arcFrame, arcFrameInv, monomialFrame_of_isEmpty hζ hP,
    monomialFrame_of_isEmpty hζ hP', monomialFrameInv_of_isEmpty hζ hP,
    monomialFrameInv_of_isEmpty hζ hP', one_mul, mul_one]

end Congr

section Eval

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {W : Type}
  [NormedField W] [CompleteSpace W] {σ : K →+* W} {z : L → W} (ι : W →+* ℂ)
  {S : Shape} {n : ℕ} [NeZero n] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : GL S.Wire (ZMod n) →* Perm Λ) (ν : AbsoluteValue ℂ ℝ) {c₀ : S.Code} {i : S.Q}
  {y y' : S.Q → ℂˣ}

omit [DecidableEq L] [CharZero K] [CompleteSpace W] in
theorem eval_constUnit (c : Kˣ) :
    eval σ z ((constUnit L c : (Puiseux L K)ˣ) : Puiseux L K) = σ c :=
  eval_C _

omit [DecidableEq L] [CharZero K] [CompleteSpace W] in
theorem eval_rampRoot_eq [DecidableEq L] (a : L) (k : ℤ) :
    eval σ z ((rampRoot a k : (Puiseux L K)ˣ) : Puiseux L K) = z a ^ k := by
  show eval σ z (HahnSeries.single (Pi.single a k) (1 : K)) = _
  rw [eval_single, map_one, one_mul, mon, Finset.prod_eq_single a]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zpow_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **The evaluated pure step from a constant to an endpoint variable is the relative port**
`relPort A A.left A.right`, for a code `c₀` with no active monomial in the moving coordinate
`i`: at every place, for a tame absolute value `ν`, if `A` starts at the constant root
`ι(σ c)`, ends at the value `ι(z_a^k)` of the ramp root `X_a^{k/e_a}` (`n k = e_a`, `z_a ≠ 0`)
and carries the generator `ι(σ ζ)`. -/
theorem pureVarUnit_eq_relPort (hc₀ : S.active c₀ i = ∅) (hv : Radicals.Tame n ν) (D : ℕ)
    (A : Route n i y y') {ζ : K} (hζn : IsPrimitiveRoot ζ n) (e : L → ℕ+) (c : Kˣ) {a : L}
    {k : ℤ} (hk : (n : ℤ) * k = e a) (hza : z a ≠ 0) (hζ : ι (σ ζ) = A.left.ζ)
    (hra : ι (σ c) = A.left.r i) (hrb : ι (z a ^ k) = A.right.r i) :
    ((evalM σ z (pureVarUnit e D hζn (translationAction_add pc i) c a k :
        Matrix (Λ × Fin D) (Λ × Fin D) (Puiseux L K))).map ι).reindex
        (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) =
      (A.relPort pc ν c₀ D A.left A.right : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) := by
  have : IsEmpty (S.active c₀ i) := ⟨fun u => by simpa [hc₀] using u.2⟩
  have hsmall : ∀ x : S.Q → ℂˣ, Small ν c₀ i x := fun x u hu => by simp [hc₀] at hu
  refine eq_relPort_of_basic pc A ?_
  change ((evalM σ z (pureInGate e D ζ (translationAction pc i) c a k)).map ι).reindex _ _ * _ = _
  rw [pureInGate_eq_arc hζn (sheetAction_add pc c₀ i) (translationAction pc i) e D c hk
    (fun u => isEmptyElim u) (fun u => isEmptyElim u)]
  exact arcGate_basic_of_units ι pc ν c₀ D A (fun u => isEmptyElim u) (fun u => isEmptyElim u)
    (arcRootsConverge_constUnit σ z ζ c _ _) (arcRootsConverge_rampRoot σ z k hza)
    (fun u => isEmptyElim u) hv (hsmall y) (hsmall y') hζ
    (by rw [eval_constUnit]; exact hra) (by rw [eval_rampRoot_eq]; exact hrb)
    (fun u => isEmptyElim u) (fun u => isEmptyElim u) (fun u => isEmptyElim u)

/-- **The evaluated pure step back from an endpoint variable to a constant is the relative
port**, under the hypotheses of `pureVarUnit_eq_relPort` with the two ends exchanged. -/
theorem pureVarUnit_inv_eq_relPort (hc₀ : S.active c₀ i = ∅) (hv : Radicals.Tame n ν) (D : ℕ)
    (A : Route n i y y') {ζ : K} (hζn : IsPrimitiveRoot ζ n) (e : L → ℕ+) (c : Kˣ) {a : L}
    {k : ℤ} (hk : (n : ℤ) * k = e a) (hza : z a ≠ 0) (hζ : ι (σ ζ) = A.left.ζ)
    (hra : ι (z a ^ k) = A.left.r i) (hrb : ι (σ c) = A.right.r i) :
    ((evalM σ z (↑(pureVarUnit e D hζn (translationAction_add pc i) c a k)⁻¹ :
        Matrix (Λ × Fin D) (Λ × Fin D) (Puiseux L K))).map ι).reindex
        (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) =
      (A.relPort pc ν c₀ D A.left A.right : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) := by
  have : IsEmpty (S.active c₀ i) := ⟨fun u => by simpa [hc₀] using u.2⟩
  have hsmall : ∀ x : S.Q → ℂˣ, Small ν c₀ i x := fun x u hu => by simp [hc₀] at hu
  refine eq_relPort_of_basic pc A ?_
  change ((evalM σ z (pureOutGate e D ζ (translationAction pc i) c a k)).map ι).reindex _ _ * _ = _
  rw [pureOutGate_eq_arc hζn (sheetAction_add pc c₀ i) (translationAction pc i) e D c hk
    (fun u => isEmptyElim u) (fun u => isEmptyElim u)]
  exact arcGate_basic_of_units ι pc ν c₀ D A (fun u => isEmptyElim u) (fun u => isEmptyElim u)
    (arcRootsConverge_rampRoot σ z k hza) (arcRootsConverge_constUnit σ z ζ c _ _)
    (fun u => isEmptyElim u) hv (hsmall y) (hsmall y') hζ
    (by rw [eval_rampRoot_eq]; exact hra) (by rw [eval_constUnit]; exact hrb)
    (fun u => isEmptyElim u) (fun u => isEmptyElim u) (fun u => isEmptyElim u)

omit [DecidableEq L] in
/-- **The evaluated pure step between two centres is the relative port** (for instance the time
on the common list, from `1` to a constant root `c_N` of `θ`): the arc gate with no marked
monomials of the J run, from `p.root^n` to `q.root^n`, for a code `c₀` with no active monomial in
`i`, at every place, for a tame absolute value `ν`, if both roots and their inverses converge
absolutely at `z` and `A` starts at `ι(p.root(z))`, ends at `ι(q.root(z))` and carries the
generator `ι(σ ζ)`. -/
theorem pureArcGate_eq_relPort (hc₀ : S.active c₀ i = ∅) (hv : Radicals.Tame n ν) (D : ℕ)
    (A : Route n i y y') {ζ : K} (hζn : IsPrimitiveRoot ζ n) (p q : ArcCentre L K)
    (hp : Absolute σ z (p.root : Puiseux L K))
    (hp' : Absolute σ z ((p.root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (hq : Absolute σ z (q.root : Puiseux L K))
    (hq' : Absolute σ z ((q.root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K)) (hζ : ι (σ ζ) = A.left.ζ)
    (hra : ι (eval σ z p.root) = A.left.r i) (hrb : ι (eval σ z q.root) = A.right.r i) :
    ((evalM σ z (arcGateUnit D hζn (P := fun _ : PEmpty × ZMod n → ZMod n => (1 : Perm Λ))
        (fun _ _ => (mul_one 1).symm) (translationAction_add pc i) (fun a => a.elim)
        (fun a => a.elim) p q : Matrix (Λ × Fin D) (Λ × Fin D) (Puiseux L K))).map ι).reindex
        (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) =
      (A.relPort pc ν c₀ D A.left A.right : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) := by
  have : IsEmpty (S.active c₀ i) := ⟨fun u => by simpa [hc₀] using u.2⟩
  have hsmall : ∀ x : S.Q → ℂˣ, Small ν c₀ i x := fun x u hu => by simp [hc₀] at hu
  refine eq_relPort_of_basic pc A ?_
  change ((evalM σ z (arcGate D ζ (fun _ : PEmpty × ZMod n → ZMod n => (1 : Perm Λ))
    (translationAction pc i) (fun a => a.elim) (fun a => a.elim) p q)).map ι).reindex _ _ * _ = _
  rw [arcGate_congr_isEmpty hζn (fun _ _ => (mul_one 1).symm) (sheetAction_add pc c₀ i)
    (translationAction pc i) D _ _ (fun u => isEmptyElim u) (fun u => isEmptyElim u) p q]
  exact arcGate_basic ι pc ν c₀ D A ((arcRootsConverge_iff_absolute σ z).2 ⟨hp, hp'⟩)
    ((arcRootsConverge_iff_absolute σ z).2 ⟨hq, hq'⟩) (fun u => isEmptyElim u)
    (fun u => isEmptyElim u) hv (hsmall y) (hsmall y') hζ hra hrb (fun u => isEmptyElim u)
    (fun u => isEmptyElim u) (fun u => isEmptyElim u)

end Eval

end

end SectionConjecture.LogBound.ScalarGates
