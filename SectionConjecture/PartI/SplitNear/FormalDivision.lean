import SectionConjecture.AbelianVarieties.ApproxDivision
import SectionConjecture.PartI.SplitNear.AbelImage
import SectionConjecture.PartI.SplitNear.FormalLimit

/-!
# Solving the division equation over the integers of `ℂ_p`

Draft §4, `splitlocal.tex` l.264–268. Smooth lifting produces a correction that
improves the precision by one power of `p`. The limit of these approximations
is an exact solution of the division equation.
-/

attribute [local instance 2000] Valued.completable

namespace SectionConjecture.LocalCover

open CpExt

/-- The integers of `ℂ_p` are complete for each positive power of `p`, as used in draft §4,
`splitlocal.tex` l.264–268. -/
theorem isAdicComplete_padicComplexInt (p : ℕ) [Fact p.Prime] (i : ℕ) :
    IsAdicComplete (Ideal.span {(p : PadicComplexInt p) ^ (i + 1)}) (PadicComplexInt p) := by
  let E : IntermediateField ℚ_[p] ℂ_[p] := ⊤
  have hE : IsClosed (E : Set ℂ_[p]) := by
    have hset : (E : Set ℂ_[p]) = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ IntermediateField.mem_top
    rw [hset]
    exact isClosed_univ
  let f := intSubringToPadicComplexInt p E
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact Subtype.ext (Subtype.ext (congrArg (fun x : PadicComplexInt p ↦ (x : ℂ_[p])) hab))
    · intro a
      exact ⟨⟨⟨(a : ℂ_[p]), IntermediateField.mem_top⟩, a.property⟩, rfl⟩
  let e := RingEquiv.ofBijective f hf
  let I : Ideal (intSubring p E) := Ideal.span {(p : intSubring p E) ^ (i + 1)}
  have h := (IsAdicComplete.congr_ringEquiv I e).mpr (isAdicComplete_intSubring p E hE i)
  simpa [I, Ideal.map_span, Set.image_singleton] using h

/-- Improve a division by one power of `p` on the formal ball over `ℂ_p`
(draft §4, `splitlocal.tex` l.264–268). -/
theorem exists_approx_division_padicComplex (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [Algebra k ℂ_[p]] (hp : p ≠ 2) {A : SAV.AbVar k}
    (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p]))) (a : ℕ) (ha : 1 ≤ a)
    (x : A.Point ℂ_[p])
    (hx : 𝒜.reductionMod (comap_padicComplexInt p)
      (Ideal.span {(p : PadicComplexInt p) ^ (a + 1)}) x = 0) :
    ∃ z, 𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ a}) z = 0 ∧
      𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (a + 2)})
        (p • z) = 𝒜.reductionMod (comap_padicComplexInt p)
          (Ideal.span {(p : PadicComplexInt p) ^ (a + 2)}) x := by
  let I := Ideal.span {(p : PadicComplexInt p) ^ (a + 1)}
  let : IsAdicComplete I (PadicComplexInt p) := isAdicComplete_padicComplexInt p a
  let : IsLocalRing (PadicComplexInt p ⧸ I) :=
    isLocalRing_padicComplexInt_mod p (natCast_mem_maximalIdeal p) a
  let hW := comap_padicComplexInt (k := k) p
  let F (t : A.Point ℂ_[p]) := (𝒜.integralPointEquiv hW).symm (𝒜.genericPoint t)
  have hp₀ : (p : PadicComplexInt p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨Z, hz₀, hz₁⟩ := ReductionKernel.exists_approx_division 𝒜 p hp₀
    ((Fact.out : p.Prime).odd_of_ne_two hp) ha (F x) hx
  obtain ⟨z, hz⟩ :=
    (𝒜.bijective_genericPoint (Ω := ℂ_[p])).surjective (𝒜.integralPointEquiv hW Z)
  have hZ : F z = Z := by
    unfold F
    rw [hz, AddEquiv.symm_apply_apply]
  subst Z
  exact ⟨z, hz₀, (map_nsmul _ _ _).trans hz₁⟩

/-- Turn successive approximations into an exact division in a complete separated group.
At step `n` the error vanishes modulo `p^(m+n+1)` and the correction is in the
`p^(m+n)`-ball (draft §4, `splitlocal.tex` l.264–268). -/
theorem exists_division_of_step {G : Type} [AddCommGroup G] {T : ℕ → Type}
    [∀ n, AddCommGroup (T n)] (red : ∀ n, G →+ T n) (p : ℕ)
    (lower : ∀ {a b : ℕ}, a ≤ b → ∀ {u v : G}, red b u = red b v → red a u = red a v)
    (sep : ∀ {u : G}, (∀ n, red n u = 0) → u = 0)
    (step : ∀ a : ℕ, 1 ≤ a → ∀ x : G, red (a + 1) x = 0 →
        ∃ z : G, red a z = 0 ∧ red (a + 2) (p • z) = red (a + 2) x)
    (lim : ∀ y : ℕ → G, (∀ i, red (i + 1) (y (i + 1)) = red (i + 1) (y i)) →
        ∃ z : G, ∀ i, red (i + 1) z = red (i + 1) (y i))
    {m : ℕ} (hm : 1 ≤ m) {x : G} (hx : red (m + 1) x = 0) :
    ∃ y : G, red m y = 0 ∧ p • y = x := by
  have lower0 : ∀ {a b : ℕ}, a ≤ b → ∀ {u : G}, red b u = 0 → red a u = 0 := by
    intro a b hab u h
    exact (lower hab (h.trans (map_zero (red b)).symm)).trans (map_zero (red a))
  let Approx (n : ℕ) := {y : G // red m y = 0 ∧ red (m + n + 1) (x - p • y) = 0}
  have hstep (n : ℕ) (y : Approx n) :
      ∃ z : Approx (n + 1), red (n + 1) z.1 = red (n + 1) y.1 := by
    obtain ⟨d, hd, he⟩ := step (m + n) (by omega) (x - p • y.1) y.2.2
    refine ⟨⟨y.1 + d, ?_, ?_⟩, ?_⟩
    · rw [map_add, y.2.1, lower0 (Nat.le_add_right m n) hd, add_zero]
    · rw [show m + (n + 1) + 1 = m + n + 2 by omega, nsmul_add, ← sub_sub, map_sub, he,
        sub_self]
    · exact (map_add _ _ _).trans (by rw [lower0 (by omega : n + 1 ≤ m + n) hd, add_zero])
  choose next hnext using hstep
  let start : Approx 0 := ⟨0, map_zero (red m), by rw [Nat.add_zero, nsmul_zero, sub_zero]; exact hx⟩
  let s : ∀ n, Approx n := Nat.rec (motive := Approx) start next
  obtain ⟨w, hw⟩ := lim (fun n => (s n).1) (fun n => hnext n (s n))
  have hw' : ∀ i, red (i + 1) w = red (i + 1) (s i).1 := hw
  have hwm : red m w = 0 :=
    (lower (Nat.le_add_right m 1) (hw' m)).trans (s m).2.1
  refine ⟨w, hwm, ?_⟩
  have hzero : x - p • w = 0 := by
    refine sep fun n => ?_
    have h1 : red (n + 1) (x - p • (s n).1) = 0 :=
      lower0 (by omega : n + 1 ≤ m + n + 1) (s n).2.2
    have h2 : red (n + 1) (x - p • w) = red (n + 1) (x - p • (s n).1) := by
      rw [map_sub, map_sub, map_nsmul, map_nsmul, hw' n]
    exact lower0 (Nat.le_add_right n 1) (h2.trans h1)
  exact (sub_eq_zero.mp hzero).symm

end SectionConjecture.LocalCover
