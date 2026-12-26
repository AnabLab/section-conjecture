import Mathlib

/-!
# Integral solutions of the projected kernel equations

For the fixed diagram of trmark 7–31, use a section of the projected
integer image to lift each column. When only a subset of the kernel
coordinates is fixed, compatibility can be checked two lifts at a time.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

open scoped Matrix

/-- The projected kernel on the rows above a marker has saturated image
exactly when its integer matrix has an inner inverse (`trmark.tex` 7–31,
`Proof-Bands.md` §7). -/
theorem saturated_range_iff_exists_matrix {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) :
    Module.IsTorsionFree ℤ ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin) ↔
      ∃ B : Matrix κ ι ℤ, A * B * A = A := by
  classical
  let f := A.mulVecLin
  constructor
  · intro h
    have : Module.IsTorsionFree ℤ ((ι → ℤ) ⧸ f.range) := h
    obtain ⟨s, hs⟩ := f.range.mkQ.exists_rightInverse_of_surjective f.range.range_mkQ
    obtain ⟨t, ht⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
    let p : (ι → ℤ) →ₗ[ℤ] f.range :=
      LinearMap.codRestrict f.range (LinearMap.id - s.comp f.range.mkQ) (by
        intro x
        apply (Submodule.Quotient.mk_eq_zero f.range).mp
        change f.range.mkQ (x - s (f.range.mkQ x)) = 0
        rw [map_sub, sub_eq_zero]
        exact (LinearMap.congr_fun hs (f.range.mkQ x)).symm)
    have hp (x : κ → ℤ) : p (f x) = f.rangeRestrict x := by
      apply Subtype.ext
      change f x - s (f.range.mkQ (f x)) = f x
      have hx : f.range.mkQ (f x) = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact LinearMap.mem_range_self f x
      rw [hx, map_zero, sub_zero]
    let g := t.comp p
    refine ⟨LinearMap.toMatrix' g, Matrix.toLin'.injective ?_⟩
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    change f (t (p (f x))) = f x
    rw [hp x]
    exact congrArg Subtype.val (LinearMap.congr_fun ht (f.rangeRestrict x))
  · rintro ⟨B, hB⟩
    let g := B.mulVecLin
    have hfix (x : κ → ℤ) : f (g (f x)) = f x := by
      have he := congrArg (fun M : Matrix ι κ ℤ => M.mulVecLin) hB
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul] at he
      exact LinearMap.congr_fun he x
    let p : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) := LinearMap.id - f.comp g
    have hp : f.range = p.ker := by
      ext x
      rw [LinearMap.mem_ker]
      change x ∈ f.range ↔ x - f (g x) = 0
      rw [sub_eq_zero]
      constructor
      · rintro ⟨y, rfl⟩
        exact (hfix y).symm
      · intro hx
        exact ⟨g x, hx.symm⟩
    let j := f.range.liftQ p hp.le
    have hj : Function.Injective j :=
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' f.range p hp)
    exact Function.Injective.moduleIsTorsionFree j hj (map_smul j)

/-- A split integral image contains every integral vector in its complex span.
This is the lifting step for the saturated restricted rows in trmark 7–31 and
trperiod 1240–1260. -/
theorem exists_mulVec_int_of_complex {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (hB : ∃ B : Matrix κ ι ℤ, A * B * A = A)
    (h : ∃ x : κ → ℂ, A.map (Int.cast : ℤ → ℂ) *ᵥ x = fun i => (b i : ℂ)) :
    ∃ z : κ → ℤ, A *ᵥ z = b := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨x, hx⟩ := h
  let c := Int.castRingHom ℂ
  have hABC : A.map c * B.map c * A.map c = A.map c := by
    simpa only [Matrix.map_mul] using congrArg (fun M : Matrix ι κ ℤ => M.map c) hB
  have hcx : A.map c *ᵥ x = c ∘ b := hx
  have he : A.map c *ᵥ (B.map c *ᵥ (c ∘ b)) = c ∘ b := by
    rw [← hcx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hABC]
  have hcast : c ∘ (B *ᵥ b) = B.map c *ᵥ (c ∘ b) :=
    funext (RingHom.map_mulVec c B b)
  refine ⟨B *ᵥ b, funext fun i => Int.cast_injective (α := ℂ) ?_⟩
  change c ((A *ᵥ (B *ᵥ b)) i) = c (b i)
  rw [RingHom.map_mulVec, hcast, he]
  rfl

/-- Coordinate restrictions that agree pairwise have one integral lift on the
original wires. This combines coordinate cuts before the final quotients of
trmark 7–31. -/
theorem exists_int_of_pairwise_cuts {Γ J : Type} (P : Γ → (J → ℂ) → Prop)
    (s : Γ → Set J) (he : ∀ i x y, P i x → (P i y ↔ ∀ k ∈ s i, y k = x k))
    (hi : ∀ i, ∃ z : J → ℤ, P i (fun k => (z k : ℂ)))
    (hp : ∀ i j, ∃ x, P i x ∧ P j x) :
    ∃ z : J → ℤ, ∀ i, P i (fun k => (z k : ℂ)) := by
  classical
  choose u hu using hi
  let z (k : J) : ℤ := if h : ∃ i, k ∈ s i then u h.choose k else 0
  refine ⟨z, fun i => (he i _ _ (hu i)).mpr ?_⟩
  intro k hk
  have hh : ∃ j, k ∈ s j := ⟨i, hk⟩
  dsimp only [z]
  rw [dite_eq_left hh]
  obtain ⟨x, hxi, hxj⟩ := hp i hh.choose
  have hleft := (he i _ x (hu i)).mp hxi k hk
  have hright := (he hh.choose _ x (hu hh.choose)).mp hxj k hh.choose_spec
  exact hright.symm.trans hleft

end SectionConjecture.LogBound.JointPlan.Centres
