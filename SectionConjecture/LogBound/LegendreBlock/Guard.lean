import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalMonodromy

/-!
# Generation by a guarded section

On the auxiliary section use a single nonzero integral vector.
The complex span condition on vertical loops gives the required
rational span of its orbit, with no rescaling of the vector.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix

variable {H : Hall} {C : Cage H} {n : Type} [DecidableEq n] [Fintype n]

omit [DecidableEq n] [Fintype n] in
/-- Descend the full matrix span along the rational inclusion. -/
theorem rational_span (s : Set (Matrix n n ℚ))
    (full : Submodule.span ℂ ((fun A : Matrix n n ℚ => A.map (algebraMap ℚ ℂ)) '' s) = ⊤) :
    Submodule.span ℚ s = ⊤ := by
  obtain ⟨p, left⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  have back (a : ℚ) : p (algebraMap ℚ ℂ a) = a := DFunLike.congr_fun left a
  have all (A : Matrix n n ℂ) (c : ℂ) : (c • A).map p ∈ Submodule.span ℚ s := by
    have mem := full.ge (Submodule.mem_top (x := A))
    induction mem using Submodule.span_induction generalizing c with
    | mem M h =>
      obtain ⟨B, hb, rfl⟩ := h
      have eq : (c • B.map (algebraMap ℚ ℂ)).map p = p c • B := by
        ext i j
        change p (c * algebraMap ℚ ℂ (B i j)) = p c * B i j
        rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
      rw [eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hb)
    | zero => simp
    | add A B _ _ ha hb =>
      rw [smul_add, Matrix.map_add _ (map_add p)]
      exact Submodule.add_mem _ (ha c) (hb c)
    | smul z A _ ha =>
      rw [smul_smul]
      exact ha _
  refine top_unique fun A _ => ?_
  have h := all (A.map (algebraMap ℚ ℂ)) 1
  rwa [one_smul, show (A.map (algebraMap ℚ ℂ)).map p = A from
    Matrix.ext fun i j => back _] at h

/-- Full vertical monodromy and a single guarded section give the
auxiliary generation condition of a block on the punctured line. -/
theorem guarded {W : HodgeSystem 2 C.W n}
    (full : FullVerticalSpan C.baseHom W.toArithmeticSystem)
    {v : n → ℤ} (guard : (W.pull C.gate).Guards v) (nonzero : v ≠ 0) :
    C.Generates W := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp nonzero
  let a : n → ℚ := fun i => v i
  have aj : a j ≠ 0 := by
    change (v j : ℚ) ≠ 0
    exact_mod_cast (show v j ≠ 0 from hj)
  intro x
  let y := C.gate.lift x
  let s := {A | ∃ g, C.Orbit W.toArithmeticSystem y g ∧ g.val = A}
  have span : Submodule.span ℚ s = ⊤ := by
    apply rational_span
    refine top_unique ((full y).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨q, fixed, rfl⟩
    exact ⟨_, ⟨_, ⟨q, fixed, rfl⟩, rfl⟩, rfl⟩
  let U := Submodule.span ℚ {w | ∃ u, (W.pull C.gate).Guards u ∧
    ∃ g, C.Orbit W.toArithmeticSystem y g ∧ g.val *ᵥ (fun i => (u i : ℚ)) = w}
  have all (A : Matrix n n ℚ) : A *ᵥ a ∈ U := by
    have mem := span.ge (Submodule.mem_top (x := A))
    induction mem using Submodule.span_induction with
    | mem M h =>
      obtain ⟨g, hg, rfl⟩ := h
      exact Submodule.subset_span ⟨v, guard, g, hg, rfl⟩
    | zero => rw [zero_mulVec]; exact U.zero_mem
    | add A B _ _ h k => rw [add_mulVec]; exact U.add_mem h k
    | smul r A _ h => rw [smul_mulVec]; exact U.smul_mem r h
  refine top_unique fun w _ => ?_
  let A : Matrix n n ℚ := .of fun i => Pi.single j (w i / a j)
  have eq : A *ᵥ a = w := funext fun i => by
    change Pi.single j (w i / a j) ⬝ᵥ a = w i
    rw [single_dotProduct, div_mul_cancel₀ _ aj]
  exact eq ▸ all A

end SectionConjecture.LogBound.LegendreBlock
