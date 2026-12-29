import SectionConjecture.LogBound.PlaneAnchor.CombPolygon
import SectionConjecture.LogBound.PlaneAnchor.CombTests
import SectionConjecture.LogBound.PlaneAnchor.WordContinuity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Generators varying over the labelled tests

Keep the base of the covering in rotated coordinates. The projection
`abscissa` returns to the original coordinate before evaluating the
equation. The same loops work over all the tests including the endpoints
of any path in the parameter space.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open scoped unitInterval

variable {X : Type} {m d : ℕ} {c : ℝ} {Δ : X × ℂ → ℂ} {F : X × ℂ × ℂ → ℂ}

/-- A marked test with all punctures and starting sheets ordered. -/
abbrev Label (m d : ℕ) (c : ℝ) (Δ : X × ℂ → ℂ) (F : X × ℂ × ℂ → ℂ) :=
  Subtype (tests m d c Δ F)

namespace Label

variable (q : Label m d c Δ F)

/-- The rotated punctures and their common complement. -/
def holes (i : Fin m) : ℂ := q.val.2.2.1 * q.val.2.1 i

/-- The complement of the rotated punctures. -/
abbrev Base := ↥((Set.range q.holes)ᶜ)

/-- Deleting finitely many points leaves the complex plane path connected. -/
theorem connected : PathConnectedSpace q.Base :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((Set.finite_range q.holes).countable.isPathConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex]))

/-- Undo the rotation on the base of the covering. -/
def abscissa (u : q.Base) : ℂ := star q.val.2.2.1 * u.val

/-- The recovered abscissa avoids the branch locus. -/
theorem regular (u : q.Base) : Δ (q.val.1, q.abscissa u) ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := (q.property.2.1 _).mp h
  apply u.property
  refine ⟨i, ?_⟩
  have hu := q.property.2.2.1
  rw [holes, hi, abscissa, ← mul_assoc, Complex.star_def, Complex.mul_conj', hu]
  simp

/-- The radius bound supplied by the test. -/
abbrev extent : ℝ := q.val.2.2.2.1
/-- The separation scale of this comb. -/
abbrev mesh : ℝ := q.val.2.2.2.2.1

/-- All the punctures lie in the prescribed disc. -/
theorem inside (i : Fin m) : ‖q.holes i‖ ≤ q.extent := by
  rw [holes, norm_mul, q.property.2.2.1, one_mul]
  exact q.property.2.2.2.2.2.1 i

/-- The starting point below the disc of punctures. -/
def bottom : q.Base :=
  ⟨-(↑(q.extent + 2) : ℂ) * Complex.I, by
    rintro ⟨i, hi⟩
    have hR : 1 ≤ q.extent := q.property.2.2.2.2.1
    have h := q.inside i
    rw [hi, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)] at h
    linarith⟩

/-- The starting point in the original coordinate. -/
theorem at_bottom : q.abscissa q.bottom = start q.val.2.2.1 q.extent := rfl

/-- One continuous family of generators with prescribed affine restrictions. -/
structure Loops (m d : ℕ) (c : ℝ) {X : Type} [TopologicalSpace X]
    (Δ : X × ℂ → ℂ) (F : X × ℂ × ℂ → ℂ) where
  γ : ∀ q : Label m d c Δ F, Fin m → Path q.bottom q.bottom
  gen : ∀ q, Subgroup.closure (Set.range (fun i => FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (γ q i)))) = ⊤
  cont : ∀ i, Continuous fun p : I × Label m d c Δ F => (γ p.2 i p.1).val
  out : ∀ q i (k : Fin 7) (t : I) (u : ℝ), u ∈ Set.Icc 0 1 →
    9 * (t : ℝ) = k.val + u →
      (γ q i t).val = leg q.extent q.mesh (q.holes i) k u
  back : ∀ q i (k : Fin 2) (t : I) (u : ℝ), u ∈ Set.Icc 0 1 →
    9 * (t : ℝ) = 9 - (k.val + u) → (γ q i t).val =
      leg q.extent q.mesh (q.holes i) (Fin.castLE (by decide) k : Fin 7) u

variable [TopologicalSpace X]

/-- Realize all the marked generators with the prescribed parametrization. -/
theorem loops : Nonempty (Loops m d c Δ F) := by
  obtain ⟨f, hf, e⟩ := comb_polygon
  have cont (i : Fin m) : Continuous (fun p : I × Label m d c Δ F =>
      f p.2.extent p.2.mesh (p.2.holes i) p.1) := by
    refine hf.comp (f := fun p : I × Label m d c Δ F =>
      (p.2.extent, p.2.mesh, p.2.holes i, p.1)) ?_
    unfold extent mesh holes
    fun_prop
  have avoid (q : Label m d c Δ F) i t :
      f q.extent q.mesh (q.holes i) t ∈ (Set.range q.holes)ᶜ := by
    obtain ⟨-, -, -, -, hR, -, -, hr, hr', sep, -⟩ := q.property
    obtain ⟨k, u, hu, he⟩ := (e q.extent q.mesh (q.holes i)).2.2.2.2 t
    rintro ⟨j, hj⟩
    have h := ((legs hR hr hr' q.holes q.inside sep i k).2 u hu).2 j
    rw [hj.trans he, sub_self, norm_zero] at h
    exact hr.not_ge h
  let γ (q : Label m d c Δ F) (i : Fin m) : Path q.bottom q.bottom :=
    { toFun := fun t => ⟨_, avoid q i t⟩
      continuous_toFun := ((cont i).comp (Continuous.prodMk_left q)).subtype_mk _
      source' := Subtype.ext (e _ _ _).1
      target' := Subtype.ext (e _ _ _).2.1 }
  refine ⟨⟨γ, ?_, cont, fun q i => (e _ _ _).2.2.1,
    fun q i => (e _ _ _).2.2.2.1⟩⟩
  intro q
  obtain ⟨-, -, -, -, hR, -, -, hr, hr', sep, -⟩ := q.property
  exact polygon_generators hR hr hr' q.holes q.inside sep q.bottom rfl (γ q)
    (fun i => (e _ _ _).2.2.1) (fun i => (e _ _ _).2.2.2.1)

/-- Read a letter by following the indicated generator in the chosen direction. -/
def Loops.letter (L : Loops m d c Δ F) (q : Label m d c Δ F) (i : Fin m × Bool) :
    Path q.bottom q.bottom :=
  if i.2 then (L.γ q i.1).symm else L.γ q i.1

/-- A whole word, written in the original coordinate over each parameter. -/
theorem Loops.word (L : Loops m d c Δ F) (w : List (Fin m × Bool)) :
    Continuous (fun p : I × Label m d c Δ F =>
      p.2.abscissa (routeWord (L.letter p.2) w p.1)) := by
  refine word_continuity (B := fun q : Label m d c Δ F => q.Base)
    bottom L.letter abscissa ?_ ?_ w
  · simp only [at_bottom, start, extent]
    fun_prop
  · rintro ⟨i, _ | _⟩
    · simp only [letter, Bool.false_eq_true, ite_false, abscissa]
      exact Continuous.mul (by fun_prop) (L.cont i)
    · have h := (L.cont i).comp (show Continuous (fun p : I × Label m d c Δ F =>
          (unitInterval.symm p.1, p.2)) by fun_prop)
      simp only [letter, ite_true, abscissa]
      exact Continuous.mul (by fun_prop) h

end Label

end SectionConjecture.LogBound.PlaneAnchor.Comb
