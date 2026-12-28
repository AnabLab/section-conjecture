import SectionConjecture.LogBound.TorusExpansion.PointSampleIdentification
import SectionConjecture.LogBound.TorusExpansion.SampleBaseLeg
import SectionConjecture.LogBound.MarkedCharts.ReturnLift
import SectionConjecture.LogBound.InverseChart.LeftGerm

/-!
# A base leg in the common chart and Taylor neighbourhoods

Choose the time disc before the embedding and the stage. All affine
generators stay in the separation disc and the designated parameters
stay in the convergence disc of the translated receiver.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.RankCircuits.EC MvPowerSeries OAI.NumberTheory.Transcendence

attribute [local instance] completedAlgebra FixedField.number

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]} {K : IntermediateField ℚ k}
  [Finite σ] [Finite ρ] [Finite τ] {R : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {S : ArcSource l u}
  {A : OnTower Q.ground hv hw z S.b (S.a ^ 2)}

open ComplexGraph

local notation "R₀" => Localization.Away V.den

set_option maxHeartbeats 400000 in
/-- The input for the zero-perturbation path, with its two radii and
the actual torus coordinates at the terminal time. -/
theorem ArcSource.Matches.small_sample_leg (hA : S.Matches A)
    (gen : Algebra.adjoin k (Set.range u) = ⊤) (c : ℕ) (M : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ Real.exp (-1) * complexRadius Q A c ∧
    ∀ {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
      (ψ : k →+* ℂ) (n : ℕ) (t : Unit → ℂ), ‖t ()‖ < r →
    ∀ {h : ℕ} {slots : (Fin h ⊕ Fin h) ↪ (Slots σ ρ P.a ⊕ τ)} (b : Reserved.Sample slots),
      (∀ i, b.point i = (World.inf (RingEquiv.refl ℂ)).sum
        (PowerSeries.map (ψ.comp Q.ground.F.val.toRingHom) (Y.arc n i)) t) →
      letI := ψ.toAlgebra
      ∃ L : unitInterval → R₀ →ₐ[k] ℂ,
        (∀ a, Continuous fun v => L v a) ∧
        (L 0).comp (IsScalarTower.toAlgHom k l.T.R R₀) = l.T.atZero ℂ ∧
        (∀ v i, ‖L v (algebraMap l.T.R R₀ (u i)) - ψ (l.T.origin (u i))‖ <
          (S.b.uniform_eq gen ℂ).choose) ∧
        (∀ v i, ‖L v (algebraMap l.T.R R₀ (u (S.b.index i))) -
          L 0 (algebraMap l.T.R R₀ (u (S.b.index i)))‖ < Real.exp (-(M + 1))) ∧
        (∀ i, L 1 (algebraMap l.T.R R₀ (u (S.b.index i))) =
          L 0 (algebraMap l.T.R R₀ (u (S.b.index i))) +
          value (displacement (ψ.comp Q.ground.F.val.toRingHom) (Y.arc n)) t
            (.inl (.inl (S.b.index i)))) ∧
        ∀ j, L 1 (V.coord j).val = b.point (.inr j) := by
  classical
  let := Fintype.ofFinite σ
  let slot (i : σ) := algebraMap l.T.R R₀ (u i)
  let Z := Finset.univ.image slot
  let ε := min (S.b.uniform_eq gen ℂ).choose (Real.exp (-(M + 1)))
  have hε : 0 < ε := lt_min (S.b.uniform_eq gen ℂ).choose_spec.1 (Real.exp_pos _)
  obtain ⟨r, hr, lt, path⟩ := hA.sample_leg gen c Z hε
  refine ⟨min r (Real.exp (-1) * complexRadius Q A c),
    lt_min hr (mul_pos (Real.exp_pos _) (complexRadius_pos Q A c)), min_le_right _ _, ?_⟩
  intro s d Y ψ n t ht h slots b point
  letI := ψ.toAlgebra
  have htr : ‖t ()‖ < r := ht.trans_le (min_le_left _ _)
  let origin := Fractions.lift V.den l.T.origin (isUnit_iff_ne_zero.mpr V.regular)
  let U := {q : Sol (algebraMap ℤ ℂ) R₀ | ∀ a ∈ Z, dist (q a) (ψ (origin a)) < ε}
  obtain ⟨p, start, affine, torus⟩ := path Y ψ n t htr b.point point U (fun _ h => h)
  let f (v : unitInterval) := (p v).val.toRingHom
  have cf (a : R₀) : Continuous fun v => f v a :=
    (Sol.continuous_apply a).comp (continuous_subtype_val.comp p.continuous)
  have initial (a : R₀) : f 0 a = ψ (origin a) := RingHom.congr_fun start a
  have base (v : unitInterval) (a : k) : f v (algebraMap k R₀ a) = ψ a := by
    have he := MarkedCharts.constant_field (fun t => (f t).comp (algebraMap k R₀))
      (fun x => cf _) v 0
    exact (RingHom.congr_fun he a).trans
      ((initial _).trans (congrArg ψ (origin.commutes a)))
  let L (v : unitInterval) : R₀ →ₐ[k] ℂ := ⟨f v, base v⟩
  have zero (x : l.T.R) : L 0 (algebraMap l.T.R R₀ x) = ψ (l.T.origin x) :=
    (initial _).trans (congrArg ψ (Fractions.lift_apply V.den l.T.origin
      (isUnit_iff_ne_zero.mpr V.regular) x))
  have close (v : unitInterval) (i : σ) : ‖L v (slot i) - ψ (l.T.origin (u i))‖ < ε := by
    have e := (p v).property (slot i) (Finset.mem_image_of_mem slot (Finset.mem_univ i))
    rw [dist_eq_norm] at e
    have ho : ψ (origin (slot i)) = ψ (l.T.origin (u i)) :=
      (initial (slot i)).symm.trans (zero _)
    rw [ho] at e
    exact e
  refine ⟨L, cf, AlgHom.ext zero, fun v i => (close v i).trans_le (min_le_left _ _),
    ?_, ?_, torus⟩
  · intro v i
    rw [zero]
    exact (close v _).trans_le (min_le_right _ _)
  · intro i
    rw [zero]
    exact (affine _).trans (hA.affine_endpoint Y ψ n b t (htr.trans lt) point _)

end SectionConjecture.LogBound.TorusExpansion
