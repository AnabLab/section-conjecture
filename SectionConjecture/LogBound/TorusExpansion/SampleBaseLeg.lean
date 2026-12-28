import SectionConjecture.LogBound.TorusExpansion.SampleBaseMap
import SectionConjecture.LogBound.TorusExpansion.UniformBasePath

/-!
# The base leg of an interpolated sample

The finite neighbourhood tests and their tolerance are prescribed
before any digit targets. On a single time disc the radial leg lies
in every open certified by those tests, and ends at the actual
affine and torus coordinates of the untruncated sample.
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

set_option maxHeartbeats 400000 in
theorem ArcSource.Matches.sample_leg (hA : S.Matches A)
    (gen : Algebra.adjoin k (Set.range u) = ⊤) (c : ℕ)
    (Z : Finset (Localization.Away V.den)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < complexRadius Q A c ∧
      ∀ {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
        (ψ : k →+* ℂ) (n : ℕ) (t : Unit → ℂ), ‖t ()‖ < r →
      ∀ (point : Slots σ ρ P.a ⊕ τ → ℂ),
        (∀ i, point i = (World.inf (RingEquiv.refl ℂ)).sum (PowerSeries.map (ψ.comp Q.ground.F.val.toRingHom)
          (Y.arc n i)) t) →
      ∀ (N : Set ((Sol (algebraMap ℤ ℂ)) (Localization.Away V.den))), (∀ q : (Sol (algebraMap ℤ ℂ)) (Localization.Away V.den), (∀ a ∈ Z, dist (q a) (ψ (((Fractions.lift V.den l.T.origin (isUnit_iff_ne_zero.mpr V.regular)).toRingHom) a)) < ε) → q ∈ N) →
      ∃ p : C(unitInterval, N), (p 0).val.toRingHom = ψ.comp ((Fractions.lift V.den l.T.origin (isUnit_iff_ne_zero.mpr V.regular)).toRingHom) ∧
        (∀ i, (p 1).val (algebraMap l.T.R (Localization.Away V.den) (u i)) = point (.inl (.inl i))) ∧
        ∀ i, (p 1).val (V.coord i).val = point (.inr i) := by
  have hr := complexRadius_pos Q A c
  have hs : 0 < (1 / 2 : ℝ) * complexRadius Q A c := by positivity
  obtain ⟨r, pos, le, use⟩ := uniform_base_path gen l.T.origin V.regular ((Fractions.lift V.den l.T.origin (isUnit_iff_ne_zero.mpr V.regular)).toRingHom)
    (Fractions.lift_apply V.den l.T.origin (isUnit_iff_ne_zero.mpr V.regular))
    hs (Real.exp A.offset * 2) Z hε
  refine ⟨r, pos, le.trans_lt (mul_lt_of_lt_one_left hr (by norm_num)), ?_⟩
  intro s d Y ψ n t ht point hp N near
  let α := ψ.comp Q.ground.F.val.toRingHom
  obtain ⟨F, base, atZero, affine, torus⟩ := hA.base_map Y ψ n
  have bound (j) : (World.inf (RingEquiv.refl ℂ)).Gauss (fun _ => (1 / 2 : ℝ) * complexRadius Q A c)
      (F (algebraMap l.T.R (Localization.Away V.den) (u j))) (Real.exp A.offset * 2) := by
    rw [affine]
    exact gauss_half (Y.arc_coeffBound α n _)
  obtain ⟨p, start, last, small⟩ := use ψ F base atZero bound t ht
  let q : C(unitInterval, N) :=
    ⟨fun v => ⟨p v, near _ (small v)⟩, p.continuous.subtype_mk _⟩
  refine ⟨q, start, fun i => (last _).trans ?_, fun i => (last _).trans ?_⟩
  · rw [affine, hp]
  · rw [torus, hp]

end SectionConjecture.LogBound.TorusExpansion
