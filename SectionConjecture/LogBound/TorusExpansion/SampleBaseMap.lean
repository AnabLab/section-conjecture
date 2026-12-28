import SectionConjecture.LogBound.TorusExpansion.MarkedSample

/-!
# The actual interpolating homomorphism on the translated base

Use the square scaling and the very digits of the interpolant.
The affine generators and the units of the torus are evaluated
by one ring map on the original principal open.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.RankCircuits.EC MvPowerSeries InverseChart
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial Ground
open MovingGates.Radial.Ground.Expansion

attribute [local instance] completedAlgebra FixedField.number

private theorem timed_readout {F J S : Type} [Field F] [CharZero F] [Fintype J]
    {φ : F →+* qbar} {v : Emb qbar} {p : Nat.Primes} {b a : ℕ} {w : S → ℕ} {A L : ℝ}
    (α : F →+* ℂ) (D : Expansion φ w J a A L) (U : Rule φ v p b) (c : ℕ)
    (y : J → Small φ v U.t b) :
    ∃ ρ : MvPowerSeries J ℂ →+* PowerSeries ℂ,
      (∀ z, ρ (C z) = C z) ∧
      (∀ g, constantCoeff (ρ g) = constantCoeff g) ∧
      ∀ i, ρ (MvPowerSeries.map α (D.series i)) = PowerSeries.map α (U.arc w c D.chart y i) := by
  let t := timed ((p.val : F) ^ (c + 1)) (digits U y)
  have hs : HasSubst t := timed_subst _ _
  have ht (j : J) : constantCoeff (MvPowerSeries.map α (t j)) = 0 := by
    rw [constantCoeff_map, show constantCoeff (t j) = 0 from timed_zero _ _ _, map_zero]
  refine ⟨(substAlgHom (R := ℂ) (hs.map α)).toRingHom, fun z => ?_, fun g => ?_, fun i => ?_⟩
  · change substAlgHom (R := ℂ) (hs.map α) (C z) = C z
    rw [substAlgHom_apply, subst_C]
  · change constantCoeff (substAlgHom (R := ℂ) (hs.map α) g) = constantCoeff g
    rw [substAlgHom_apply, closed_point ht]
  · change substAlgHom (R := ℂ) (hs.map α) (MvPowerSeries.map α (D.series i)) = _
    rw [substAlgHom_apply, D.arc_eq_subst U c y i, PowerSeries.map, MvPowerSeries.map_subst hs]

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]} {K : IntermediateField ℚ k}
  [Finite σ] [Finite ρ] [Finite τ] {R c : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {S : ArcSource l u}
  {A : OnTower Q.ground hv hw z S.b (S.a ^ 2)}
  {s : l.Multiple} {d : LocalData W z I s}

set_option maxHeartbeats 400000 in
theorem ArcSource.Matches.base_map (hA : S.Matches A)
    (Y : Interpolation A c d) (ψ : k →+* ℂ) (n : ℕ) :
    let α := ψ.comp Q.ground.F.val.toRingHom
    ∃ F : (Localization.Away V.den) →+* PowerSeries ℂ,
      (∀ a, F (algebraMap l.T.R (Localization.Away V.den) (algebraMap k l.T.R a)) = C (ψ a)) ∧
      (∀ a, constantCoeff (F (algebraMap l.T.R (Localization.Away V.den) a)) = ψ (l.T.origin a)) ∧
      (∀ i, F (algebraMap l.T.R (Localization.Away V.den) (u i)) = PowerSeries.map α (Y.arc n (.inl (.inl i)))) ∧
      ∀ i, F (V.coord i).val = PowerSeries.map α (Y.arc n (.inr i)) := by
  intro α
  obtain ⟨g, w, he, hg, _⟩ := hA
  obtain ⟨ρ, hc, hz, eq⟩ := timed_readout α A.expansion Q.rule c (Y.targets n)
  let f := (scale S.b.J (S.a ^ 2 : k)).comp S.f
  have hf : IsUnit (f V.den) := regular_scale S.inverse V _
  let m := Fractions.lift V.den f hf
  let F := ρ.comp ((MvPowerSeries.map ψ).comp m.toRingHom)
  have eval (a : l.T.R) : F (algebraMap l.T.R (Localization.Away V.den) a) = ρ (MvPowerSeries.map ψ (f a)) := by
    change ρ (MvPowerSeries.map ψ (Fractions.lift V.den f hf _)) = _
    rw [Fractions.lift_apply]
  have read (i : σ ⊕ τ) : ρ (MvPowerSeries.map ψ (groupValues u V f hf i)) =
      ρ (MvPowerSeries.map α (g i)) := by
    rw [show groupValues u V f hf i = _ from (hg i).symm, MvPowerSeries.map_map]
  refine ⟨F, fun a => ?_, fun a => ?_, fun i => ?_, fun i => ?_⟩
  · rw [eval, f.commutes, ← c_eq_algebraMap, map_C, hc]
  · rw [eval, hz, constantCoeff_map]
    exact congrArg ψ ((scale_constant _ _).trans (S.inverse.origin a))
  · rw [eval]
    have h := eq (.inl (.inl i))
    rw [he] at h
    exact (read (.inl i)).trans h
  · have h := eq (.inr i)
    rw [he] at h
    exact (read (.inr i)).trans h

end SectionConjecture.LogBound.TorusExpansion
