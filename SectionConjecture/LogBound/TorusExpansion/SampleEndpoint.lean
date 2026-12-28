import SectionConjecture.LogBound.TorusExpansion.MarkedSample

/-!
# Torus values of an actual marked sample

The constant in a torus slot is the scalar value at the translated
origin. The value at the return is this constant plus the displacement
used by the analytic graph.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.RankCircuits.EC MvPowerSeries ComplexGraph InverseChart

attribute [local instance] completedAlgebra FixedField.number

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]} {K : IntermediateField ℚ k}
  [Finite σ] [Finite ρ] [Finite τ] {h R c : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {S : ArcSource l u}
  {A : OnTower Q.ground hv hw z S.b (S.a ^ 2)}
  {s : l.Multiple} {d : LocalData W z I s}

set_option maxHeartbeats 400000 in
theorem ArcSource.Matches.torus_origin (hA : S.Matches A) (U₀ : V.Presentation u)
    (Y : Interpolation A c d) (ψ : k →+* ℂ) (n : ℕ) (i : τ) :
    arcPoint (ψ.comp Q.ground.F.val.toRingHom) (Y.arc n) (.inr i) = ψ (V.atOrigin i) := by
  obtain ⟨g, w, he, hg, _⟩ := hA
  let ct : S.b.Series →ₐ[k] k :=
    { MvPowerSeries.constantCoeff with commutes' := fun x => constantCoeff_C x }
  let f := (scale S.b.J (S.a ^ 2 : k)).comp S.f
  have hct : ct.comp f = l.T.origin := by
    apply AlgHom.ext
    intro a
    exact (scale_constant _ _).trans (S.inverse.origin a)
  have hf : IsUnit (f V.den) := regular_scale S.inverse V _
  have hval : constantCoeff (V.atPoint f hf i) = V.atOrigin i := by
    have eq := congrFun (U₀.transport f hf ct) i
    simp only [hct] at eq
    exact eq
  let α := ψ.comp Q.ground.F.val.toRingHom
  refine (arcPoint_eq α A.expansion Q.rule c (Y.targets n) (.inr i)).trans ?_
  change α (coeff 0 (A.expansion.series (.inr i))) = _
  rw [he, coeff_zero_eq_constantCoeff_apply]
  change ψ (Q.ground.F.val.toRingHom (constantCoeff (g (.inr i)))) = _
  rw [← constantCoeff_map, hg]
  exact congrArg ψ hval

set_option maxHeartbeats 400000 in
theorem ArcSource.Matches.torus_endpoint (hA : S.Matches A) (U₀ : V.Presentation u)
    (Y : Interpolation A c d) (ψ : k →+* ℂ) (n : ℕ)
    (tor : Fin h ↪ τ) (ι : Fin h ↪ Slots σ ρ P.a)
    (b : Reserved.Sample (Reserved.select tor ι))
    (t : Unit → ℂ) (ht : ‖t ()‖ < complexRadius Q A c)
    (point : ∀ i, b.point i =
      (World.inf (RingEquiv.refl ℂ)).sum (PowerSeries.map (ψ.comp Q.ground.F.val.toRingHom) (Y.arc n i)) t)
    (j : Fin h) :
    b.point (Reserved.select tor ι (.inl j)) = ψ (V.atOrigin (tor j)) +
      value (displacement (ψ.comp Q.ground.F.val.toRingHom) (Y.arc n)) t
        (Reserved.select tor ι (.inl j)) := by
  have eq := Y.graph_point (ψ.comp Q.ground.F.val.toRingHom) n (.inr (tor j)) ht
  rw [Pi.add_apply, hA.torus_origin U₀] at eq
  have he : (fun _ : Unit => t ()) = t := funext fun x => by cases x; rfl
  rw [he] at eq
  rw [Reserved.endpoint, point]
  exact eq.symm

end SectionConjecture.LogBound.TorusExpansion
