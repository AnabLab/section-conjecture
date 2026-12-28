import SectionConjecture.LogBound.PointArc.Sum
import SectionConjecture.LogBound.TorusExpansion.OrdinaryArcError
import SectionConjecture.LogBound.TorusExpansion.SampleBaseMap

/-!
# Approximation at all the slots of a reserved sample

The ordinary coordinates use the truncated time series and an independent
error. The remaining coordinates are readings of the moving endpoint.
For the latter, identify the unperturbed Taylor series on the same sheet
before applying the endpoint estimate.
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
/-- The designated arguments of the Taylor inverse have the same
displacement as the actual affine entries, including at an arbitrary
embedding of the scalar field. -/
theorem ArcSource.Matches.affine_endpoint (hA : S.Matches A)
    (Y : Interpolation A c d) (ψ : k →+* ℂ) (n : ℕ)
    {slots : (Fin h ⊕ Fin h) ↪ (Slots σ ρ P.a ⊕ τ)} (b : Reserved.Sample slots)
    (t : Unit → ℂ) (ht : ‖t ()‖ < complexRadius Q A c)
    (point : ∀ i, b.point i =
      (World.inf (RingEquiv.refl ℂ)).sum (PowerSeries.map (ψ.comp Q.ground.F.val.toRingHom) (Y.arc n i)) t)
    (j : σ) :
    b.point (.inl (.inl j)) = ψ (l.T.origin (u j)) +
      value (displacement (ψ.comp Q.ground.F.val.toRingHom) (Y.arc n)) t (.inl (.inl j)) := by
  obtain ⟨F, _, origin, affine, _⟩ := hA.base_map Y ψ n
  have constant := origin (u j)
  rw [affine, PowerSeries.map, MvPowerSeries.constantCoeff_map] at constant
  have eq := Y.graph_point (ψ.comp Q.ground.F.val.toRingHom) n (.inl (.inl j)) ht
  rw [Pi.add_apply] at eq
  have he : (fun _ : Unit => t ()) = t := funext fun x => by cases x; rfl
  rw [he] at eq
  rw [point, ← constant]
  exact eq.symm

end SectionConjecture.LogBound.TorusExpansion

namespace SectionConjecture.LogBound.PointArc

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open PointRoots
open scoped Classical

variable {I J T M K F : Type} [Field K] [Field F] [CharZero K] [Fintype M] [Fintype I]
  {N : ℕ} [NeZero N] {σ : K →+* completedAt none}
  {w : M → completedAt none} {e : M → ℕ+} {g : M → ℝ}

omit [CharZero K] [NeZero N] in
/-- The common ordinary coordinates are exact. -/
theorem joined_common_near (P : J → K) (hP : ∀ i, P i ≠ 0)
    (ha : ∀ j, ‖w j‖ < rad e g j) (A : Sample T N σ w e g) (point : J ⊕ T → ℂ)
    (ordinary : ∀ j, σ (P j ^ N) = point (.inl j))
    {x k : ℝ} (endpoint : ∀ j, ‖A.value j - point (.inr j)‖ ≤ exp (-(x + k))) :
    ∀ i, ‖(join (constant P hP ha N σ) A).value i - point i‖ ≤ exp (-(x + k)) := by
  rintro (j | j)
  · change ‖(constant P hP ha N σ).value j - _‖ ≤ _
    rw [constant_value, ordinary, sub_self, norm_zero]
    exact (exp_pos _).le
  · exact endpoint j

/-- Spend one extra unit of linear depth on the two ordinary errors.
The endpoint estimate needs no such loss. -/
theorem joined_arc_near (ι : I ↪ M) (t : I) (b : J → I) (n : ℕ)
    (φ : F →+* K) (X : J → PowerSeries F) (P : J → K) (hP : ∀ i, P i ≠ 0)
    (hc : ∀ i, coefficients φ X i 0 ≠ 0) (ha : ∀ j, ‖w j‖ < rad e g j)
    (hp : ∀ i, Priced (coefficients φ X i) ι t (b i) n none σ N g)
    {θ : ℂ} (ht : w (ι t) ^ (e (ι t) : ℕ) = θ) (hP₀ : ∀ i, P i ^ N = coefficients φ X i 0)
    (A : Sample T N σ w e g) (point : J ⊕ T → ℂ)
    {D k : ℝ} (hk : 1 ≤ k)
    (err : ∀ i, ‖w (ι (b i)) ^ (e (ι (b i)) : ℕ)‖ ≤ exp (-((D + 2) * k)))
    (tail : ∀ i, ‖point (.inl i) - (PowerSeries.trunc (n + 1) (X i)).eval₂ (σ.comp φ) θ‖ ≤
      exp (-((D + 2) * k)))
    (endpoint : ∀ j, ‖A.value j - point (.inr j)‖ ≤ exp (-((D + 1) * k))) :
    ∀ i, ‖(join (arc ι t b n (coefficients φ X) P hP hc ha hp) A).value i - point i‖ ≤
      exp (-(D * k + k)) := by
  rintro (i | j)
  · have h := arc_power_error ι t b n φ X P hP hc ha hp ht hP₀ i (err i) (tail i)
    rw [Sample.power, RingHom.id_apply] at h
    have le : 2 ≤ exp k := by linarith [Real.add_one_le_exp k]
    refine h.trans ((mul_le_mul_of_nonneg_right le (exp_pos _).le).trans_eq ?_)
    rw [← exp_add]
    exact congrArg exp (by ring)
  · change ‖A.value j - point (.inr j)‖ ≤ _
    simpa only [add_mul, one_mul] using endpoint j

end SectionConjecture.LogBound.PointArc
