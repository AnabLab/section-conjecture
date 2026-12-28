import SectionConjecture.LogBound.TorusExpansion.BranchSamples
import SectionConjecture.LogBound.TorusExpansion.FiniteAnnulus

/-!
# The full analytic sample stays in a fixed annulus

Use the actual units of the translated torus at zero. The ordinary
group entries have been normalized to one and the logarithms acquire
their constant one on assembly. The same bounds apply to every level
and every complex embedding after the ground field has been fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.RankCircuits.EC MvPowerSeries ComplexGraph
open InverseChart FormalExtension Vertical.Family

local notation "w∞" => World.inf (RingEquiv.refl ℂ)
attribute [local instance] completedAlgebra FixedField.number

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k}

variable [Finite σ] [Finite ρ] [Finite τ] {h R : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {S : ArcSource l u}
  {A : OnTower Q.ground hv hw z S.b (S.a ^ 2)}

set_option maxHeartbeats 400000 in
theorem ArcSource.Matches.center_ne_zero (hA : S.Matches A)
    (norm : ∀ i, l.T.origin (u i) = 1) (i : Slots σ ρ P.a ⊕ τ) :
    A.expansion.chart.center i ≠ 0 := by
  obtain ⟨g, w, he, hg, hw'⟩ := hA
  change MvPowerSeries.coeff 0 (A.expansion.series i) ≠ 0
  rw [he, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  apply (map_ne_zero_iff _ Q.ground.F.val.toRingHom.injective).mp
  rcases i with (j | j) | j
  · change Q.ground.F.val.toRingHom (constantCoeff (g (.inl j))) ≠ 0
    rw [← constantCoeff_map, hg]
    change constantCoeff (scale S.b.J (S.a ^ 2 : k) (S.f (u j))) ≠ 0
    rw [scale_constant, S.inverse.origin, norm]
    exact one_ne_zero
  · change Q.ground.F.val.toRingHom (constantCoeff (1 + w j)) ≠ 0
    rw [map_add, map_one, map_add, map_one, ← constantCoeff_map, hw', scale_constant,
      RegularForms.entries_zero, add_zero]
    exact one_ne_zero
  · change Q.ground.F.val.toRingHom (constantCoeff (g (.inr j))) ≠ 0
    rw [← constantCoeff_map, hg]
    exact ((V.unit _ (regular_scale S.inverse V (S.a ^ 2 : k)) j).map constantCoeff).ne_zero

set_option maxHeartbeats 400000 in
theorem ArcSource.Matches.sample_annulus (hA : S.Matches A)
    (norm : ∀ i, l.T.origin (u i) = 1) (c : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ r < complexRadius Q A c ∧ 1 ≤ C ∧
      ∀ {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
        (α : Q.ground.F →+* ℂ) (n : ℕ) (t : Unit → ℂ), ‖t ()‖ < r →
        ∀ i, let y := (arcPoint α (Y.arc n) + value (displacement α (Y.arc n)) t) i
          y ≠ 0 ∧ ‖y‖ ≤ C ∧ ‖y⁻¹‖ ≤ C := by
  let p (a : (Q.ground.F →ₐ[ℚ] ℂ) × (Slots σ ρ P.a ⊕ τ)) :=
    a.1 (A.expansion.chart.center a.2)
  have nz : ∀ j, p j ≠ 0 := fun j =>
    (map_ne_zero_iff j.1 j.1.injective).mpr (hA.center_ne_zero norm j.2)
  obtain ⟨ε, C, pos, cap, bound⟩ := finite_annulus p nz
  obtain ⟨r, hr, radius, small⟩ := small_image Q A c pos
  refine ⟨r, C, hr, radius, cap, ?_⟩
  intro s d Y α n t ht i
  have inside : t ∈ w∞.disc (fun _ => r) := by
    rintro ⟨⟩
    exact ht
  have move := (small Y α n i t inside).2.2
  have eq : arcPoint α (Y.arc n) i = p (α.toRatAlgHom, i) :=
    arcPoint_eq α A.expansion Q.rule c (Y.targets n) i
  dsimp only [Pi.add_apply]
  rw [eq]
  exact bound (α.toRatAlgHom, i) _ move

variable {tor : Fin h ↪ τ} {lie : Fin h ↪ ρ ⊕ Fin P.a}
  {log : Fin h → MvPowerSeries (Fin h) k}

/-- Choose the graph sample on the smaller of the two time discs.
The full point and its reciprocal are uniformly bounded on all slots. -/
theorem ArcSource.LogOn.bounded_samples (hlog : S.LogOn V z tor lie log)
    (hA : S.Matches A) (norm : ∀ i, l.T.origin (u i) = 1) (c : ℕ) (recenter : Recenters)
    {ε : ℝ} (hε : 0 < ε)
    (hconv : ∀ (ψ : k →+* ℂ) j, w∞.Converges (fun _ => ε) (MvPowerSeries.map ψ (log j))) :
    ∃ r C : ℝ, 0 < r ∧ r < complexRadius Q A c ∧ 1 ≤ C ∧
      ∀ {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
        (ψ : k →+* ℂ) (n : ℕ) (t : Unit → ℂ), t () ≠ 0 → ‖t ()‖ < r →
      let α := ψ.comp Q.ground.F.val.toRingHom
      let slots := Reserved.select tor (lie.trans (Function.Embedding.inr (α := σ)))
      let δ := displacement α (Y.arc n)
      ∃ b : Reserved.Sample slots,
        b.time = t () ∧ b.point = arcPoint α (Y.arc n) + value δ t ∧
        b.delta = shift δ t ∧ b.log = shiftedLog δ slots (fun j => MvPowerSeries.map ψ (log j)) t ∧
        (∀ i, b.point i ≠ 0 ∧ ‖b.point i‖ ≤ C ∧ ‖(b.point i)⁻¹‖ ≤ C) ∧
        ∀ j, b.point (slots (.inr j)) - 1 = value δ t (slots (.inr j)) := by
  obtain ⟨r, hr, rad, get⟩ := hlog.branch_samples hA c recenter hε hconv
  obtain ⟨r', C, pos, _, cap, bound⟩ := hA.sample_annulus norm c
  refine ⟨min r r', C, lt_min hr pos, lt_of_le_of_lt (min_le_left _ _) rad, cap, ?_⟩
  intro s d Y ψ n t ne small α slots δ
  obtain ⟨first, second⟩ := lt_min_iff.mp small
  obtain ⟨b, time, point, shift, jet, lie⟩ := get Y ψ n t ne first
  refine ⟨b, time, point, shift, jet, ?_, lie⟩
  rw [point]
  exact bound Y α n t second

end
end SectionConjecture.LogBound.TorusExpansion
