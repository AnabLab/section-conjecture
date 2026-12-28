import SectionConjecture.LogBound.TorusExpansion.SampleBaseLeg
import SectionConjecture.LogBound.TorusExpansion.SampleEndpoint

/-!
# The prescribed base path for the returned branch

The finite neighbourhood tests and their tolerance are prescribed
before any digit targets. On a single time disc the radial leg lies
in every open certified by those tests, and ends at the actual
affine and torus coordinates of the untruncated sample.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open ComplexGraph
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

variable {h : ℕ}

set_option maxHeartbeats 400000 in
theorem ArcSource.Matches.sample_branch_leg (hA : S.Matches A)
    (gen : Algebra.adjoin k (Set.range u) = ⊤) (U₀ : V.Presentation u) (c : ℕ)
    (tor : Fin h ↪ τ) (lie : Fin h ↪ Slots σ ρ P.a)
    (Z : Finset (Localization.Away V.den)) {ε rad : ℝ} (hε : 0 < ε) (hr : 0 < rad) :
    ∃ r : ℝ, 0 < r ∧ r < complexRadius Q A c ∧
      ∀ {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
        (ψ : k →+* ℂ) (n : ℕ) (t : Unit → ℂ), ‖t ()‖ < r →
      ∀ b : Reserved.Sample (Reserved.select tor lie),
        (∀ i, b.point i = (World.inf (RingEquiv.refl ℂ)).sum (PowerSeries.map (ψ.comp Q.ground.F.val.toRingHom)
          (Y.arc n i)) t) →
      ∀ (N : Set ((Sol (algebraMap ℤ ℂ)) (Localization.Away V.den))), (∀ q : (Sol (algebraMap ℤ ℂ)) (Localization.Away V.den), (∀ a ∈ Z, dist (q a) (ψ (((Fractions.lift V.den l.T.origin (isUnit_iff_ne_zero.mpr V.regular)).toRingHom) a)) < ε) → q ∈ N) →
      ∃ p : C(unitInterval, N), (p 0).val.toRingHom = ψ.comp ((Fractions.lift V.den l.T.origin (isUnit_iff_ne_zero.mpr V.regular)).toRingHom) ∧
        (∀ i, (p 1).val (algebraMap l.T.R (Localization.Away V.den) (u i)) = b.point (.inl (.inl i))) ∧
        (∀ v, (fun j => (p v).val (V.coord (tor j)).val - ψ (V.atOrigin (tor j))) ∈
          (World.inf (RingEquiv.refl ℂ)).disc (fun _ => rad)) ∧
        (∀ j, (p 1).val (V.coord (tor j)).val = b.point (Reserved.select tor lie (.inl j))) ∧
        ∀ j, b.point (Reserved.select tor lie (.inl j)) = ψ (V.atOrigin (tor j)) +
          value (displacement (ψ.comp Q.ground.F.val.toRingHom) (Y.arc n)) t
            (Reserved.select tor lie (.inl j)) := by
  classical
  let c₀ (j : Fin h) : (Localization.Away V.den) := (V.coord (tor j)).val
  obtain ⟨r, pos, lt, path⟩ := hA.sample_leg gen c (Z ∪ Finset.univ.image c₀) (lt_min hε hr)
  refine ⟨r, pos, lt, ?_⟩
  intro s d Y ψ n t ht b hp N near
  let D := {q : (Sol (algebraMap ℤ ℂ)) (Localization.Away V.den) | q ∈ N ∧ ∀ j, dist (q (c₀ j)) (ψ (V.atOrigin (tor j))) < rad}
  have good (q : (Sol (algebraMap ℤ ℂ)) (Localization.Away V.den)) (hq : ∀ a ∈ Z ∪ Finset.univ.image c₀,
      dist (q a) (ψ (((Fractions.lift V.den l.T.origin (isUnit_iff_ne_zero.mpr V.regular)).toRingHom) a)) < min ε rad) : q ∈ D := by
    refine ⟨near q (fun a ha => (hq a (Finset.mem_union_left _ ha)).trans_le
      (min_le_left ..)), fun j => ?_⟩
    exact (hq _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem c₀ (Finset.mem_univ j)))).trans_le (min_le_right ..)
  obtain ⟨p, start, affine, last⟩ := path Y ψ n t ht b.point hp D good
  let f : C(unitInterval, N) :=
    ⟨fun v => ⟨(p v).val, (p v).property.1⟩,
      (continuous_subtype_val.comp p.continuous).subtype_mk _⟩
  refine ⟨f, start, affine, fun v j => ?_, fun j => last (tor j),
    hA.torus_endpoint U₀ Y ψ n tor lie b t (ht.trans lt) hp⟩
  have hj := (p v).property.2 j
  rw [dist_eq_norm] at hj
  exact hj

end SectionConjecture.LogBound.TorusExpansion
