import SectionConjecture.LogBound.SeedEstimates.DisplacedPair
import SectionConjecture.LogBound.TorusExpansion.CoverResidue
import SectionConjecture.LogBound.TorusCharts.PairedPullback

/-!
# Reading the supplied arc branch on the translated marking cover

Both the desk evaluation and the scalar-chart evaluation are read
on the given continuation. The origin is the arc lift of the selected
label. No additional choice of a point over the sampled tuple is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open SAV AV Vertical MvPowerSeries OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence OAI.NumberTheory.RankCircuits.EC
open SeedEstimates.CircleSeed.GeometricTree JointPlan.Centres

variable [Tangent.Current] {R J N : Type} [CommRing R] [Finite N] {D : Bare R J N} {v : J}

section

variable {E S Z : Type} [CommRing S] [CommRing E] [CommRing Z] [Algebra S E]
    {i : E →+* Z} {j : R →+* Z} {q : E →+* ℂ} {β : unitInterval → S →+* ℂ}

/-- The branch in `LivePlan.desk_legs` uses `i = RingHom.id E`.
The same identification holds on any further open above the cover. -/
theorem SeedEstimates.CircleSeed.GeometricTree.Bare.Branch.readout
    (b : D.Branch i j q β v) (e : R →+* E) (he : i.comp e = j) :
    (b.path 1).comp e = D.φ v ∧ (b.path 1).comp (algebraMap S E) = β 1 := by
  refine ⟨?_, b.above 1⟩
  rw [← b.finish, RingHom.comp_assoc, he, b.marked]

end

namespace TorusCharts.ScalarChart.Pullback

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k]
    {G : AbVar k} {n h : ℕ} {V : Family G n} {O : OriginChart G}
    {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
    {s : V.Normalized O} (M : U.Pullback s)
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]

variable [Module.Free (Localization.Away M.d) (M.Cover A)] [Module.Finite (Localization.Away M.d) (M.Cover A)] [Algebra.Etale (Localization.Away M.d) (M.Cover A)]

set_option maxHeartbeats 400000 in
theorem branch_residue (z : Fin h → (Localization.Away U.h))
    (het : (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away U.h)) z).Etale)
    (F : (Localization.Away U.h) →ₐ[k] MvPowerSeries (Fin h) k)
    (hz : ∀ a, constantCoeff (F a) = U.centre a)
    (hF : ∀ i, F (z i) = MvPowerSeries.C (U.centre (z i)) + X i)
    (ψ : k →+* ℂ) {r : Fin h → ℝ}
    (hu : ∀ a, (World.inf (RingEquiv.refl ℂ)).Converges r (MvPowerSeries.map ψ (F a)))
    (ι : R →+* A) (L : LiftPairing (S := (Localization.Away M.d)) (M.Cover A) k) (i : ℕ) (x : L.Γ i)
    (origin : L.arc i = M.zeroPoint) {β : unitInterval → (Localization.Away M.d) →+* ℂ}
    (b : D.Branch (RingHom.id (M.Cover A)) ((M.fromSpread A).comp ι)
      (L.arcAt i ψ x).toRingHom β v)
    (small : ∀ t, (fun j => β t (M.ψ (z j)) - ψ (U.centre (z j))) ∈ (World.inf (RingEquiv.refl ℂ)).disc r)
    (y : Fin h → ℂ) (last : ∀ j, β 1 (M.ψ (z j)) = ψ (U.centre (z j)) + y j) :
    let q := (b.path 1).comp (M.fromSpread A)
    q.comp ι = D.φ v ∧ y ∈ (World.inf (RingEquiv.refl ℂ)).disc r ∧ ∀ a, q (algebraMap (Localization.Away U.h) A a) =
      (World.inf (RingEquiv.refl ℂ)).sum (MvPowerSeries.map ψ (F a)) y := by
  have read (t : unitInterval) (j : Fin h) :
      b.path t (M.fromSpread A (algebraMap (Localization.Away U.h) A (z j))) = β t (M.ψ (z j)) := by
    rw [M.fromSpread_apply]
    exact RingHom.congr_fun (b.above t) _
  refine ⟨(b.readout ((M.fromSpread A).comp ι) (RingHom.id_comp _)).1, ?_⟩
  exact M.cover_residue z het F hz hF ψ hu b.path b.continuous 0
    ((L.pair i x).ofEq origin) b.start (fun t => by simp only [read]; exact small t)
    1 y (fun j => (read 1 j).trans (last j))

end TorusCharts.ScalarChart.Pullback
end SectionConjecture.LogBound
