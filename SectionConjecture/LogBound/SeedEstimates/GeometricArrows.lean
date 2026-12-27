import SectionConjecture.LogBound.SeedEstimates.GeometricCoordinates

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree MatrixApprox
open scoped LaurentSeries

variable {R P : Type} [CommRing R] {i j : FI} {φ : P → R →+* ℂ}
  {B : P → PointComparison i} {C : P → PointComparison j}

omit [CommRing R] in
/-- The ordinary Betti matrix, in each nominated pair of frames. -/
theorem Arrow.betti_matrix (a : Arrow R i j) :
    ∀ᵂ M, ∀ {I J : Type} [FrameIx I] [FrameIx J] (e : i.α ≃ I) (q : j.α ≃ J),
      Coordinates i e → Coordinates j q →
      ∃ β : iMat ℚ J I,
        ☆((⟨⬡(ixOf I), ⬡(ixOf J), β⟩ : Σ k l : FI, Matrix l k ℚ) = ⟨i, j, a.betti⟩) ∧
        asMat ℚ J I β = (a.betti.submatrix q.symm e.symm).map (Rat.castHom (★ℚ)) := by
  have one (rs : j.α × i.α) :
      ∀ᵂ M, ∀ {I J : Type} [FrameIx I] [FrameIx J] (e : i.α ≃ I) (q : j.α ≃ J),
        Coordinates i e → Coordinates j q → ∀ β : iMat ℚ J I,
        ☆((⟨⬡(ixOf I), ⬡(ixOf J), β⟩ : Σ k l : FI, Matrix l k ℚ) = ⟨i, j, a.betti⟩) →
        asMat ℚ J I β (q rs.1) (e rs.2) = (a.betti rs.1 rs.2 : ★ℚ) := by
    eventually M =>
    intro I J _ _ e q he hq β hβ
    rw [‡(ratCast_fixed (a.betti rs.1 rs.2))]
    unfold asMat
    rw [of_apply]
    transfer +merge [hβ, hq.2 rs.1, he.2 rs.2]
    rename_i h k
    cases hβ
    cases h
    cases k
    rfl
  have all := Filter.eventually_all.mpr one
  eventually M =>
  intro I J _ _ e q he hq
  obtain ⟨β,hβ⟩ : ∃ β : iMat ℚ J I,
      ☆((⟨⬡(ixOf I), ⬡(ixOf J), β⟩ : Σ k l : FI, Matrix l k ℚ) = ⟨i, j, a.betti⟩) := by
    transfer +merge [he.1, hq.1]
    rename_i h k
    cases h
    cases k
    exact ⟨_, rfl⟩
  refine ⟨β, hβ, ?_⟩
  ext r s
  obtain ⟨r,rfl⟩ := q.surjective r
  obtain ⟨s,rfl⟩ := e.surjective s
  rw [map_apply, submatrix_apply, q.symm_apply_apply, e.symm_apply_apply]
  exact ‡all (r,s) e q he hq β hβ

/-- The de Rham matrix at each pick follows from the same finite entry
tests used by `Stage.entries`. -/
theorem Arrow.dr_matrix (a : Arrow R i j) (φ : P → R →+* ℂ) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale} (u : Stage R P S)
      {I J : Type} [FrameIx I] [FrameIx J] (e : i.α ≃ I) (q : j.α ≃ J),
      Coordinates i e → Coordinates j q → ∀ p : S.Pick,
      (∀ r s, S.twist p (u.ψ (a.dr r s)) = ☆(φ ⬡(u.mark p) (a.dr r s))) →
      ∃ A : iMat ℂ J I,
        ☆((⟨⬡(ixOf I), ⬡(ixOf J), A⟩ : Σ k l : FI, Matrix l k ℂ) =
          ⟨i, j, a.dr.map (φ ⬡(u.mark p))⟩) ∧
        ((a.dr.map u.ψ).submatrix q.symm e.symm).map (S.twist p) = asMat ℂ J I A := by
  have one (rs : j.α × i.α) :
      ∀ᵂ M, ∀ {I J : Type} [FrameIx I] [FrameIx J] (e : i.α ≃ I) (q : j.α ≃ J),
        Coordinates i e → Coordinates j q → ∀ (z : ★P) (A : iMat ℂ J I),
        ☆((⟨⬡(ixOf I), ⬡(ixOf J), A⟩ : Σ k l : FI, Matrix l k ℂ) =
          ⟨i, j, a.dr.map (φ z)⟩) →
        ☆(φ z (a.dr rs.1 rs.2)) = asMat ℂ J I A (q rs.1) (e rs.2) := by
    eventually M =>
    intro I J _ _ e q he hq z A hA
    unfold asMat
    rw [of_apply]
    transfer +merge [hA, hq.2 rs.1, he.2 rs.2]
    rename_i h k
    cases hA
    cases h
    cases k
    rfl
  have all := Filter.eventually_all.mpr one
  eventually M =>
  intro _ _ S u I J _ _ e q he hq p hp
  obtain ⟨A,hA⟩ : ∃ A : iMat ℂ J I,
      ☆((⟨⬡(ixOf I), ⬡(ixOf J), A⟩ : Σ k l : FI, Matrix l k ℂ) =
        ⟨i, j, a.dr.map (φ ⬡(u.mark p))⟩) := by
    transfer +merge [he.1, hq.1]
    rename_i h k
    cases h
    cases k
    exact ⟨_, rfl⟩
  refine ⟨A, hA, ?_⟩
  ext r s
  obtain ⟨r,rfl⟩ := q.surjective r
  obtain ⟨s,rfl⟩ := e.surjective s
  rw [map_apply, submatrix_apply, q.symm_apply_apply, e.symm_apply_apply, map_apply, hp]
  exact ‡all (r,s) e q he hq _ A hA

/-- The fixed ordinary arrow realizes the two marked stage comparisons.
Both its Betti component and its reference dyadic component use that one
ordinary rational matrix in the same frames. -/
theorem Arrow.realizes (a : Arrow R i j) (agree : a.agrees φ B C) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale} (u : Stage R P S)
      {I J : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      [Fintype J] [DecidableEq J] [FrameIx J]
      (e : i.α ≃ I) (q : j.α ≃ J) (b : S.Pick → internalDiagram I)
      (c : S.Pick → internalDiagram J), Coordinates i e → Coordinates j q →
      (∀ p, ☆((⟨⬡(ixOf I), ⬡(b p)⟩ : Σ k : FI, PointComparison k) =
        ⟨i, B ⬡(u.mark p)⟩)) →
      (∀ p, ☆((⟨⬡(ixOf J), ⬡(c p)⟩ : Σ k : FI, PointComparison k) =
        ⟨j, C ⬡(u.mark p)⟩)) →
      (∀ p r s, S.twist p (u.ψ (a.dr r s)) = ☆(φ ⬡(u.mark p) (a.dr r s))) →
      let f := (a.dr.map u.ψ).submatrix q.symm e.symm
      let g := a.betti.submatrix q.symm e.symm
      (ComparisonFamily.fromPointComparison S.twist I b).Realizes
        (ComparisonFamily.fromPointComparison S.twist J c) f (fun _ => g)
          (g.map (Rat.castHom (★ℚ_[2]))) := by
  eventually M =>
  intro _ _ S u I J _ _ _ _ _ _ e q b c he hq hb hc h f g
  have := ‡localComparison S.twist
  obtain ⟨β, hβ, std⟩ := ‡(a.betti_matrix) e q he hq
  apply LocalComparison.realizes I J b c f g β std
  intro p
  obtain ⟨A,hA,hf⟩ := ‡(a.dr_matrix φ) u e q he hq p (h p)
  refine ⟨A, hf, ?_⟩
  transfer +merge [hβ, hA, hb p, hc p]
  rename_i hb hc
  cases hβ
  cases hA
  cases hb
  cases hc
  exact agree _


section
variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
  {I J : Type} [Fintype I] [DecidableEq I] [FrameIx I]
  [Fintype J] [DecidableEq J] [FrameIx J]
  {X : ComparisonFamily S.diagram I} {Y : ComparisonFamily S.diagram J}

/-- Record both matrices with the original arrows, in the actual frames. -/
theorem Arrow.same (a : Arrow R i j) (u : Stage R P S)
    (e : i.α ≃ I) (q : j.α ≃ J) (he : Coordinates i e) (hq : Coordinates j q)
    (h : X.Realizes Y ((a.dr.map u.ψ).submatrix q.symm e.symm)
      (fun _ => a.betti.submatrix q.symm e.symm)
      ((a.betti.submatrix q.symm e.symm).map (Rat.castHom (★ℚ_[2])))) :
    let f := (a.dr.map u.ψ).submatrix q.symm e.symm
    u.sameArrow ⟨i, j, a⟩ {I := I, J := J, dr := f, betti := X.rat Y f} := by
  refine ⟨e, q, he, hq, ?_, ?_⟩
  · change ((a.dr.map u.ψ).submatrix q.symm e.symm).submatrix q e = _
    ext r s
    simp
  · intro p
    change (X.rat Y _ p).submatrix q e = a.betti
    rw [← h.rat]
    ext r s
    simp

end

section
variable {I J : Type} [Fintype I]

omit [CommRing R] in
theorem Arrow.epi (a : Arrow R i j) (e : i.α ≃ I) (q : j.α ≃ J)
    (h : Function.Surjective a.betti.mulVec) :
    Function.Surjective (a.betti.submatrix q.symm e.symm).mulVec := by
  intro y
  obtain ⟨x, hx⟩ := h (y ∘ q)
  refine ⟨x ∘ e.symm, ?_⟩
  rw [submatrix_mulVec_equiv]
  simp [Function.comp_assoc, hx]

omit [CommRing R] in
theorem Arrow.mono (a : Arrow R i j) (e : i.α ≃ I) (q : j.α ≃ J)
    (h : Function.Injective a.betti.mulVec) :
    Function.Injective (a.betti.submatrix q.symm e.symm).mulVec := by
  intro x y hxy
  rw [submatrix_mulVec_equiv, submatrix_mulVec_equiv] at hxy
  exact e.surjective.injective_comp_right (h (q.symm.surjective.injective_comp_right hxy))

end

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
