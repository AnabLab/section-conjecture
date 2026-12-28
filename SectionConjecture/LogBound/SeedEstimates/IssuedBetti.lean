import SectionConjecture.LogBound.SeedEstimates.BettiNumerator

/-!
# Identification on the issued wire

Trmark 306–318. The finite arrow at a measured vertex has the exact
entries of the cleared ordinary arrow in the chosen ordered frames.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid DigitWindows
open scoped Grid Alphabet

private theorem fixed_integer (z : ℤ) : ∀ᵂ M, (z : ★ℤ) = ☆z := by
  have natural (n : ℕ) : ∀ᵂ M, ((n : ℤ) : ★ℤ) = ☆(n : ℤ) := by
    induction n with
    | zero =>
      eventually M =>
      rw [Nat.cast_zero, Int.cast_zero]
      transfer
      rfl
    | succ n ih =>
      eventually M =>
      rw [Nat.cast_succ, Int.cast_add, Int.cast_one, ‡ih]
      transfer
      simp
  have e : z = (z.toNat : ℤ) - ((-z).toNat : ℤ) := by omega
  obtain ⟨n, m, rfl⟩ : ∃ n m : ℕ, z = (n : ℤ) - m := ⟨_, _, e⟩
  eventually M =>
  rw [Int.cast_sub, ‡(natural n), ‡(natural m)]
  transfer
  rfl

variable {R : Type} {i j : FI}

/-- Transfer the ordered entries at all bands at once. The matrix may vary
with the observation, as happens for the nominated dyadic frames. -/
theorem Coordinates.matrix_entries (i j : FI) (T : Type) [Nonempty T] :
    ∀ᵂ M, ∀ {I J : Type} [FrameIx I] [FrameIx J] (e : i.α ≃ I) (q : j.α ≃ J),
      Coordinates i e → Coordinates j q → ∀ C : ★(Matrix j i T),
      ∃ β : iMat T J I,
        ☆((⟨⬡(ixOf I), ⬡(ixOf J), β⟩ : Σ k l : FI, Matrix l k T) = ⟨i, j, C⟩) ∧
        ∀ r s, asMat T J I β (q r) (e s) = ☆(C r s) := by
  have entry (rs : j.α × i.α) :
      ∀ᵂ M, ∀ {I J : Type} [FrameIx I] [FrameIx J] (e : i.α ≃ I) (q : j.α ≃ J),
        Coordinates i e → Coordinates j q → ∀ C : ★(Matrix j i T), ∀ β : iMat T J I,
        ☆((⟨⬡(ixOf I), ⬡(ixOf J), β⟩ : Σ k l : FI, Matrix l k T) = ⟨i, j, C⟩) →
        asMat T J I β (q rs.1) (e rs.2) = ☆(C rs.1 rs.2) := by
    eventually M =>
    intro I J _ _ e q he hq C β hβ
    unfold asMat
    rw [of_apply]
    transfer +merge [hβ, hq.2 rs.1, he.2 rs.2]
    rename_i h k
    cases hβ
    cases h
    cases k
    rfl
  have all := Filter.eventually_all.mpr entry
  eventually M =>
  intro I J _ _ e q he hq C
  obtain ⟨β,hβ⟩ : ∃ β : iMat T J I,
      ☆((⟨⬡(ixOf I), ⬡(ixOf J), β⟩ : Σ k l : FI, Matrix l k T) = ⟨i, j, C⟩) := by
    transfer +merge [he.1, hq.1]
    rename_i h k
    cases h
    cases k
    exact ⟨_, rfl⟩
  exact ⟨β, hβ, fun r s => ‡all (r,s) e q he hq C β hβ⟩

/-- The finite label map for an issued dyadic reset, in the chosen frames. -/
theorem Coordinates.issued_reset (i j : FI) :
    ∀ᵂ M, ∀ [BandRules M] {I J : Type} [FrameIx I] [FrameIx J] [Fintype I] [Fintype J]
      (e : i.α ≃ I) (q : j.α ≃ J), Coordinates i e → Coordinates j q →
      ∀ (C : ★(Matrix j i ℤ_[2])) (K : Band),
      ∃ F : Matrix J I (★ℤ_[2]), (∀ r s, F (q r) (e s) = ☆(C r s)) ∧
        ☆(HEq ⬡(K.pMap F) (copP K C)) := by
  eventually M =>
  intro _ I J _ _ _ _ e q he hq C K
  obtain ⟨β, eq, read⟩ := ‡(Coordinates.matrix_entries i j ℤ_[2]) e q he hq C
  refine ⟨_, read, ?_⟩
  rw [Band.pMap_asMat]
  unfold Band.mapP
  transfer +merge [eq]
  cases eq
  rfl

/-- Use the stage's Betti equality to identify the actual finite map on
the band, retaining a denominator valid for the lattice calculation. -/
theorem Arrow.issued_betti (f : Arrow R i j) :
    ∀ᵂ M, ∀ [BandRules M] {I J : Type} [FrameIx I] [FrameIx J] [Fintype I] [Fintype J]
      (e : i.α ≃ I) (q : j.α ≃ J), Coordinates i e → Coordinates j q →
      ∀ (r : Matrix J I ℚ), r.submatrix q e = f.betti → ∀ K : Band,
      ∃ F, Numer (r.map (Rat.castHom (★ℚ_[2]))) F ∧
        ☆(HEq ⬡(K.pMap F) (copZ K f.cleared.val)) := by
  have entry (t : j.α × i.α) :
      ∀ᵂ M, ☆(⬡(☆(f.cleared.val)) t.1 t.2) = (f.cleared.val t.1 t.2 : ★ℤ) := by
    eventually M =>
    rw [‡(fixed_integer (f.cleared.val t.1 t.2))]
    transfer +merge
    rfl
  have fixed := Filter.eventually_all.mpr entry
  eventually M =>
  intro _ I J _ _ _ _ e q he hq r same K
  obtain ⟨F, num, h⟩ := f.numer_at e q same K
  obtain ⟨β, eq, read⟩ := ‡(Coordinates.matrix_entries i j ℤ) e q he hq ☆(f.cleared.val)
  have entries : asMat ℤ J I β =
      (f.cleared.val.submatrix q.symm e.symm).map (Int.castRingHom (★ℤ)) := by
    ext y x
    obtain ⟨s, rfl⟩ := q.surjective y
    obtain ⟨t, rfl⟩ := e.surjective x
    rw [read, map_apply, submatrix_apply, q.symm_apply_apply, e.symm_apply_apply]
    exact ‡fixed (s,t)
  refine ⟨F, num, ?_⟩
  rw [h, ← entries, Band.zMap_asMat]
  unfold Band.mapZ
  transfer +merge [eq]
  cases eq
  rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
