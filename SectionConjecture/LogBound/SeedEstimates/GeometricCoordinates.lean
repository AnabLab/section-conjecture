import SectionConjecture.LogBound.SeedEstimates.GeometricTree

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree MatrixApprox
open scoped LaurentSeries

/-- A fixed finite index has its *ordered* coordinates at all sufficiently good worlds.
The argument also applies to the empty index. -/
theorem Coordinates.fixed (n : FI) :
    ∀ᵂ M, ∃ e : n.α ≃ Ix.E ☆n, Coordinates n e := by
  have coord (i : n.α) :
      ∀ᵂ M, ∃ y : Ix.E ☆n, ☆((⟨⬡(☆n), ⬡y⟩ : Σ k : FI, k.α) = ⟨n, i⟩) := by
    eventually M =>
    transfer
    exact ⟨i, rfl⟩
  have unique (ij : n.α × n.α) :
      ∀ᵂ M, ∀ y : Ix.E ☆n, ☆((⟨⬡(☆n), ⬡y⟩ : Σ k : FI, k.α) = ⟨n, ij.1⟩) →
        ☆((⟨⬡(☆n), ⬡y⟩ : Σ k : FI, k.α) = ⟨n, ij.2⟩) → ij.1 = ij.2 := by
    eventually M =>
    intro y h k
    by_contra hne
    transfer +keep [h, k]
    exact hne (eq_of_heq (Sigma.mk.inj (h.symm.trans k)).2)
  have co := Filter.eventually_all.mpr coord
  have un := Filter.eventually_all.mpr unique
  eventually M =>
  have := ‡indexWorld
  have := ‡(Ix.finite_fixed n)
  choose f hf using fun i => ‡co i
  refine ⟨Equiv.ofBijective f ?_, rfl, ?_⟩
  · refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro i j hij
      exact ‡un (i,j) (f j) (hij ▸ hf i) (hf j)
    · apply Nat.cast_injective (R := ★ℕ)
      rw [IndexWorld.card, ‡(natCast_fixed (Fintype.card n.α))]
      transfer
      rfl
  · exact hf

/-- The ordered sum uses the same internal frame as the sum of the two
specified ordinary bases. -/
theorem Coordinates.sum (m n : FI) :
    ∀ᵂ M, ∀ [IndexWorld M] {I J : Type} [FrameIx I] [FrameIx J]
      (e : m.α ≃ I) (q : n.α ≃ J), Coordinates m e → Coordinates n q →
      Coordinates (FI.of (m.α ⊕ n.α)) (e.sumCongr q) := by
  have left (i : m.α) :
      ∀ᵂ M, ∀ (a b : Ix) (x : a.E) (y : (a.sum b).E),
        ☆((⟨a, x⟩ : Σ k : FI, k.α) = ⟨m, i⟩) → b = ☆n →
        ☆(y = Sum.inl x) →
        ☆((⟨⬡(a.sum b), y⟩ : Σ k : FI, k.α) = ⟨FI.of (m.α ⊕ n.α), Sum.inl i⟩) := by
    eventually M =>
    intro a b x y h k l
    transfer +merge [h, k, l]
    cases h
    cases k
    cases l
    rfl
  have right (i : n.α) :
      ∀ᵂ M, ∀ (a b : Ix) (x : b.E) (y : (a.sum b).E),
        a = ☆m → ☆((⟨b, x⟩ : Σ k : FI, k.α) = ⟨n, i⟩) →
        ☆(y = Sum.inr x) →
        ☆((⟨⬡(a.sum b), y⟩ : Σ k : FI, k.α) = ⟨FI.of (m.α ⊕ n.α), Sum.inr i⟩) := by
    eventually M =>
    intro a b x y h k l
    transfer +merge [h, k, l]
    cases h
    cases k
    cases l
    rfl
  have hl := Filter.eventually_all.mpr left
  have hr := Filter.eventually_all.mpr right
  eventually M =>
  intro _ I J _ _ e q he hq
  constructor
  · change Ix.sum (ixOf I) (ixOf J) = _
    rw [he.1, hq.1]
    unfold Ix.sum
    transfer
    rfl
  · rintro (i | i)
    · exact ‡hl i _ _ _ _ (he.2 i) hq.1 (toIx_inl I J (e i))
    · exact ‡hr i _ _ _ _ he.1 (hq.2 i) (toIx_inr I J (q i))

variable {R P : Type} [CommRing R]
  {n : FI} {B : P → PointComparison n}

/-- The ordinary vanishing of the logarithm at all marks gives stillness of any
matched stage family, including the actual output family. -/
theorem Stage.matches_still (Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n)
    (hB : ∀ z, (B z).N = 0) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale} (u : Stage R P S)
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I},
      u.matches n B Y X F → X.Still := by
  eventually M =>
  intro _ _ S u I _ _ _ X F h
  obtain ⟨e, b, he, hb, rfl, rfl⟩ := h
  have := ‡localComparison S.twist
  apply LocalComparison.still
  intro p
  transfer +merge [hb p]
  rename_i h
  cases h
  exact hB _

/-- An internal vertex may use the externalization of its fixed ordinary frame.
The marked points are those of the common stage, and no comparison or gauge is
chosen from a previously supplied evaluated derivation. -/
theorem Stage.fixed_marks (B : P → PointComparison n) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale} (u : Stage R P S),
      ∃ b : S.Pick → internalDiagram (Ix.E ☆n),
        ∀ p, ☆((⟨⬡(☆n), ⬡(b p)⟩ : Σ k : FI, PointComparison k) =
          ⟨n, B ⬡(u.mark p)⟩) := by
  eventually M =>
  intro _ _ S u
  refine ⟨fun p => ✧(B ⬡(u.mark p)), fun p => ?_⟩
  transfer +merge
  rfl

/-- External rational casts agree with a *fixed* ordinary entry. -/
theorem ratCast_fixed (r : ℚ) : ∀ᵂ M, (r : ★ℚ) = ☆r := by
  have int_fixed (z : ℤ) : ∀ᵂ M, (z : ★ℤ) = ☆z := by
    induction z using Int.induction_on with
    | zero =>
      eventually M =>
      rw [Int.cast_zero]
      transfer
      rfl
    | succ n ih =>
      eventually M =>
      rw [Int.cast_add, Int.cast_one, ‡ih]
      transfer
      rfl
    | pred n ih =>
      eventually M =>
      rw [Int.cast_sub, Int.cast_one, ‡ih]
      transfer
      rfl
  eventually M =>
  have hn := ‡(int_fixed r.num)
  have hd := ‡(natCast_fixed r.den)
  change (r.num : ★ℚ) / r.den = _
  transfer [hn, hd]
  simp only [Int.cast_id, Nat.cast_id] at hn hd
  rw [hn, hd]
  exact Rat.num_div_den _

/-- Marks at a sum are taken from its two children at the very same pick. -/
theorem Stage.sum_marks {m : FI} (A : P → PointComparison m) (B : P → PointComparison n) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale} (u : Stage R P S)
      {I J : Type} [FrameIx I] [FrameIx J] (a : S.Pick → internalDiagram I)
      (b : S.Pick → internalDiagram J),
      (∀ p, ☆((⟨⬡(ixOf I), ⬡(a p)⟩ : Σ k : FI, PointComparison k) =
        ⟨m, A ⬡(u.mark p)⟩)) →
      (∀ p, ☆((⟨⬡(ixOf J), ⬡(b p)⟩ : Σ k : FI, PointComparison k) =
        ⟨n, B ⬡(u.mark p)⟩)) →
      let w : S.Pick → internalDiagram (I ⊕ J) := fun p => ✧((⬡(a p)).sum ⬡(b p))
      ∀ p, ☆((⟨⬡(ixOf (I ⊕ J)), ⬡(w p)⟩ : Σ k : FI, PointComparison k) =
        ⟨FI.of (m.α ⊕ n.α), (A ⬡(u.mark p)).sum (B ⬡(u.mark p))⟩) := by
  eventually M =>
  intro _ _ S u I J _ _ a b ha hb w p
  unfold w
  transfer +merge [ha p, hb p]
  rename_i h k
  cases h
  cases k
  rfl

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
