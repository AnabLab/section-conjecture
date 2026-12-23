import OAI.NumberTheory.ShaAV.Finiteness
import OAI.NumberTheory.ShaAV.Pow.Points
import OAI.NumberTheory.ShaAV.Selmer.Finite

/-!
# Simultaneous Kummer descent

For the full section in Corollary 9.4 (`cor:full`), the arithmetic step of
Proposition 9.1 starts with local Kummer classes at every place. Finiteness of
the Tate–Shafarevich group gives one global point at each finite level.
-/

namespace SectionConjecture.PartI

/-- The vanishing in `eq:twosha` of §9. Multiplication by `ℓ` permutes the finite
range of a compatible sequence starting at zero, so every term is zero. -/
private theorem eq_zero_of_finite_range_of_smul_succ {G : Type*} [AddMonoid G] {ℓ : ℕ}
    (w : ℕ → G) (hfin : (Set.range w).Finite) (hzero : w 0 = 0)
    (hstep : ∀ i, ℓ • w (i + 1) = w i) (n : ℕ) : w n = 0 := by
  have hmem : (0 : G) ∈ Set.range w := ⟨0, hzero⟩
  have hmap : Set.MapsTo (ℓ • ·) (Set.range w) (Set.range w) := by
    rintro _ ⟨_ | i, rfl⟩
    · simpa only [hzero, smul_zero] using hmem
    · exact ⟨i, (hstep i).symm⟩
  have hsurj : Set.SurjOn (ℓ • ·) (Set.range w) (Set.range w) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨w (i + 1), Set.mem_range_self _, hstep i⟩
  have hinj := ((hfin.surjOn_iff_bijOn_of_mapsTo hmap).mp hsurj).injOn
  induction n with
  | zero => exact hzero
  | succ n ih =>
    apply hinj (Set.mem_range_self _) hmem
    simp only [hstep, ih, smul_zero]

/-- Proposition 9.1 (`prop:pairtest`), last paragraph. Suppose the Weil–Châtelet
images of the classes `x n` are compatible under multiplication by `ℓ` and their
local Kummer representatives are `y v`. At each level a single rational point
represents all the `y v` modulo `ℓ ^ n`, as needed for the test `eq:mv` of §6. -/
theorem exists_simultaneous_kummer {K : Type} [Field K] [NumberField K] (J : SAV.AbVar K)
    (ℓ : ℕ) [Fact ℓ.Prime] (x : ∀ n : ℕ, J.Hn K (ℓ ^ n))
    (hstep : ∀ n, ℓ • J.toWC K (ℓ ^ (n + 1)) (x (n + 1)) = J.toWC K (ℓ ^ n) (x n))
    (y : ∀ v : SAV.Place K, J.Point v.Completion)
    (hy : ∀ n (v : SAV.Place K), J.IsKummer v.Completion (ℓ ^ n) (y v)
      (J.resHn (v.lift K) (ℓ ^ n) (x n))) (n : ℕ) :
    ∃ P : J.Point K, ∀ v : SAV.Place K, ∃ Q : J.Point v.Completion,
      (ℓ ^ n : ℕ) • Q = y v - J.map (Algebra.ofId K v.Completion) P := by
  let w (i : ℕ) := J.toWC K (ℓ ^ i) (x i)
  have hfin : (Set.range w).Finite := by
    have hSha : (J.Sha K : Set (J.H1 K)).Finite := Set.finite_coe_iff.mp (SAV.main K J)
    apply hSha.subset
    rintro _ ⟨i, rfl⟩
    exact (J.mem_sel_iff K _ (x i)).mp fun v => ⟨y v, hy i v⟩
  have hzero : w 0 = 0 := by
    have h : (ℓ ^ 0 : ℕ) • w 0 = 0 := by
      unfold w
      rw [← map_nsmul, J.smul_Hn, map_zero]
    simpa only [pow_zero, one_smul] using h
  have hw := eq_zero_of_finite_range_of_smul_succ w hfin hzero hstep n
  obtain ⟨P, hP⟩ := (J.toWC_eq_zero K _ (x n)).mp hw
  refine ⟨P, fun v => ?_⟩
  have hn := SAV.AbVar.level_pos ℓ n
  apply (J.pointHn_eq_zero v.Completion hn _).mp
  rw [map_sub, sub_eq_zero]
  exact ((J.isKummer_iff _ hn _ _).mp (hy n v)).trans
    ((J.isKummer_iff _ hn _ _).mp (hP.res (v.lift K))).symm

end SectionConjecture.PartI
