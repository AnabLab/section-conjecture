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

variable {K : Type} [Field K] {H : Type} [Group H] [TopologicalSpace H]

/-- The compatible torsion cocycles on the group of a pointed cover in Proposition 9.1
(`prop:pairtest`). The group acts on geometric points through `π`. -/
structure CoverCocycle (π : H →* SAV.GK K) (J : SAV.AbVar K) (ℓ : ℕ) where
  c : ℕ → H → J.Point (AlgebraicClosure K)
  locallyConstant : ∀ n, IsLocallyConstant (c n)
  crossed : ∀ n g h, c n (g * h) = c n g + J.act (π g) (c n h)
  torsion : ∀ n g, (ℓ ^ n : ℕ) • c n g = 0
  compatible : ∀ n g, ℓ • c (n + 1) g = c n g

variable [NumberField K]

/-- The local Kummer condition of Proposition 9.1 (`prop:pairtest`) at every place.
After evaluation along `f`, the local cocycle comes from a division point of `y v`. -/
def CoverCocycle.Localizes {π : H →* SAV.GK K} {J : SAV.AbVar K} {ℓ : ℕ}
    (C : CoverCocycle π J ℓ) (f : SAV.GK K → H)
    (y : ∀ v : SAV.Place K, J.Point v.Completion) : Prop :=
  ∀ n (v : SAV.Place K), ∃ Q : J.Point (AlgebraicClosure v.Completion),
    (ℓ ^ n : ℕ) • Q = J.toGeom v.Completion (y v) ∧
      ∀ g : SAV.GK v.Completion, (J.d v.Completion Q).val g =
        J.map (v.lift K).top (C.c n (f ((v.lift K).res g)))

/-- The simultaneous congruences used in the logarithm test of §6 (`eq:mv`).
At each torsion level one rational point must work at every place. -/
def PassesCoverTest (π : H →* SAV.GK K) (f : SAV.GK K → H) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], Odd ℓ →
    ∀ (J : SAV.AbVar K) (C : CoverCocycle π J ℓ) (y : ∀ v : SAV.Place K, J.Point v.Completion),
      C.Localizes f y → ∀ n : ℕ, ∃ P : J.Point K, ∀ v : SAV.Place K,
        ∃ Q : J.Point v.Completion,
          (ℓ ^ n : ℕ) • Q = y v - J.map (Algebra.ofId K v.Completion) P

/-- Proposition 9.1 (`prop:pairtest`) for a full section lifted to its pointed cover.
Pullback along the section gives a tower of locally Kummer classes, so `eq:twosha`
gives simultaneous descent at every level. -/
theorem passesCoverTest_of_section (π : H →* SAV.GK K) (s : SAV.GK K →* H)
    (hs : Continuous s) (hr : ∀ g, π (s g) = g) : PassesCoverTest π s := by
  intro ℓ _ _ J C y hy
  let z (n : ℕ) : J.Zn K (ℓ ^ n) := by
    refine ⟨⟨fun g => C.c n (s g), (C.locallyConstant n).comp_continuous hs, ?_⟩, ?_⟩
    · intro g h
      simp only [map_mul, C.crossed, hr]
    · exact Subtype.ext (funext fun g => C.torsion n (s g))
  refine exists_simultaneous_kummer J ℓ (fun n => J.mkHn K _ (z n)) ?_ y ?_
  · intro n
    rw [J.toWC_mk, J.toWC_mk, ← map_nsmul]
    exact congrArg (J.mkClass K) (Subtype.ext (funext fun g => C.compatible n (s g)))
  · intro n v
    obtain ⟨Q, hQ, hd⟩ := hy n v
    rw [J.resHn_mk]
    exact ⟨Q, hQ, J.resZn (v.lift K) _ (z n), Subtype.ext (funext hd), rfl⟩

end SectionConjecture.PartI
