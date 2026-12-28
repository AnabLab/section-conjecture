import SectionConjecture.Phase2.AllHigh.FlagDegeneration

/-!
# Coordinate elimination for images of endomorphism matrices

In §3, `lem:ax-product` of *The Abelian Zilber–Pink Conjecture* (24 September 2026),
the limiting factors of an abelian direction must again be algebraic. Work with
endomorphisms up to a positive integer multiple and use Poincaré reducibility in the
form `x * y * x = N • x`. This lets us eliminate one coordinate at a time and
express each limiting factor as the image of a single endomorphism.
-/

namespace SectionConjecture.Phase2.AllHigh

/-- A ring that is von Neumann regular up to positive integer multiples admits a
common retraction on the selected coordinate of finitely many columns. The retraction
is a right linear combination of those columns, as needed for the flag filtration in
§3, `lem:ax-product`, of *The Abelian Zilber–Pink Conjecture*. -/
theorem exists_column_retraction {R : Type*} [Ring R]
    (hR : ∀ x : R, ∃ y : R, ∃ N : ℕ, 0 < N ∧ x * y * x = N • x)
    {s n : ℕ} (X : Fin n → Fin s → R) (j : Fin s) :
    ∃ (a : Fin s → R) (N : ℕ), 0 < N ∧
      (∃ c : Fin n → R, ∀ l, a l = ∑ i, X i l * c i) ∧
      ∀ i, a j * X i j = N • X i j := by
  have step (I : Finset (Fin n)) :
      ∃ (a : Fin s → R) (N : ℕ), 0 < N ∧
        (∃ c : Fin n → R, ∀ l, a l = ∑ i, X i l * c i) ∧
        ∀ i ∈ I, a j * X i j = N • X i j := by
    induction I using Finset.induction_on with
    | empty => exact ⟨0, 1, Nat.one_pos, ⟨0, fun l => by simp⟩, by simp⟩
    | insert b I hb ih =>
      obtain ⟨a, N, hN, ⟨c, hc⟩, hI⟩ := ih
      let u (l : Fin s) := N • X b l - a l * X b j
      let v := N • (1 : R) - a j
      obtain ⟨y, m, hm, hu⟩ := hR (u j)
      let a' (l : Fin s) := m • a l + u l * y * v
      refine ⟨a', m * N, Nat.mul_pos hm hN, ?_, ?_⟩
      · let cU (i : Fin n) := (if i = b then N • (1 : R) else 0) - c i * X b j
        have hcU (l : Fin s) : (∑ i, X i l * cU i) = u l := by
          simp only [cU, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true, Algebra.mul_smul_comm, mul_one, ← mul_assoc,
            ← Finset.sum_mul, ← hc, u]
        refine ⟨fun i => m • c i + cU i * y * v, fun l => ?_⟩
        simp only [a', mul_add, Finset.sum_add_distrib, Algebra.mul_smul_comm, ← Finset.smul_sum,
          ← mul_assoc, ← Finset.sum_mul, ← hc, hcU]
      · have hv (r : R) : v * r = N • r - a j * r := by
          simp only [v, sub_mul, Algebra.smul_mul_assoc, one_mul]
        have hAct (r : R) : a' j * r = m • (a j * r) + (u j * y) * (v * r) := by
          simp only [a', add_mul, Algebra.smul_mul_assoc, mul_assoc]
        intro i hi
        rcases Finset.mem_insert.mp hi with hi | hi
        · subst i
          rw [hAct, hv]
          change m • (a j * X b j) + u j * y * u j = _
          rw [hu, ← nsmul_add, mul_nsmul']
          congr 1
          simp [u]
        · have hz : v * X i j = 0 := by rw [hv, hI i hi, sub_self]
          rw [hAct, hz, mul_zero, add_zero, hI i hi, mul_nsmul']
  obtain ⟨a, N, hN, hc, h⟩ := step Finset.univ
  exact ⟨a, N, hN, hc, fun i => h i (Finset.mem_univ i)⟩

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {s : ℕ}
variable {R : Type*} [Ring R] {n : ℕ}

/-- A column of a matrix of endomorphisms acting in the representation `D`. -/
def columnMap (D : R →+* Module.End ℂ V) (x : Fin s → R) : V →ₗ[ℂ] (Fin s → V) :=
  LinearMap.pi fun l ↦ D (x l)

/-- The sum of the images of the columns. For the Lie representation these are the
subspaces used in §3, `lem:ax-product`. -/
def columnSpace (D : R →+* Module.End ℂ V) (X : Fin n → Fin s → R) :
    Submodule ℂ (Fin s → V) :=
  ⨆ i, LinearMap.range (columnMap D (X i))

/-- A right linear combination of the columns takes values in their common span. -/
theorem range_columnMap_le (D : R →+* Module.End ℂ V) {X : Fin n → Fin s → R}
    {a : Fin s → R} (ha : ∃ c : Fin n → R, ∀ l, a l = ∑ i, X i l * c i) :
    LinearMap.range (columnMap D a) ≤ columnSpace D X := by
  obtain ⟨c, hc⟩ := ha
  rintro _ ⟨v, rfl⟩
  have he : columnMap D a v = ∑ i, columnMap D (X i) (D (c i) v) := by
    funext l
    simp [columnMap, hc, Finset.sum_apply, LinearMap.sum_apply]
  rw [he]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  exact (le_iSup (fun i ↦ LinearMap.range (columnMap D (X i))) i) ⟨D (c i) v, rfl⟩

/-- A column acting as a multiple of the identity on the projected generators acts that
way on the entire projected subspace. -/
theorem column_action (D : R →+* Module.End ℂ V) {X : Fin n → Fin s → R}
    {a : Fin s → R} {N : ℕ} {j : Fin s} (h : ∀ i, a j * X i j = N • X i j)
    {x : Fin s → V} (hx : x ∈ columnSpace D X) : D (a j) (x j) = N • x j := by
  let L : (Fin s → V) →ₗ[ℂ] V := (D (a j) - N • LinearMap.id).comp (LinearMap.proj j)
  have he : columnSpace D X ≤ LinearMap.ker L := by
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨v, rfl⟩
    change D (a j) (D (X i j) v) - N • D (X i j) v = 0
    rw [← Module.End.mul_apply, ← map_mul, h, map_nsmul, LinearMap.smul_apply, sub_self]
  exact sub_eq_zero.mp (show D (a j) (x j) - N • x j = 0 from he hx)

/-- Projecting the column space to one coordinate gives the image of a single endomorphism. -/
theorem columnSpace_map_proj (D : R →+* Module.End ℂ V) {X : Fin n → Fin s → R}
    {a : Fin s → R} {N : ℕ} {j : Fin s} (hN : 0 < N)
    (ha : ∃ c : Fin n → R, ∀ l, a l = ∑ i, X i l * c i)
    (h : ∀ i, a j * X i j = N • X i j) :
    (columnSpace D X).map (LinearMap.proj j) = LinearMap.range (D (a j)) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨(N : ℂ)⁻¹ • (x j), ?_⟩
    rw [map_smul, column_action D h hx, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀]
    · rfl
    · exact_mod_cast hN.ne'
  · rintro _ ⟨v, rfl⟩
    exact ⟨columnMap D a v, range_columnMap_le D ha ⟨v, rfl⟩, rfl⟩

/-- Eliminate one coordinate without leaving the class of column spaces. Use the same
positive multiple for all the columns, so there is no division in `R`. -/
theorem columnSpace_cut (D : R →+* Module.End ℂ V) {X : Fin n → Fin s → R}
    {a : Fin s → R} {N : ℕ} {j : Fin s} (hN : 0 < N)
    (ha : ∃ c : Fin n → R, ∀ l, a l = ∑ i, X i l * c i)
    (h : ∀ i, a j * X i j = N • X i j) :
    columnSpace D (fun i l ↦ N • X i l - a l * X i j) =
      columnSpace D X ⊓ LinearMap.ker (LinearMap.proj j) := by
  let L : (Fin s → V) →ₗ[ℂ] (Fin s → V) :=
    N • LinearMap.id - (columnMap D a).comp (LinearMap.proj j)
  have he (i : Fin n) : columnMap D (fun l ↦ N • X i l - a l * X i j) =
      L.comp (columnMap D (X i)) := by
    ext x l
    simp [L, columnMap]
  have hmap : columnSpace D (fun i l ↦ N • X i l - a l * X i j) = (columnSpace D X).map L := by
    unfold columnSpace
    rw [Submodule.map_iSup]
    exact iSup_congr fun i ↦ by rw [he, LinearMap.range_comp]
  rw [hmap]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨(columnSpace D X).sub_mem ((columnSpace D X).nsmul_mem hx N)
      (range_columnMap_le D ha ⟨x j, rfl⟩), ?_⟩
    exact sub_eq_zero.mpr (column_action D h hx).symm
  · rintro x ⟨hx, hxj⟩
    have hz : x j = 0 := hxj
    have hL : L x = N • x := by simp [L, hz]
    refine ⟨(N : ℂ)⁻¹ • x, (columnSpace D X).smul_mem _ hx, ?_⟩
    rw [map_smul, hL, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀]
    exact_mod_cast hN.ne'

/-- The coordinate flag of the image of a matrix of endomorphisms consists of spaces
of the same kind. At each step eliminate a single row. -/
theorem exists_columnSpace_flagTail (D : R →+* Module.End ℂ V)
    (hR : ∀ x : R, ∃ y : R, ∃ N : ℕ, 0 < N ∧ x * y * x = N • x)
    (X : Fin n → Fin s → R) {k : ℕ} (hk : k ≤ s) :
    ∃ Y : Fin n → Fin s → R, flagTail (columnSpace D X) k = columnSpace D Y := by
  induction k with
  | zero =>
    refine ⟨X, ?_⟩
    ext x
    change (x ∈ columnSpace D X ∧ ∀ i : Fin s, i.val < 0 → x i = 0) ↔ _
    simp
  | succ k ih =>
    let j : Fin s := ⟨k, hk⟩
    obtain ⟨Y, he⟩ := ih (by omega)
    obtain ⟨a, N, hN, ha, h⟩ := exists_column_retraction hR Y j
    refine ⟨fun i l ↦ N • Y i l - a l * Y i j, ?_⟩
    rw [columnSpace_cut D hN ha h, ← he]
    exact flagTail_succ _ j

/-- Each factor of the limit comes from one endomorphism. This gives the algebraicity
of the limiting summands in §3, `lem:ax-product`, without taking identity components. -/
theorem exists_range_flagFactor (D : R →+* Module.End ℂ V)
    (hR : ∀ x : R, ∃ y : R, ∃ N : ℕ, 0 < N ∧ x * y * x = N • x)
    (X : Fin n → Fin s → R) (j : Fin s) :
    ∃ b : R, flagFactor (columnSpace D X) j = LinearMap.range (D b) := by
  obtain ⟨Y, he⟩ := exists_columnSpace_flagTail D hR X j.isLt.le
  obtain ⟨a, N, hN, ha, h⟩ := exists_column_retraction hR Y j
  refine ⟨a j, ?_⟩
  rw [flagFactor, he, columnSpace_map_proj D hN ha h]

end

end SectionConjecture.Phase2.AllHigh
