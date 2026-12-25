import SectionConjecture.LogBound.ScanReading.Gates
import SectionConjecture.LogBound.FullRows.Constant
import SectionConjecture.LogBound.FullRows.Evaluate

/-!
# The fills of a window are coordinate projections

`trmean.tex` lines 136–150 and the Addendum (l.1241, l.1263): the two fills of a window are the
projection `Π_{1,>}` onto the future and the projection `Π₂ + Π_{2,>}` onto the present and the
future. In `Frequency.split` the second fill is `nonpast = (cut cutᴴ) ⊗ 1` and the first is
`future = nonpast − embed read`. Both `cut` and `read` select coordinates (`Window.rd`), so the two
fills are the diagonal `0/1` projections `FullRows.proj` onto sets of coordinates of the belt:

* `nonpast_eq_proj`: the second fill projects onto the coordinates whose belt index lies in the
  nonpast suffix (`Window.seat`);
* `future_eq_proj`: the first fill projects onto those of them that are not present
  (`Window.port`).

These are the projections of a full row (`FullRows.Mark.fill₁`, `FullRows.Mark.fill₂`) for the
sets of future ports and of present and future ports, relabelled along the coordinates:

* `FullRows.frozen_proj`: at the frozen port, a projection of a full row evaluates to itself, and
  relabelling along `r` pulls its set back along `r`;
* `FullRows.fills_false_eq`, `FullRows.fills_true_eq`: the fills of the window
  (`ScanReading.fills`) are the relabelled frozen evaluations of the projections onto the future
  ports and onto the present and future ports, for the sets of ports pushed forward along `r`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Frequency

noncomputable section

open Matrix OAI.NumberTheory.Transcendence Schanuel Schanuel.Window
open scoped Kronecker Classical

/-- A coordinate selection along an injective map, followed by its adjoint, is the projection
onto the selected coordinates. -/
theorem rd_adj_mul_rd {I J : Type} [DecidableEq I] [Fintype J] {f : J → I}
    (hf : Function.Injective f) : (rd f)ᴴ * rd f = FullRows.proj ℂ (Set.range f) := by
  ext i i'
  simp only [mul_apply, rd_adjoint_apply, rd_apply, FullRows.proj, diagonal_apply]
  by_cases h : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := h
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hf.ne hk]) (by simp)]
    by_cases hj : f j = i'
    · subst hj
      simp
    · simp [hj]
  · have hk : ∀ k, f k ≠ i := fun k hk => h ⟨k, hk⟩
    simp [hk, h]

/-- A coordinate projection tensored with the identity projects onto the product set. -/
theorem proj_kronecker_one {I K : Type} [DecidableEq K] (S : Set I) [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ {x : I × K | x.1 ∈ S})] :
    FullRows.proj ℂ S ⊗ₖ (1 : Matrix K K ℂ) = FullRows.proj ℂ {x : I × K | x.1 ∈ S} := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  simp only [FullRows.proj, kroneckerMap_apply, diagonal_apply, one_apply, Prod.mk.injEq,
    Set.mem_ofPred_eq]
  by_cases hi : i = i' <;> by_cases hk : k = k' <;> simp [hi, hk]

variable {ι : Type} {P : ℕ} [NeZero P] (p : Fin P) (m : ι → ℕ) [∀ i, NeZero (m i)]
  (X : Presentation.Frame ι)

/-- **The second fill is a coordinate projection**: onto the coordinates whose belt index lies in
the nonpast suffix. -/
theorem nonpast_eq_proj (i : ι) :
    (split p m X).nonpast i =
      FullRows.proj ℂ {x : Fin (P * m i) × X i | x.1 ∈ Set.range (seat p (m i))} := by
  rw [nonpast, cut, conjTranspose_conjTranspose, rd_adj_mul_rd (seat_inj p (m i))]
  convert proj_kronecker_one (K := X i) (Set.range (seat p (m i)))

omit [NeZero P] [∀ i, NeZero (m i)] in
/-- Present belt indices lie in the nonpast suffix. -/
theorem range_port_subset (i : ι) : Set.range (port p (m i)) ⊆ Set.range (seat p (m i)) := by
  rintro _ ⟨j, rfl⟩
  exact ⟨slot p (m i) j, rfl⟩

/-- **The first fill is a coordinate projection**: onto the coordinates whose belt index lies in
the nonpast suffix and is not present. -/
theorem future_eq_proj (i : ι) :
    (split p m X).future i =
      FullRows.proj ℂ {x : Fin (P * m i) × X i |
        x.1 ∈ Set.range (seat p (m i)) ∧ x.1 ∉ Set.range (port p (m i))} := by
  rw [future, include_eq, project, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul, rd_adj_mul_rd (port_inj p (m i)), nonpast_eq_proj]
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.sub_apply, kroneckerMap_apply, FullRows.proj, diagonal_apply, one_apply,
    Prod.mk.injEq, Set.mem_ofPred_eq]
  by_cases hab : a = b
  · subst hab
    by_cases hxy : x = y
    · subst hxy
      by_cases hp : a ∈ Set.range (port p (m i))
      · simp [hp, range_port_subset p m i hp]
      · simp [hp]
    · simp [hxy]
  · simp [hab]

end

end SectionConjecture.LogBound.Frequency

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open Matrix OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Window
open scoped Classical

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {J K : Type} [Field K] [Fintype J]
  {X' P' : Type} [Fintype X'] [DecidableEq X'] [Fintype P'] [DecidableEq P']

omit [Fintype X'] [Fintype P'] in
/-- **The frozen evaluation of a projection.** A `0/1` projection of series evaluates to the same
projection at the frozen port, and relabelling along `r` pulls its set back along `r`. -/
theorem frozen_proj (box : DenseValueField) (E : LocalPriceExtension p) (σ : K →+* ℂ_[p])
    (y : J → ℂ_[p]) (r : X' ≃ P') (S : Set P') [DecidablePred (· ∈ S)] :
    ((Port.frozen box E σ fun j => glaze E (y j)).evalM (proj (Puiseux J K) S)).submatrix r r =
      proj ℂ (r ⁻¹' S) := by
  rw [← proj_map (absoluteRing σ y).subtype S, frozen_evalM, proj_map]
  ext x x'
  simp only [submatrix_apply, proj, diagonal_apply, r.apply_eq_iff_eq, Set.mem_preimage]

variable {ι : Type} {P : ℕ} [NeZero P] (q : Fin P) (m : ι → ℕ) [∀ i, NeZero (m i)]
  (X : Reg ι)

/-- The future coordinates of the window `i`: their belt index lies in the nonpast suffix and is
not present. -/
def futureSet (i : ι) : Set ((belt P m) i × X i) :=
  {x | x.1 ∈ Set.range (seat q (m i)) ∧ x.1 ∉ Set.range (port q (m i))}

/-- The present coordinates of the window `i`. -/
def presentSet (i : ι) : Set ((belt P m) i × X i) :=
  {x | x.1 ∈ Set.range (port q (m i))}

omit [Fintype P'] in
/-- **The first fill of a window is the first fill of the full row**: the relabelled frozen
evaluation of the projection onto the future ports, pushed forward along `r`. -/
theorem fills_false_eq (box : DenseValueField) (E : LocalPriceExtension p) (σ : K →+* ℂ_[p])
    (y : J → ℂ_[p]) (i : ι) (r : (belt P m) i × X i ≃ P') :
    ScanReading.fills q m X i false =
      ((Port.frozen box E σ fun j => glaze E (y j)).evalM
        (proj (Puiseux J K) (r.symm ⁻¹' futureSet q m X i))).submatrix r r := by
  rw [frozen_proj, ← Set.preimage_comp, r.symm_comp_self, Set.preimage_id]
  convert Frequency.future_eq_proj q m X.toFrame i using 1
  · rfl
  · unfold futureSet
    congr

omit [Fintype P'] in
/-- **The second fill of a window is the second fill of the full row**: the relabelled frozen
evaluation of the projection onto the present and future ports, pushed forward along `r`. -/
theorem fills_true_eq (box : DenseValueField) (E : LocalPriceExtension p) (σ : K →+* ℂ_[p])
    (y : J → ℂ_[p]) (i : ι) (r : (belt P m) i × X i ≃ P') :
    ScanReading.fills q m X i true =
      ((Port.frozen box E σ fun j => glaze E (y j)).evalM
        (proj (Puiseux J K) (r.symm ⁻¹' presentSet q m X i ∪
          r.symm ⁻¹' futureSet q m X i))).submatrix r r := by
  rw [frozen_proj, ← Set.preimage_union, ← Set.preimage_comp, r.symm_comp_self, Set.preimage_id]
  convert Frequency.nonpast_eq_proj q m X.toFrame i using 2
  · rfl
  ext x
  simp only [presentSet, futureSet, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · exact Frequency.range_port_subset q m i h
    · exact h.1
  · intro h
    by_cases hp : x.1 ∈ Set.range (port q (m i))
    · exact Or.inl hp
    · exact Or.inr ⟨h, hp⟩

end

end SectionConjecture.LogBound.FullRows
