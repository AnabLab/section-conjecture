import Mathlib
import SectionConjecture.PartI.AffineBlocks

/-!
# Coordinates on the affine subgroup

In draft §5 (`sec:metrotower`, splitglobal.tex lines 297–308), the two factors of
`P = p^u T ⋊ H` give a continuous surjection from `T × H` onto `P`. We use these
coordinates to prove compactness and the ambient matrix entries to prove total
disconnectedness.
-/

set_option autoImplicit false

namespace SectionConjecture.PartI.Affine

open Matrix

variable {p d : ℕ} [Fact p.Prime]

/-- A column lies in the lattice of §5, line 297 exactly when it is a multiple of `p^u`. -/
theorem divCol_iff_exists_smul {u : ℕ} {a : Col p d} :
    DivCol u a ↔ ∃ b : Col p d, a = (p : ℤ_[p]) ^ u • b := by
  constructor
  · intro ha
    choose b hb using ha
    exact ⟨replicateCol Unit b, Matrix.ext fun i _ => hb i⟩
  · rintro ⟨b, rfl⟩ i
    exact ⟨b i (), rfl⟩

variable (H : Subgroup (Lin p d)) (u : ℕ)

/-- The linear factor of `p^u T ⋊ H` in §5. -/
noncomputable def linear : H →* group H u where
  toFun h := ⟨block h.val 0, block_mem_group_iff.mpr ⟨h.property, DivCol.zero u⟩⟩
  map_one' := Subtype.ext block_one
  map_mul' h k := by
    apply Subtype.ext
    change block (h.val * k.val) 0 = block h.val 0 * block k.val 0
    simp [block_mul]

/-- The ambient block of a linear element. -/
@[simp] theorem coe_linear (h : H) :
    (linear H u h : Big p d) = block h.val 0 := rfl

/-- Translation by the column `p^u a` in §5. -/
noncomputable def translation (a : Col p d) : group H u :=
  ⟨block 1 ((p : ℤ_[p]) ^ u • a),
    block_mem_group_iff.mpr ⟨H.one_mem, divCol_iff_exists_smul.mpr ⟨a, rfl⟩⟩⟩

/-- The ambient block of a translation. -/
@[simp] theorem coe_translation (a : Col p d) :
    (translation H u a : Big p d) = block 1 ((p : ℤ_[p]) ^ u • a) := rfl

/-- Translation by zero is the identity. -/
@[simp] theorem translation_zero : translation H u 0 = 1 := by
  apply Subtype.ext
  simp

/-- Composition of translations adds their coordinates. -/
theorem translation_add (a b : Col p d) :
    translation H u (a + b) = translation H u a * translation H u b := by
  apply Subtype.ext
  simp [block_mul, smul_add, add_comm]

/-- Powers in the translation factor of §5, lines 306–307, multiply the coordinate by `n`. -/
theorem translation_pow (a : Col p d) (n : ℕ) :
    translation H u a ^ n = translation H u (n • a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, succ_nsmul, translation_add]

/-- Every element of `P` is a product of elements of the two factors of §5, lines 306–307. -/
theorem exists_translation_linear {H : Subgroup (Lin p d)} {u : ℕ} (x : group H u) :
    ∃ (a : Col p d) (h : H), x = translation H u a * linear H u h := by
  obtain ⟨h, hh, c, hc, hx⟩ := exists_block x.property
  obtain ⟨a, rfl⟩ := divCol_iff_exists_smul.mp hc
  refine ⟨a, ⟨h, hh⟩, Subtype.ext ?_⟩
  simp [hx, block_mul]

private theorem continuous_block {X : Type*} [TopologicalSpace X]
    {h : X → Lin p d} {a : X → Col p d} (hh : Continuous h) (ha : Continuous a) :
    Continuous fun x => block (h x) (a x) := by
  have hi := Units.continuous_coe_inv.comp hh
  exact Units.continuous_iff.mpr
    ⟨(Units.continuous_val.comp hh).matrix_fromBlocks ha continuous_const continuous_const,
      hi.matrix_fromBlocks (hi.matrix_mul ha).neg continuous_const continuous_const⟩

/-- The inclusion of the linear factor in §5 is continuous. -/
theorem continuous_linear : Continuous (linear H u) :=
  (continuous_block continuous_subtype_val continuous_const).subtype_mk _

/-- Translation in §5 depends continuously on its coordinate in `T`. -/
theorem continuous_translation : Continuous (translation H u) :=
  (continuous_block continuous_const (continuous_id.const_smul ((p : ℤ_[p]) ^ u))).subtype_mk _

/-- The subgroup of §5, line 297 is compact whenever its linear factor is compact. -/
theorem compactSpace_group [CompactSpace H] : CompactSpace (group H u) := by
  have : CompactSpace (Col p d) := inferInstanceAs (CompactSpace (Fin d → Unit → ℤ_[p]))
  have hc : Continuous fun z : Col p d × H => translation H u z.1 * linear H u z.2 :=
    ((continuous_translation H u).comp continuous_fst).mul
      ((continuous_linear H u).comp continuous_snd)
  apply Function.Surjective.compactSpace hc
  intro x
  obtain ⟨a, h, hx⟩ := exists_translation_linear x
  exact ⟨(a, h), hx.symm⟩

/-- The subgroup of §5, line 297 is totally disconnected since its matrix entries
separate points and take values in the totally disconnected ring `ℤ_[p]`. -/
theorem totallyDisconnectedSpace_group : TotallyDisconnectedSpace (group H u) := by
  have : TotallyDisconnectedSpace (Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℤ_[p]) :=
    inferInstanceAs (TotallyDisconnectedSpace ((Fin d ⊕ Unit) → (Fin d ⊕ Unit) → ℤ_[p]))
  have hc : Continuous (fun x : group H u => (x : Big p d).val) :=
    Units.continuous_val.comp continuous_subtype_val
  exact ⟨isTotallyDisconnected_of_image hc.continuousOn
    (Units.val_injective.comp Subtype.val_injective)
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

end SectionConjecture.PartI.Affine
