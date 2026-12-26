import SectionConjecture.LogBound.JointPlan.Centres.GrossRaw
import SectionConjecture.LogBound.JointPlan.Centres.MatrixDisplay

/-!
# Finitely many uncharged readings at fixed format

Trperiod 1183–1190 and 1304–1322, trrank 268–287. The two kernel
degree lists and the degrees of the output monomials suffice to
record the six readings at every endpoint and active length. They
range over finite types even when the Hodge record varies with
the lift. Choose the bound before choosing any sample.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires

variable {S : Shape} {K : Region} {h d R P : ℕ} {L : FI}
  {a : Central S K h d} {H : Ranks.Hodge h d R}

/-- The degrees of a display, sufficient for all its lengths. No
choice of actual adapted basis survives in the formula. -/
abbrev ReadingTable (S : Shape) (L : FI) (R P : ℕ) :=
  (L.α → Set.Icc (-(P : ℤ)) (P : ℤ)) ×
  (L.α → Set.Icc (-(P : ℤ)) (P : ℤ)) × (S.output.α → Fin (2 * R))

namespace ReadingTable

/-- Read all slots from the degree lists and the original kernel
markers. The two kernel bases can be chosen separately. -/
def values (h d : ℕ) (energy : ℝ) (m : L.α → ℝ) (t : ReadingTable S L R P)
    (r η : ℝ) : RankProfiles.Data
  | .eta => η
  | .scalar => HodgeData.scalarLength R r energy
  | .base => 2 * ∑ j, (r - m j) +
      2 * (η * (↑(∑ j, (t.1 j).val) : ℝ) + (1 - η) * (↑(∑ j, (t.2.1 j).val) : ℝ)) +
      HodgeData.coefficientKernel h d R r energy η
  | .eqs => (Fintype.card S.equations.α : ℝ) * HodgeData.scalarLength R r energy
  | .inputs => (Fintype.card S.inputs.α : ℝ) * HodgeData.scalarLength R r energy
  | .output => ∑ j, (2 * (r - 200 * (t.2.2 j).val) + 2 * (t.2.2 j).val)

private theorem degreeList {F : Tape ℂ L.α} (hf : Fits P F) :
    ∃ d : L.α → Set.Icc (-(P : ℤ)) (P : ℤ), ht F = ∑ j, (d j).val := by
  obtain ⟨d, M, hm⟩ := exists_shows hf.finite
  exact ⟨fun j => ⟨d j, hm.fits_iff.mp hf j⟩, hm.ht⟩

/-- Record even a display whose ordinary bases are given only
through the length calculation, before choosing integral shifts. -/
theorem of_lengths (e : Presentation a L R) (A : HodgeData S H)
    (energy : ℝ) (m : L.α → ℝ) (f : Display S)
    (hu : Fits P f.active) (hv : Fits P f.dormant)
    (hl : ∀ r η, (f.lengths r η) .eta = η ∧
      A.Lengths r energy (e.rawLength f m r η) (f.lengths r η)) :
    ∃ t : ReadingTable S L R P, f.lengths = values h d energy m t := by
  obtain ⟨u, hu'⟩ := degreeList (L := L) (e.kernel_fits hu)
  obtain ⟨v, hv'⟩ := degreeList (L := L) (e.kernel_fits hv)
  let w (j : S.output.α) : Fin (2 * R) :=
    ⟨(A.outputColumns j).val.degree, (A.outputColumns j).property.trans_le (Nat.sub_le _ _)⟩
  refine ⟨(u, v, w), ?_⟩
  funext r η s
  obtain ⟨hη, hx⟩ := hl r η
  cases s
  · exact hη
  · exact hx.scalar
  · rw [hx.base, hη, Presentation.rawLength, RankTests.gross, hu', hv']
    rfl
  · rw [hx.equations, hx.scalar]
    rfl
  · rw [hx.inputs, hx.scalar]
    rfl
  · exact hx.output

private def LinearReading (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ r η, f r η = a + b * r + c * η

private theorem add {f g : ℝ → ℝ → ℝ} (hf : LinearReading f) (hg : LinearReading g) :
    LinearReading (fun r η => f r η + g r η) := by
  obtain ⟨a, b, c, h⟩ := hf
  obtain ⟨a', b', c', h'⟩ := hg
  refine ⟨a + a', b + b', c + c', fun r η => ?_⟩
  dsimp only
  rw [h, h']
  ring

private theorem sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ → ℝ}
    (hf : ∀ i, LinearReading (f i)) : LinearReading (fun r η => ∑ i, f i r η) := by
  unfold LinearReading at hf
  choose a b c h using hf
  refine ⟨∑ i, a i, ∑ i, b i, ∑ i, c i, fun r η => ?_⟩
  simp only [h, Finset.sum_add_distrib, Finset.sum_mul]

private theorem base (u v : ℝ) (m : L.α → ℝ) :
    LinearReading (fun r η => 2 * ∑ j, (r - m j) + 2 * (η * u + (1 - η) * v)) := by
  refine ⟨2 * v - 2 * ∑ j, m j, 2 * Fintype.card L.α, 2 * (u - v), fun r η => ?_⟩
  dsimp only
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private theorem coefficient (h d R : ℕ) (energy : ℝ) :
    LinearReading (fun r η => HodgeData.coefficientKernel h d R r energy η) := by
  unfold HodgeData.coefficientKernel
  apply sum
  intro j
  apply sum
  intro ν
  refine ⟨2 * ((ν.degree : ℝ) + R) - 2 * (200 * R + energy + 200 * ν.degree),
    2, -2 * R, fun r η => ?_⟩
  ring

private theorem scalar (a energy : ℝ) (R : ℕ) :
    LinearReading (fun r _ => a * HodgeData.scalarLength R r energy) := by
  refine ⟨a * (2 * (R : ℝ) - 2 * (200 * R + energy)), 2 * a, 0, fun r η => ?_⟩
  unfold HodgeData.scalarLength
  ring

/-- The same three coefficients work throughout the grid. -/
theorem affine (h d : ℕ) (energy : ℝ) (m : L.α → ℝ) (t : ReadingTable S L R P)
    (s : RankProfiles.Slot) :
    ∃ a b c : ℝ, ∀ r η, values h d energy m t r η s = a + b * r + c * η := by
  change LinearReading (fun r η => values h d energy m t r η s)
  cases s <;> simp only [values]
  · exact ⟨0, 0, 1, by intros; ring⟩
  · simpa only [one_mul] using scalar 1 energy R
  · exact add (base (L := L) _ _ m) (coefficient h d R energy)
  · exact scalar _ energy R
  · exact scalar _ energy R
  · apply sum
    intro j
    refine ⟨-398 * (t.2.2 j).val, 2, 0, fun r η => ?_⟩
    ring

private theorem affine_bound {a b c C r η : ℝ}
    (hC : |a| + |b| + |c| ≤ C) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    |a + b * r + c * η| ≤ C * (1 + |r|) := by
  have hc : |c * η| ≤ |c| := by
    rw [abs_mul, abs_of_nonneg hη.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hη.2
  calc
    _ ≤ |a| + |b| * |r| + |c| := by
      rw [← abs_mul]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hc)
    _ ≤ C * (1 + |r|) := by
      have hb : |b| ≤ C := by linarith [abs_nonneg a, abs_nonneg c]
      linarith [mul_le_mul_of_nonneg_right hb (abs_nonneg r), abs_nonneg b]

/-- Choose the growth constant from the finite set of tables and
slots. The endpoint can range over all real numbers. -/
theorem bound (S : Shape) (L : FI) (h d R P : ℕ) (energy : ℝ) (m : L.α → ℝ) :
    ∃ C : ℝ, ∀ (t : ReadingTable S L R P) (r η : ℝ), η ∈ Set.Icc (0 : ℝ) 1 →
      ∀ s, |values h d energy m t r η s| ≤ C * (1 + |r|) := by
  let J := ReadingTable S L R P × RankProfiles.Slot
  choose a b c he using fun j : J => affine h d energy m j.1 j.2
  obtain ⟨C, hC⟩ := (Set.finite_range (fun j : J => |a j| + |b j| + |c j|)).bddAbove
  refine ⟨C, fun t r η hη s => ?_⟩
  rw [show values h d energy m t r η s = _ from he (t, s) r η]
  exact affine_bound (hC ⟨(t, s), rfl⟩) hη

/-- Growth at every lift with the same format and kernel markers.
The Hodge data and both bases may change with the lift. -/
theorem uniform (S : Shape) (L : FI) (h d R P : ℕ) (energy : ℝ) (m : L.α → ℝ) :
    ∃ C : ℝ, ∀ {K : Region} {a : Central S K h d} (e : Presentation a L R)
      {H : Ranks.Hodge h d R} (A : HodgeData S H) (f : Display S),
      Fits P f.active → Fits P f.dormant →
      (∀ r η, (f.lengths r η) .eta = η ∧
        A.Lengths r energy (e.rawLength f m r η) (f.lengths r η)) →
      ∀ r η, η ∈ Set.Icc (0 : ℝ) 1 → ∀ s, |f.lengths r η s| ≤ C * (1 + |r|) := by
  obtain ⟨C, hc⟩ := bound S L h d R P energy m
  refine ⟨C, ?_⟩
  intro K a e H A f hu hv hl
  obtain ⟨t, ht⟩ := of_lengths e A energy m f hu hv hl
  rw [ht]
  exact hc t

/-- The two calculations use the same table when their Hodge record
is shared and the forgotten lengths agree. The matrices and even
the two bases of forgotten variables may differ. -/
theorem same {K' : Region} {a' : Central S K' h d} {L' : FI}
    (e : Presentation a L R) (e' : Presentation a' L' R) (A : HodgeData S H)
    (energy : ℝ) (m : L.α → ℝ) (m' : L'.α → ℝ) (f g : Display S)
    (hu : Fits P f.active) (hv : Fits P f.dormant)
    (hf : ∀ r η, (f.lengths r η) .eta = η ∧
      A.Lengths r energy (e.rawLength f m r η) (f.lengths r η))
    (hg : ∀ r η, (g.lengths r η) .eta = η ∧
      A.Lengths r energy (e'.rawLength g m' r η) (g.lengths r η))
    (hk : ∀ r η, e.rawLength f m r η = e'.rawLength g m' r η) :
    ∃ t : ReadingTable S L R P,
      f.lengths = values h d energy m t ∧ g.lengths = values h d energy m t := by
  obtain ⟨t, ht⟩ := of_lengths e A energy m f hu hv hf
  refine ⟨t, ht, Eq.trans ?_ ht⟩
  funext r η s
  obtain ⟨h₁, h₂⟩ := hf r η
  obtain ⟨h₃, h₄⟩ := hg r η
  cases s
  · exact h₃.trans h₁.symm
  · exact h₄.scalar.trans h₂.scalar.symm
  · rw [h₄.base, h₂.base, h₁, h₃, hk]
  · rw [h₄.equations, h₂.equations, h₄.scalar, h₂.scalar]
  · rw [h₄.inputs, h₂.inputs, h₄.scalar, h₂.scalar]
  · exact h₄.output.trans h₂.output.symm

end ReadingTable
end
end SectionConjecture.LogBound.JointPlan.Centres
