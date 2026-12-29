import SectionConjecture.LogBound.Coding.BitPrice

/-!
# The switch at a moving endpoint

Pocode 85–136, equation (swB). A polynomial U in the payload variables
carries the difference of the two endpoint values. For the second change
take t minus the constant jet for θ. Keep w independent until after
evaluating the jets, even when the two endpoints coalesce.
-/

namespace SectionConjecture.LogBound.Coding

noncomputable section

open MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters

variable {n : ℕ} {R : ℕ}

/-- The X-variable in the first slot is w. All other slots are payload
coordinates and may include a polynomial for a fixed algebraic constant. -/
abbrev Motion (n : ℕ) := Option (Key n)

/-- Put the additional variable at the shutter coordinate. -/
def motionPort : Motion n → ThetaLimit n := fun x => x.elim .w port

/-- Substitute w and the endpoint difference in the two-variable switch. -/
def switchAt (U : MvPolynomial (Key n) ℚ) :
    MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Motion n) ℚ :=
  aeval fun i => if i = 0 then X none else rename some U

/-- The signed switched payload in equations (swA) and (swB). -/
def change (R : ℕ) (U f : MvPolynomial (Key n) ℚ) : MvPolynomial (Motion n) ℚ :=
  -switchAt U (switchPoly R) * rename some f

variable (U f : MvPolynomial (Key n) ℚ)

/-- The switch vanishes on the moving graph through order R-1. -/
theorem change_middle (hR : 1 ≤ R) :
    X none * (X none - 1 + rename some U) ^ R ∣ change R U f := by
  apply dvd_mul_of_dvd_left
  rw [dvd_neg]
  have h := map_dvd (switchAt U) (switch_degree_and_dvd hR).2
  simpa [switchAt] using h

/-- The complete jet over w=1 contains the required odd power. -/
theorem change_end (hR : 1 ≤ R) :
    (X none - 1) ^ R ∣ change R U f + rename some U ^ (2 * R - 1) * rename some f := by
  have h : (X none - 1) ^ R ∣ switchAt U (switchPoly R) - rename some U ^ (2 * R - 1) := by
    simpa [switchAt] using map_dvd (switchAt U) (switch_congr hR)
  rw [change, ← add_mul]
  apply dvd_mul_of_dvd_left
  convert dvd_neg.mpr h using 1
  ring

/-- The endpoint identities hold in every nilpotent thickening. -/
theorem change_eval {A : Type} [CommRing A] [Algebra ℚ A] (hR : 1 ≤ R)
    (x : Motion n → A) :
    ((x none - 1 + aeval (x ∘ some) U) ^ R = 0 → aeval x (change R U f) = 0) ∧
    ((x none - 1) ^ R = 0 → aeval x (change R U f) =
      -(aeval (x ∘ some) U ^ (2 * R - 1)) * aeval (x ∘ some) f) := by
  constructor
  · intro hx
    have h := map_dvd (aeval x) (change_middle U f hR)
    simpa [aeval_rename, hx] using h
  · intro hx
    have h := map_dvd (aeval x) (change_end U f hR)
    rw [map_pow, map_sub, aeval_X, map_one, hx, zero_dvd_iff, map_add,
      map_mul, map_pow, aeval_rename, aeval_rename] at h
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left h

/-- No collision between the shutter, time and the original coordinates. -/
theorem motionPort_injective : Function.Injective (motionPort (n := n)) := by
  rintro (_|_|_) (_|_|_) <;> simp [motionPort, port]

variable {U f} {D : ℕ} {p : MvPolynomial (Motion n) ℤ}

/-- Clearing the coefficients cannot add a constant power of w or
increase its degree. In particular the time degree of f is never charged
to the moving coordinate. -/
theorem motion_support (hR : 1 ≤ R)
    (hp : map (algebraMap ℤ ℚ) p = C (D : ℚ) * change R U f)
    {m : Exponent n} (hm : m ∈ (rename motionPort p).support) :
    0 < m .w ∧ m .w ≤ (switchAt U (switchPoly R)).totalDegree ∧
      (∀ q, m q ≤ (change R U f).totalDegree) ∧
      ∀ q ∉ Set.range motionPort, m q = 0 := by
  have hdeg (q) : m q ≤ (change R U f).totalDegree := by
    refine ((Finsupp.le_degree q m).trans (degree_le_totalDegree hm)).trans
      ((totalDegree_rename_le _ _).trans ?_)
    have he : p.totalDegree = (map (algebraMap ℤ ℚ) p).totalDegree := by
      unfold totalDegree
      rw [support_map_of_injective p (FaithfulSMul.algebraMap_injective ℤ ℚ)]
    rw [he, hp]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])
  rw [support_rename_of_injective motionPort_injective] at hm
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
  have he : (Finsupp.mapDomain motionPort d) .w = d none :=
    Finsupp.mapDomain_apply_of_injective motionPort_injective d none
  rw [← support_map_of_injective p (FaithfulSMul.algebraMap_injective ℤ ℚ), hp] at hd
  have hx : d ∈ (change R U f).support := by
    rw [mem_support_iff, coeff_C_mul] at hd
    exact mem_support_iff.mpr (right_ne_zero_of_mul hd)
  rw [he]
  refine ⟨?_, ?_, hdeg, fun q hq => Finsupp.mapDomain_of_notMem_range _ _ hq⟩
  · obtain ⟨z, hz⟩ := (dvd_mul_right (X none) _).trans (change_middle U f hR)
    rw [hz, mem_support_iff, coeff_X_mul'] at hx
    by_contra! h
    simp [Finsupp.mem_support_iff, Nat.eq_zero_of_le_zero h] at hx
  · rw [change] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_support_mul hx
    rw [support_rename_of_injective (Option.some_injective _)] at hb
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hb
    rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _
      (by simp : (none : Motion n) ∉ Set.range some), Nat.add_zero]
    rw [support_neg] at ha
    exact (Finsupp.le_degree _ _).trans (degree_le_totalDegree ha)

end
end SectionConjecture.LogBound.Coding
