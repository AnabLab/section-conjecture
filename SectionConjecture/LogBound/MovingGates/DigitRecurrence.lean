import SectionConjecture.LogBound.MovingGates.BoundaryJet

/-!
# Division by θ + ε in the truncated jet algebra

Trperiod 824–840. Write a jet by its coefficients below the
cutoff. Its residue modulo θ + ε is its value at −θ, taken
modulo θ to the cutoff. Back substitution gives the quotient
without division in the ring. The time series starts in degree one.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Digit

noncomputable section

variable {A I : Type} [CommRing A] (t : A) (u : ℕ → A)

/-- Coefficients of multiplication by t + ε. -/
def shift : ℕ → A
  | 0 => t * u 0
  | i + 1 => t * u (i + 1) + u i

/-- Back substitution, starting with a specified top coefficient. -/
def tail (a : A) (i : ℕ) : ℕ → A
  | 0 => a
  | n + 1 => u i - t * tail a (i + 1) n

theorem tail_add (a : A) (i n : ℕ) :
    tail t u a i n = tail t u 0 i n + (-t) ^ n * a := by
  induction n generalizing i with
  | zero => simp [tail]
  | succ n ih =>
    rw [tail, tail, ih, pow_succ]
    ring

/-- A prescribed top coefficient yields the entire quotient. -/
theorem divide {b : ℕ} (hb : 0 < b) (a : A) :
    ∃ w : ℕ → A, ∀ j < b, u j =
      (if j = 0 then tail t u a 0 b else 0) + shift t w j := by
  refine ⟨fun i => tail t u a (i + 1) (b - (i + 1)), ?_⟩
  intro j hj
  cases j with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    simp [shift, tail]
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero _), zero_add, shift]
    have h : b - (j + 1) = b - (j + 2) + 1 := by omega
    simp only [h, tail, add_sub_cancel]

variable {t : A} {b : ℕ} {d : I → A}

/-- A finite alphabet of representatives can be used for every
successive quotient. No choice depends on the eventual truncation. -/
def Represents (d : I → A) (t : A) (b : ℕ) : Prop :=
  ∀ x : A, ∃ i : I, (-t) ^ b ∣ d i - x

theorem step_exists (hb : 0 < b) (hd : Represents d t b) :
    ∃ (i : I) (w : ℕ → A), ∀ j < b, u j = (if j = 0 then d i else 0) + shift t w j := by
  obtain ⟨i, a, ha⟩ := hd (tail t u 0 0 b)
  obtain ⟨w, hw⟩ := divide t u hb a
  rw [tail_add, ← ha, add_sub_cancel] at hw
  exact ⟨i, w, hw⟩

/-- The first digit is forced to zero when the target is small enough. -/
theorem start (hb : 0 < b) {x : A} (hx : (-t) ^ b ∣ x) :
    ∃ w : ℕ → A, ∀ j < b, (if j = 0 then x else 0) = shift t w j := by
  let u := fun j : ℕ => if j = 0 then x else 0
  have h (i n : ℕ) : tail t u 0 (i + 1) n = 0 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp [tail, ih, u]
  have h0 : tail t u 0 0 b = x := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    rw [tail, h 0, mul_zero, sub_zero]
    rfl
  obtain ⟨a, ha⟩ := hx
  obtain ⟨w, hw⟩ := divide t u hb (-a)
  rw [tail_add, h0, mul_neg, ← ha, add_neg_cancel] at hw
  refine ⟨w, fun j hj => ?_⟩
  simpa only [ite_self, zero_add] using hw j hj

/-- Compatible remainders for the successive digits of the series. -/
theorem expansion (hb : 0 < b) (hd : Represents d t b) {x : A} (hx : (-t) ^ b ∣ x) :
    ∃ (r : ℕ → I) (w : ℕ → ℕ → A),
      w 0 = (fun j => if j = 0 then x else 0) ∧
      ∀ n, ∀ j < b, w n j = (if j = 0 then (if n = 0 then 0 else d (r (n - 1))) else 0) +
        shift t (w (n + 1)) j := by
  choose digit step hs using fun u : ℕ → A => step_exists u hb hd
  obtain ⟨u, hu⟩ := start hb hx
  let v : ℕ → ℕ → A := fun n => Nat.rec u (fun _ y => step y) n
  refine ⟨fun n => digit (v n), fun n => Nat.casesOn n (fun j => if j = 0 then x else 0) v,
    rfl, ?_⟩
  rintro (_ | n) j hj
  · simpa [v] using hu j hj
  · simpa [v] using hs (v n) j hj

end
end SectionConjecture.LogBound.MovingGates.Radial.Digit
