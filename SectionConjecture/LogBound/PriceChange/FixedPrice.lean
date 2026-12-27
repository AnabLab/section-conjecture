import SectionConjecture.LogBound.PriceChange.FixedTerminal
import SectionConjecture.LogBound.PriceChange.FinitePairs
import SectionConjecture.LogBound.PriceChange.TransportModes
import SectionConjecture.LogBound.TorusLevels.LabelPrices

/-!
# Paying the prescribed H panel before choosing a day

Trmean 37–88, Proof-TemplateProducts §§4–6 and Proof-PrescribedRows §5.
The two arithmetic page jobs give bounds on a tail of the raw clock.
Count the amplified pages at their combined rate and pay for all copies
of the Taylor modes and for the belt as a single auxiliary factor.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.FixedPorts

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison
open Tensor Schanuel Presentation Circuit Window HodgeBounds HodgeBounds.FourierGates
open OperandLetters OperandSheets PriceRows CostedLists PriceBounds MarkedCatalogue
open LeafPlacement LeafTemplates
open scoped Classical

variable {k S H θ : ℝ} {j b L D : ℕ} {X Z Y : Reg ℕ}

/- These two elementary support lemmas can instead be made public in
   PriceChange/BankHeat and applied under ArchProducts. -/
private theorem atom_support {A : Type} [Fintype A] [Nonempty A] {z t : ℝ}
    (h : z = 0 ∨ z = t) : (Scored.Wire.atom z A).gen.portLayout.sites ⊆ {0, t} := by
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases (PortLayout.mem_sites ..).mp hy with hy | hy
  · exact Or.inl hy
  · have he : y = z := Layout.supp_atom z A hy
    exact he.symm ▸ h

private theorem prod_support {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {g : Scored.Wire A} {f : Scored.Wire B} {t : ℝ}
    (hg : g.gen.portLayout.sites ⊆ {0, t}) (hf : f.gen.portLayout.sites ⊆ {0, t}) :
    (g.prod f).gen.portLayout.sites ⊆ {0, t} := by
  intro y hy
  rcases (PortLayout.mem_sites ..).mp hy with rfl | hy
  · exact Finset.mem_insert_self ..
  rcases Layout.supp_prod g.gen.portLayout.net f.gen.portLayout.net hy with ha | hb
  · exact hg ((PortLayout.mem_sites ..).mpr (.inr ha))
  · exact hf ((PortLayout.mem_sites ..).mpr (.inr hb))

private theorem pad_support (V : Reg ℕ) (z : ℝ) (i q : ℕ) :
    (padWire V z i q).gen.portLayout.sites ⊆ {0,z} := by
  induction q with
  | zero => exact atom_support (.inr rfl)
  | succ n ih => exact prod_support ih (atom_support (.inl rfl))

/-- Only the first heated slot contributes a nonzero site. -/
theorem bank_heated (V : Reg ℕ) (P : ℕ) [NeZero P] (m : ℕ → ℕ) [∀ i, NeZero (m i)]
    (q : ℕ) (hk : 2 ≤ k) (b j : ℕ) {t F : ℝ} (hF : 2 ≤ F) (ht : |t| ≤ k * F) :
    (bank V P m t (tick b) q b).Heated (units hk b j) F := by
  have hs : (bank V P m t (tick b) q b).sites ⊆ {0,t * tick b} :=
    prod_support (atom_support (.inl rfl))
      (prod_support (atom_support (.inl (zero_mul _))) (pad_support V (t * tick b) b q))
  refine ⟨tick b, {0,t}, (abs_of_pos (tick_pos b)).le, ?_, ?_, ?_⟩
  · have hc : ({0,t} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    exact (Nat.cast_le.mpr hc).trans (by norm_num; exact hF)
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (abs_zero.le.trans (abs_nonneg _)).trans ht
    · rw [Finset.mem_singleton.mp hy]
      exact ht
  · simpa only [Finset.image_insert, Finset.image_singleton, zero_mul] using hs

private theorem card_pad (V : Reg ℕ) (b q : ℕ) :
    Fintype.card (pad V q b) = Fintype.card (V b) ^ (2 ^ q : ℕ) := by
  induction q with
  | zero =>
    change Fintype.card (V b) = _
    rw [pow_zero, pow_one]
  | succ n ih =>
    change Fintype.card (pad V n b × pad V n b) = _
    rw [Fintype.card_prod, ih, pow_succ (2 : ℕ) n, Nat.mul_two, pow_add]

/-- Count every amplifier copy of the two pages and of the mode register.
Only the belt is unamplified. -/
theorem card_row (X Z Y : Reg ℕ) (P : ℕ) [NeZero P] (m : ℕ → ℕ) [∀ i, NeZero (m i)]
    (b q : ℕ) :
    Fintype.card (row (X.prod (Z.prod Y)) P m q b) =
      Fintype.card ((X.prod Y) b) ^ (1 + 2 ^ q : ℕ) *
        (Fintype.card (Z b) ^ (1 + 2 ^ q : ℕ) * (P * m b)) := by
  let V := X.prod (Z.prod Y)
  have h : Fintype.card (V b) = Fintype.card ((X.prod Y) b) * Fintype.card (Z b) := by
    change Fintype.card (X b × Z b × Y b) = Fintype.card (X b × Y b) * _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    ring
  change Fintype.card (Fin (P * m b) × (V b × pad V q b)) = _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod, card_pad, h, mul_pow,
    pow_add _ 1, pow_one, pow_add _ 1, pow_one]
  ring

/- Can likewise reuse PriceChange.alphabet_bound if made public. -/
private theorem alphabet (hk : 2 ≤ k) (d : ℕ) :
    ∃ A : ℕ, 0 < A ∧ d * Real.log k < Real.log A ∧
      Real.log A ≤ ((d : ℝ) + 1) * Real.log k := by
  have hk₁ : 1 ≤ k := one_le_two.trans hk
  have h : 1 ≤ k ^ d := one_le_pow₀ hk₁
  refine ⟨⌊k ^ d⌋₊ + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [← Real.log_pow]
    apply Real.log_lt_log (zero_lt_one.trans_le h)
    push_cast
    exact Nat.lt_floor_add_one _
  · rw [← Nat.cast_succ, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    exact (add_le_add (Nat.floor_le (zero_le_one.trans h)) h).trans
      (by rw [← mul_two]; exact mul_le_mul_of_nonneg_left hk (zero_le_one.trans h))

private theorem page_alphabet (hk : 2 ≤ k) {V : Reg ℕ}
    (h : tick b ^ 2 * Real.log (Fintype.card (V b)) ≤ D * (signal k (j + 3) / k) ^ 2)
    (a : ℕ) :
    ∃ A : ℕ, Fintype.card (V b) ^ a ≤ A ^ (2 ^ (j + 3) * b.succ) ∧
      Real.log A ≤ ((↑(a * D : ℕ) : ℝ) + 1) * Real.log k := by
  obtain ⟨A, hpos, hlow, hhigh⟩ := alphabet hk (a * D)
  refine ⟨A, ?_, hhigh⟩
  have hs : (signal k (j + 3) / k) ^ 2 = 2 ^ (j + 3) * Real.log k := by
    have hp : 0 < k := by linarith
    rw [div_pow, signal_sq (one_le_two.trans hk)]
    field_simp
  rw [tick_sq, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < b.succ), hs] at h
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg a)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow.le (Nat.cast_nonneg _))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]
  exact le_of_eq (by ring)

/-- This tail precedes even the daily choice of a valid belt. The two
rates are those of the page jobs at replica j + 3. -/
theorem row_size (hk : 2 ≤ k) (o : SharedOrders k L) (extra q : ℕ)
    (hx : Crew tick atTop k (signal k (j + 3)) D X)
    (hy : Crew tick atTop k (signal k (j + 3)) D Y)
    (hz : ∀ i, Fintype.card (Z i) = ScalarSteps.Calendar.width o j i ^ (extra + 1))
    (S H θ : ℝ) :
    ∀ᶠ i in atTop, ∀ (P : ℕ) [NeZero P] (m : ℕ → ℕ) [∀ b, NeZero (m b)],
      Pick k S (signal k (j + 3)) H θ (tick i) P (m i) →
      BankSize k i j ((↑((1 + 2 ^ q) * (D + D) : ℕ) : ℝ) + 1)
        (row (X.prod (Z.prod Y)) P m q i) := by
  let a := 1 + (2 : ℕ) ^ q
  have hh : Crew tick atTop k (signal k (j + 3)) (↑(D + D : ℕ)) (X.prod Y) := by
    rw [Nat.cast_add]
    exact hx.prod hy
  filter_upwards [hh, eventually_ge_atTop o.start,
    BankSize.modes_belt k (Flags.Amplitude.dyadic L) S H θ j 1 ((extra + 1) * a)]
    with i hxy hi haux P instP m instm hp
  obtain ⟨A, hA, hlog⟩ := page_alphabet (V := X.prod Y) (D := D + D) hk hxy a
  let U := Fintype.card (Z i) ^ a
  refine ⟨A, U * (P * m i), ?_, hlog, haux (o.base i hi j) P (m i) U hp ?_⟩
  · rw [card_row]
    exact Nat.mul_le_mul_right _ hA
  · unfold U
    rw [hz, ScalarSteps.Calendar.width, dite_eq_left hi, ← pow_mul]
    exact le_mul_of_one_le_left (Nat.zero_le _) (Nat.succ_le_of_lt (by positivity))

variable {R : Type} {u v : Menu} {r : R → List ℝ} {β T₀ M : ℝ} {N m₀ : ℕ}
  {E : Envelope}

/-- At a single key the ample envelope and page jobs pay the panel before
the labels, centre choices, digit layouts or positions are specified. The
final design can be the scaled pair or the registered design. -/
theorem eventually_env (hk : 2 ≤ k) (o : SharedOrders k L) (extra : ℕ)
    (hx : Crew tick atTop k (signal k (j + 3)) D X)
    (hy : Crew tick atTop k (signal k (j + 3)) D Y)
    (hz : ∀ i, Fintype.card (Z i) = ScalarSteps.Calendar.width o j i ^ (extra + 1))
    (S H θ : ℝ) (p : PairPlan u v r D D β) (hp : p.Bounds T₀ N)
    (hN : (N : ℝ) ≤ E.F) (hroom : (m₀ : ℝ) + 2 ≤ E.F) (M : ℝ) :
    ∀ᶠ b in atTop, ∀ (P : ℕ) [NeZero P] (m : ℕ → ℕ) [∀ i, NeZero (m i)],
      Pick k S (signal k (j + 3)) H θ (tick b) P (m b) →
      ∀ (d : Design), d.q = p.q → d.pair.letters ≤ m₀ → d.pair.scoreBound + M ≤ E.F →
      ∀ (A : ∀ l, Fin (d.g l) → Reg ℕ) (cf : ∀ l i n, GHZ.Config (A l i n))
        (π : ∀ l i, (X.prod (Z.prod Y)) i ≃ ∀ z, A l z i),
        HSlots.EnvFits (issuedBank X Z Y P m d A cf π b (k * p.T) (tick b))
          hk b j M m₀ E := by
  have hk₀ : 0 < k := by linarith
  have ht : |k * p.T| ≤ k * E.F := by
    rw [abs_of_pos (mul_pos hk₀ p.fit.1)]
    exact mul_le_mul_of_nonneg_left (hp.temperature.trans hN) hk₀.le
  have hF : 2 ≤ E.F := (le_add_of_nonneg_left (Nat.cast_nonneg m₀)).trans hroom
  filter_upwards [row_size hk o extra p.q hx hy hz S H θ]
    with b hs P instP m instm h d hq hl hm A cf π
  refine ⟨hl, hroom, hm, bank_heated (X.prod (Z.prod Y)) P m d.q hk b j hF ht,
    _, hp.size.trans hN, ?_⟩
  change BankSize k b j _ (row (X.prod (Z.prod Y)) P m d.q b)
  rw [hq]
  exact hs P m h

end
end SectionConjecture.LogBound.PriceChange.FixedPorts
