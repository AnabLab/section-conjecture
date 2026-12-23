import SectionConjecture.LogBound.Complexity.Degrees
import SectionConjecture.LogBound.Division.Tower

/-!
# A growth exponent fixed by the duplication law

In Lemma 12.2 fix the chart and the homogenized doubling step.
The formula size grows at most by a fixed multiplier per iteration.
The data used in choosing the exponent include no locus equations,
choice of a multiple or jet order.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Complexity

open Division Division.Formula

noncomputable section

variable {k σ : Type} [Field k] {n : ℕ} {T : Formula k σ n}

/-- One size bound for all the entries of the fixed duplication law.
Include the constants needed later in the logarithm coordinates. -/
structure Rate (H : Clearing.Forms T.list) where
  constants : Set k
  finite : constants.Finite
  zero : 0 ∈ constants
  one : 1 ∈ constants
  neg : -1 ∈ constants
  cost : ℕ
  spec : ∀ j, Built constants 0 (H.num j) cost 0

namespace Rate

variable {H : Clearing.Forms T.list}

theorem exists_for [Finite σ] (H : Clearing.Forms T.list) : Nonempty (Rate H) := by
  obtain ⟨S, a, hs, _, ha⟩ := Built.family H.num
  refine ⟨⟨insert 0 (insert 1 (insert (-1) S)), ((hs.insert _).insert _).insert _,
    by simp, by simp, by simp, a, fun j => ?_⟩⟩
  have he := ha 0 0 (fun _ => le_rfl) j
  rw [mul_zero] at he
  exact he.enlarge fun _ hx => .inr (.inr (.inr hx))

variable (b : Rate H)

/-- A common bound for the intermediate expressions. All these
entries involve group variables only. -/
structure Bounds (F : Formula k σ n) (a : ℕ) : Prop where
  den : Built b.constants 0 F.den a 0
  point : ∀ j, Built b.constants 0 (F.point j) a 0
  shift : ∀ i, Built b.constants 0 (F.shift i) a 0

/-- The cost multiplier is independent of the iteration index. -/
def factor := 4 + 2 * b.cost

theorem two_le : 2 ≤ b.factor := by unfold factor; omega

/-- Initial chart coordinates. -/
theorem start : b.Bounds (identity k σ n) 1 where
  den := Built.one b.one
  point j := Built.var j
  shift _ := by simpa only [identity, map_zero] using (Built.const (w := (0 : σ → ℕ)) b.zero)

variable {b} {F : Formula k σ n} {a : ℕ}

/-- Substitute the old denominators and group numerators into
the fixed homogenized polynomials. -/
theorem Bounds.homogeneous (h : b.Bounds F a) (j : Index σ n) :
    Built b.constants 0 (Formula.next H F j) (b.cost * a) 0 := by
  apply (b.spec j).compose (n := 0) (v := 0) h.den.pos
  rintro (_ | i)
  · exact h.den
  · exact h.point i

/-- The extra products in the vertical update are accounted for
at every step. -/
theorem Bounds.step (h : b.Bounds F a) : b.Bounds (double H F) (b.factor * a) := by
  have ha := h.den.pos
  have hl : a + b.cost * a ≤ b.factor * a := by
    rw [factor, add_mul, mul_assoc]
    omega
  refine ⟨(h.den.mul (h.homogeneous none)).increase hl le_rfl,
    fun j => (h.den.mul (h.homogeneous (some (.inl j)))).increase hl le_rfl, ?_⟩
  intro i
  have h₂ : Built b.constants (0 : σ → ℕ) 2 2 0 := by
    simpa using (Built.natural (w := (0 : σ → ℕ)) b.one 2 (by decide))
  have hs := (h.den.mul (h.homogeneous (some (.inr i)))).add
    ((h₂.mul (h.shift i)).mul (h.homogeneous none))
  apply hs.increase _ le_rfl
  rw [factor, add_mul, mul_assoc]
  omega

variable (b)

/-- The exponent ultimately used in D. -/
def exponent := Nat.clog 2 b.factor

theorem factor_bound (r : ℕ) : b.factor ^ r ≤ (2 ^ r) ^ b.exponent := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) b.factor) _

theorem denominator_bound (r : ℕ) : 2 ^ r ≤ (2 ^ r) ^ b.exponent :=
  (Nat.pow_le_pow_left b.two_le r).trans (b.factor_bound r)

/-- Polynomial dependence on D after exactly r doublings, D = 2^r. -/
theorem iterated (r : ℕ) : b.Bounds (iterate H r) ((2 ^ r) ^ b.exponent) := by
  have hh (j : ℕ) : b.Bounds (iterate H j) (b.factor ^ j) := by
    induction j with
    | zero => rw [pow_zero, iterate]; exact b.start
    | succ j ih => rw [pow_succ', iterate]; exact ih.step
  have h := hh r
  exact ⟨h.den.increase (b.factor_bound r) le_rfl,
    fun i => (h.point i).increase (b.factor_bound r) le_rfl,
    fun i => (h.shift i).increase (b.factor_bound r) le_rfl⟩

end Rate

end
end SectionConjecture.LogBound.Complexity
