import SectionConjecture.LogBound.Hubs.RootCover
import SectionConjecture.LogBound.ReceiverRows.Row

/-!
# Root covers through one physical point

Corollary 23.5 (`cor:orduse`), the paragraph on the common root cover, and trchoice.tex
(the matched receivers). The rows on a hub list have their own variables, root orders `e`,
windings and depth points `x`. A row is evaluated at the tuple `x_j · z_{slot j} ^ {wind j}`
(`ReceiverRows.restrict`), and the root cover of the row reads `z` from the common torus
(`Hubs.RootCover.lower`). Different rows read the same physical variable at different root
levels. They all see one specialization when every row's tuple is a power of one common point
`X · U`, with `U` on the common torus.

Fix `E` divisible by every `e_j · wind_j`, and a point `X` on the radii at level `E`:
`‖X_φ‖ = exp (−W_φ / E)` (`exists_point`, from one depth point by algebraic closedness). Put
`power_j = E / (e_j · wind_j)`. Then `‖X‖ ^ {power_j · wind_j} = exp (−W / e_j) = ‖x_j‖`
(`norm_pow_of_norm`), so the units `unit_j` with `unit_j ^ {wind_j} = X ^ {E / e_j} / x_j` have norm
one (`throughPoint`). Then exactly, without multiplicativity of rounding,

  `x_j · (lower U)_j ^ {wind_j} = (X_{axis j} · U_{axis j}) ^ {E / e_j}`

(`throughPoint_lower`, and `restrict_throughPoint` for the tuple of a row read through `slot`).

* `RootCover.throughPoint`, `throughPoint_axis`, `throughPoint_power`, `throughPoint_lower`.
* `restrict_throughPoint`.
* `norm_pow_of_norm`, `exists_point`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Hubs.RootCover

noncomputable section

open UnitGrid

variable {p a b : ℕ} [Fact p.Prime]

/-- The units of a root cover through one point have norm one. -/
theorem norm_root_eq_one {x X : ℂ_[p]} {n w : ℕ} (hw : 0 < w) (hx : x ≠ 0)
    (hn : ‖x‖ = ‖X‖ ^ n) {t : ℂ_[p]} (ht : t ^ w = X ^ n / x) : ‖t‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hw.ne').mp
  rw [← norm_pow, ht, norm_div, norm_pow, ← hn, div_self (norm_ne_zero_iff.mpr hx), one_pow]

/-- **The root cover through one point.** Given the axis, positive powers and windings, depth
points `x` and a point `X` of the common torus' radii with `‖x_i‖ = ‖X_{axis i}‖ ^ {power_i · wind_i}`,
the units are `wind_i`-th roots of `X_{axis i} ^ {power_i · wind_i} / x_i`. -/
def throughPoint (axis : Fin a ↪ Fin b) (power wind : Fin a → ℕ) (hp : ∀ i, 0 < power i)
    (hw : ∀ i, 0 < wind i) (x : Fin a → ℂ_[p]) (X : Fin b → ℂ_[p]) (hx : ∀ i, x i ≠ 0)
    (hn : ∀ i, ‖x i‖ = ‖X (axis i)‖ ^ (power i * wind i)) : RootCover p a b where
  axis := axis
  power := power
  pos := hp
  unit i := ⟨(IsAlgClosed.exists_pow_nat_eq (X (axis i) ^ (power i * wind i) / x i) (hw i)).choose,
    norm_root_eq_one (hw i) (hx i) (hn i)
      (IsAlgClosed.exists_pow_nat_eq (X (axis i) ^ (power i * wind i) / x i) (hw i)).choose_spec⟩

variable (axis : Fin a ↪ Fin b) (power wind : Fin a → ℕ) (hp : ∀ i, 0 < power i)
  (hw : ∀ i, 0 < wind i) (x : Fin a → ℂ_[p]) (X : Fin b → ℂ_[p]) (hx : ∀ i, x i ≠ 0)
  (hn : ∀ i, ‖x i‖ = ‖X (axis i)‖ ^ (power i * wind i))

theorem throughPoint_axis : (throughPoint axis power wind hp hw x X hx hn).axis = axis := rfl

theorem throughPoint_power : (throughPoint axis power wind hp hw x X hx hn).power = power := rfl

/-- **Every lower tuple is a power of the common point.** -/
theorem throughPoint_lower (U : Torus p b) (i : Fin a) :
    x i * ((throughPoint axis power wind hp hw x X hx hn).lower U i).val ^ wind i =
      (X (axis i) * (U (axis i)).val) ^ (power i * wind i) := by
  have ht := (IsAlgClosed.exists_pow_nat_eq (X (axis i) ^ (power i * wind i) / x i)
    (hw i)).choose_spec
  change x i * ((IsAlgClosed.exists_pow_nat_eq (X (axis i) ^ (power i * wind i) / x i)
    (hw i)).choose * (U (axis i)).val ^ power i) ^ wind i = _
  rw [mul_pow, ht, ← pow_mul, mul_pow, ← mul_assoc, mul_div_cancel₀ _ (hx i)]

/-- **The tuple of a row read through its slots is a power of the common point.** The row's
variables `J` are read through `slot`, with depth points and windings those of their slots. -/
theorem restrict_throughPoint {J : Type} (slot : J → Fin a) (xJ : J → ℂ_[p]) (windJ : J → ℕ)
    (hxJ : ∀ j, xJ j = x (slot j)) (hwJ : ∀ j, windJ j = wind (slot j)) (U : Torus p b) (j : J) :
    xJ j * ReceiverRows.restrict slot ((throughPoint axis power wind hp hw x X hx hn).lower U) j ^
        windJ j =
      (X (axis (slot j)) * (U (axis (slot j))).val) ^ (power (slot j) * wind (slot j)) := by
  rw [hxJ, hwJ]
  exact throughPoint_lower axis power wind hp hw x X hx hn U (slot j)

/-- On the radii at level `E`, the `n`-th power of the point is on the radii at level `e` when
`n · e = E`. -/
theorem norm_pow_of_norm {F : Type*} [NormedField F] {X : F} {W : ℝ} {n e E : ℕ} (hn : 0 < n)
    (he : 0 < e) (hX : ‖X‖ = Real.exp (-W / E)) (hE : n * e = E) :
    ‖X‖ ^ n = Real.exp (-W / e) := by
  rw [hX, ← Real.exp_nat_mul, ← hE]
  congr 1
  have he' : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast
  field_simp

/-- **A point on the radii at level `E`**: a root of one depth point on the radii at level `e`,
by algebraic closedness. -/
theorem exists_point {x₀ : ℂ_[p]} {W : ℝ} {n e E : ℕ} (hn : 0 < n) (he : 0 < e)
    (hx : ‖x₀‖ = Real.exp (-W / e)) (hE : n * e = E) :
    ∃ X : ℂ_[p], X ^ n = x₀ ∧ ‖X‖ = Real.exp (-W / E) := by
  obtain ⟨X, hX⟩ := IsAlgClosed.exists_pow_nat_eq x₀ hn
  refine ⟨X, hX, ?_⟩
  apply (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le hn.ne').mp
  rw [← norm_pow, hX, hx, ← Real.exp_nat_mul, ← hE]
  congr 1
  have he' : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast
  field_simp

end

end SectionConjecture.LogBound.Hubs.RootCover
