import SectionConjecture.LogBound.RankProfiles.Rows
import SectionConjecture.LogBound.RankTests.Bounds

/-!
# The ten charges before taking weighted means

Lemma 17.1 (`lem:table`). For an upper length bound take a
nonzero jet minor. For a lower length bound record only the ambient
dimension of the effects and any relations on their images. On G
these are all the coefficients of substitution along the arc.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open Filter Topology

open Module RankProfiles RankTests

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]
  {d h R : ℕ}

/-- A nonzero minor on the actual effects. Row evaluations can
be taken in any coordinate system on the jet target. -/
def Detected (E : Submodule K W) (n : ℕ) : Prop :=
  ∃ (v : Fin n → E) (p : W →ₗ[K] (Fin n → K)),
    (Matrix.of fun i j => p (v j) i).det ≠ 0

/-- An injection of the effects into the ambient coordinates,
together with independent equations vanishing on their image. -/
def Constrained (E : Submodule K W) (m e : ℕ) : Prop :=
  ∃ (u : E →ₗ[K] (Fin m → K)) (v : (Fin m → K) →ₗ[K] (Fin e → K)),
    Function.Injective u ∧ Function.Surjective v ∧ ∀ x, v (u x) = 0

/-- The minor witnesses a lower bound on the rank before charging. -/
theorem Detected.le {E : Submodule K W} [FiniteDimensional K E] {n : ℕ}
    (h : Detected E n) : n ≤ finrank K E := by
  obtain ⟨v, p, he⟩ := h
  have hv : LinearIndependent K ((p.comp E.subtype) ∘ v) :=
    Matrix.linearIndependent_cols_of_det_ne_zero he
  simpa using (LinearIndependent.of_comp (p.comp E.subtype) hv).fintype_card_le_finrank

/-- Charge the kernel of the substitution map on the ambient
coordinates. No lower rank estimate is needed on the arc. -/
theorem Constrained.le {E : Submodule K W} {m e : ℕ}
    (h : Constrained E m e) : finrank K E + e ≤ m := by
  obtain ⟨u, v, hu, hv, hz⟩ := h
  have hker : LinearMap.range u ≤ LinearMap.ker v := by
    rintro _ ⟨x, rfl⟩
    exact hz x
  have he := v.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hv, finrank_top, finrank_pi, finrank_pi,
    Fintype.card_fin, Fintype.card_fin] at he
  rw [(LinearEquiv.ofInjective u hu).finrank_eq]
  exact (Nat.add_le_add_right (Submodule.finrank_mono hker) e).trans_eq ((add_comm _ _).trans he)

/-- Jet dimensions before restricting to the arc. -/
def ambient (a : RankProfiles.Row) {m : ℕ} (z : Ranks.Slice h m) : ℕ :=
  match a with
  | .PI => z.x
  | .equations => z.c
  | .pc | .pcC | .C => 1
  | .top | .CXO => 0
  | .G | .CX => finrank ℂ z.both
  | .CN => finrank ℂ z.time

/-- Only the arc row G needs vanishing of the joint effect. -/
def relations (a : RankProfiles.Row) (m : ℕ) : ℕ :=
  match a with
  | .G => m
  | _ => 0

/-- Rank paid at one active level of the indicated row. -/
def charge (a : RankProfiles.Row) {m : ℕ} (z : Ranks.Slice h m) : ℕ :=
  ambient a z - relations a m

/-- The uncharged length of the original columns in each row. -/
def raw (H : Ranks.Hodge h d R) (a : RankProfiles.Row) (x : Data) : ℝ :=
  let B := (model H x).costs
  match a with
  | .PI => B.base + B.full (x .eta) + B.eqs
  | .equations => B.base + B.eqs
  | .pc => B.base + B.L
  | .pcC => B.base + 2 * B.L
  | .top => B.base + B.full (x .eta) + B.eqs + 2 * B.X + B.L + B.out
  | .G => B.base + B.hyperplane (x .eta) + B.eqs + B.X
  | .CX => B.L + B.X
  | .C => B.L
  | .CXO => B.L + B.X + B.out
  | .CN => B.L + B.X

/-- The codimension on G is the dimension of the parameter jets. -/
theorem charge_arc {m : ℕ} (z : Ranks.Slice h m) : charge .G z = finrank ℂ z.vanish := by
  have := z.both_dim
  have := z.vanish_dim
  simp only [charge, ambient, relations]
  omega

/-- Restore the ten formulas from §17, with exactly one charge per
active order. -/
theorem value_eq (H : Ranks.Hodge h d R) (a : RankProfiles.Row) (x : Data) :
    value H a x = raw H a x - 2 * x .eta * ∑ i, (charge a (H.costs.jets i) : ℝ) := by
  cases a <;> simp only [value, raw, charge_arc] <;>
    simp [Ranks.Costs.sumCX, Ranks.Costs.sumG, Ranks.Costs.sumCN, Ranks.Costs.charges,
      model, Ranks.Hodge.costs, charge, ambient, relations] <;> exact Or.inl rfl


end
end SectionConjecture.LogBound.Construction
