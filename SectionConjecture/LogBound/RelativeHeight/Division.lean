import SectionConjecture.LogBound.RelativeHeight.Uniform

/-!
# The height of a division point in Lemma 12.2

Compare all extension fields by embedding in one algebraic
closure of the ground field. Iterate the one-step estimate
inside the fixed chart, using exactly the open condition that
appears in the Taylor rank calculation.
-/

open SAV MvPolynomial OAI.NumberTheory.Transcendence.Arith

namespace SectionConjecture.LogBound.RelativeHeight

open AV Vertical Division

noncomputable section

variable {k σ : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] [Finite σ]
  {G : AbVar k} {O : OriginChart G} {u : σ → O.R} {n : ℕ}
  {V : Family G n} {s : V.Normalized O} {F : Formula k σ n}

/-- One constant for all points over all algebraic extensions of k
on the fixed open. It may be taken to be an integral power of two. -/
theorem multiple (ρ : Type) [Finite ρ] {D : ℕ} (hD : 0 < D) (hF : Formula.Computes s u D F)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    ∃ e : ℕ, ∀ {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Algebra k L]
      (q p : Tuple O ρ n L), IsUnit (aeval (q.q ∘ u) F.den) →
      Maps s D q p →
      1 + affineHeight (q.entries u) ≤ (2 : ℝ) ^ e * (1 + affineHeight (p.entries u)) := by
  have := Algebra.IsAlgebraic.trans ℚ k (AlgebraicClosure k)
  obtain ⟨C, _, hc⟩ := fixed (K := AlgebraicClosure k) ρ hD hF hu
  obtain ⟨e, he⟩ := exists_nat_gt C
  have hC : C ≤ (2 : ℝ) ^ e :=
    he.le.trans (by exact_mod_cast (show e < 2 ^ e from Nat.lt_two_pow_self).le)
  refine ⟨e, ?_⟩
  intro L _ _ _ _ q p hq hp
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := L) k
  let f := IsAlgClosed.lift (R := k) (S := L) (M := AlgebraicClosure k)
  have h₁ : IsUnit (aeval (f.comp q.q ∘ u) F.den) := by
    have h := hq.map f
    rwa [comp_aeval_apply] at h
  have h := hc (q.map f) (p.map f) h₁ (hp.map f)
  rw [Tuple.map_entries, Tuple.map_entries] at h
  change 1 + affineHeight (fun j => f (q.entries u j)) ≤
    C * (1 + affineHeight (fun j => f (p.entries u j))) at h
  rw [affineHeight_map, affineHeight_map] at h
  exact h.trans (mul_le_mul_of_nonneg_right hC (add_nonneg zero_le_one (affineHeight_nonneg _)))

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The two corrections in (12.6) telescope, in the same order
as multiplication of the integers. -/
theorem remainder {ρ L : Type} [Field L] [Algebra k L] {m d : ℕ}
    {x y z : Tuple O ρ n L} (hy : Maps s (m * d) x y) (hz : Maps s d x z) :
    Maps s m z y where
  point := by rw [← hz.point, ← mul_smul, hy.point]
  horizontal := by rw [← hz.horizontal, ← mul_smul, hy.horizontal]
  vertical := by
    have e : y.v - m • z.v = (y.v - (m * d) • x.v) - m • (z.v - d • x.v) := by
      rw [smul_sub, mul_smul]
      abel
    rw [e, map_sub, map_nsmul, hy.vertical, hz.vertical, smul_sub, mul_smul]
    abel

/-- The exponent for the entire tuple precedes the choice of the
multiple, division level and all ensuing points. At level zero no
chart denominator is required. -/
theorem division (ρ : Type) [Finite ρ] (T : Tower s u) :
    ∃ e : ℕ, ∀ {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Algebra k L]
      (r : ℕ) (x y : Tuple O ρ n L), T.Allowed r x.q → Maps s (2 ^ r) x y →
      1 + affineHeight (x.entries u) ≤ ((2 : ℝ) ^ r) ^ e * (1 + affineHeight (y.entries u)) := by
  obtain ⟨e, he⟩ := multiple ρ (by decide) T.computes T.chart.generators
  refine ⟨e, ?_⟩
  intro L _ _ _ _ r x y ha hp
  induction r generalizing y with
  | zero =>
    rw [pow_zero] at hp
    have hx : Maps s 1 x x := by constructor <;> simp
    obtain rfl := hp.unique hx
    simp
  | succ r ih =>
    obtain ⟨t, ht, hden⟩ := ha r (Nat.lt_succ_self _)
    have hq : T.Allowed r x.q := fun j hj => ha j (Nat.lt_succ_of_lt hj)
    have hu : IsUnit (aeval (x.entries u) ((T.level r).bottom ρ)) := by
      rw [Formula.bottom_eval]
      exact (T.unit_iff r _).mpr hq
    obtain ⟨z, hz, _⟩ := Formula.realize (T.works r) x hu
    have ht' : t = z.q := O.toChart.point_injective (ht.symm.trans hz.point)
    subst t
    rw [pow_succ'] at hp
    refine (ih z hq hz).trans ((mul_le_mul_of_nonneg_left
      (he z y hden (remainder hp hz)) (by positivity)).trans ?_)
    rw [pow_succ (2 : ℝ) r, mul_pow, mul_assoc]

end
end SectionConjecture.LogBound.RelativeHeight
