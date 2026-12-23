import SectionConjecture.LogBound.Height.Combine
import SectionConjecture.LogBound.Projection.Descent
import SectionConjecture.AbelianVarieties.ChartMap
import SectionConjecture.AbelianVarieties.Reduction
import SectionConjecture.LogBound.Height.Place

/-!
# Specialization of the arithmetic graph at roots of unity

Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`. At each level choose a
place of `ℂ_[p]` at roots of unity (`Centres.exists_place`) and reduce points of
the target along it (`SAV.AbVar.exists_reduction`). This is a homomorphism to
algebraic points which fixes the constants. The fixed endomorphisms are given by
fixed formulas on fixed charts. Their values at the projected point therefore
have height `O(H)` after reduction.
-/

open Filter SAV CategoryTheory
open OAI.NumberTheory.Transcendence.Arith

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared

open AV Approximation SectionConjecture.LogBound.RootsOfUnity

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {w : Counterexample G U m y} {c : w.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  (d : c.Prepared u)

/-- The logarithm of the polynomial degree bound is a subpower index. -/
theorem small_log2 : d.SmallIndex fun j => (d.model.centres.family.H j).log2 := by
  let s := d.model.centres
  intro ε hε
  filter_upwards [s.family.subpower (ε / 2) (half_pos hε),
    s.scales.eventually (eventually_ge_atTop 2)] with j hj hs
  have hk : (s.family.k j : ℝ) ≤ (s.scale j : ℝ) ^ 2 := by
    have h : s.family.k j ≤ s.scale j ^ 2 := by
      rw [sq]
      exact (lt_twice_dyadic _).le.trans (Nat.mul_le_mul_right _ hs)
    exact_mod_cast h
  have hb : (2 : ℝ) ^ (s.family.H j).log2 ≤ (s.family.H j : ℝ) := by
    exact_mod_cast Nat.log2_self_le (Nat.ne_of_gt (s.family.hH j))
  refine (hb.trans hj).trans ?_
  apply (Real.rpow_le_rpow (by positivity) hk (half_pos hε).le).trans
  rw [← Real.rpow_natCast_mul (by positivity), Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num)]

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`, specialization at roots
of unity on the whole group of points. -/
theorem exists_specialization (π : Projector G p) {t : ℕ}
    (v : Fin t → LogBound.Projection.ring π.A ℂ_[p]) :
    ∃ (N : ℕ) (C : Fin N → AV.Chart π.A) (s : ∀ l, Finset (C l).R),
      (∀ l, Algebra.adjoin π.F (s l : Set (C l).R) = ⊤) ∧
      ∃ b : ℕ → ℕ, d.SmallIndex b ∧ ∀ᶠ j in atTop,
        ∃ σ : π.A.Point ℂ_[p] →+ π.A.Point ℂ_[p],
          (∀ x, Constant π (σ x)) ∧ (∀ x, Constant π x → σ x = x) ∧
          ∀ i, ∃ (l : Fin N) (g : (C l).R →ₐ[π.F] ℂ_[p]),
            (C l).point g = σ ((v i).val (d.projected (π.model c) j)) ∧
              (∀ r, IsAlgebraic ℚ (g r)) ∧
              affineHeight (fun r : s l => g r) ≤ 2 ^ b j := by
  classical
  let S := d.model.centres
  let Ω := algebraicClosure π.F ℂ_[p]
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed π.F
  have : Algebra.IsAlgebraic ℚ π.F := Algebra.IsAlgebraic.of_finite ℚ π.F
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ π.F Ω
  have hk (a : k) : algebraMap k ℂ_[p] a ∈ Ω :=
    mem_algebraicClosure_iff.mpr
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algebraMap.tower_top π.F)
  let kΩ : k →+* Ω := (algebraMap k ℂ_[p]).codRestrict Ω hk
  let : Algebra k Ω := kΩ.toAlgebra
  -- The fixed endomorphisms on the source chart.
  choose f hf using fun i => (show Represented (v i).val from (v i).property)
  let : Algebra π.F w.chart.R := Projector.base π w.chart
  let x (i : Fin t) : π.A.Point w.chart.R :=
    Additive.ofMul (Additive.toMul (π.plot w.chart) ≫ f i)
  have hx (i : Fin t) (q : w.chart.R →ₐ[k] ℂ_[p]) :
      π.A.map (π.restrict w.chart q) (x i) = (v i).val (π.point (w.chart.point q)) := by
    rw [← π.apply_plot w.chart]
    apply Additive.toMul.injective
    refine Eq.trans ?_ (hf i _).symm
    exact (Category.assoc (specMap (π.restrict w.chart q))
      (Additive.toMul (π.plot w.chart)) (f i)).symm
  let q₀ := (completion k p).comp w.f
  choose D hD using fun i => Plot.exists_formula (K := ℂ_[p]) (x i) (π.restrict w.chart q₀)
  -- Fixed polynomial presentations and height constants.
  have hgen : Algebra.adjoin k (Set.range fun a : c.s => (a : w.chart.R)) = ⊤ := by
    rw [← c.gens]
    congr 1
    ext r
    exact ⟨by rintro ⟨a, rfl⟩; exact a.property, fun h => ⟨⟨r, h⟩, rfl⟩⟩
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at hgen
  choose P hP using hgen
  choose A B hA hB hAB using fun r => exists_height_aeval_le (K := Ω) (P r)
  let Ki (i : Fin t) : ℝ := ∑ a : (D i).s,
    (A ((D i).b a) + B ((D i).b a) + (D i).n a * (A (D i).r + B (D i).r))
  have hKi (i : Fin t) : 0 ≤ Ki i := Finset.sum_nonneg fun a _ => by
    have := hA ((D i).b a); have := hB ((D i).b a); have := hA (D i).r; have := hB (D i).r
    positivity
  let Kc := ∑ i, Ki i
  have hKc : 0 ≤ Kc := Finset.sum_nonneg fun i _ => hKi i
  let cost := Branches.cost (Fin S.m) (((c.s ⊕ c.t) ⊕ Fin n) ⊕ d.model.params)
    (((p ^ S.b : ℕ) : ℚ)⁻¹)
  have hcost : 0 < cost := Branches.cost_pos _ _ _
  obtain ⟨c₀, hc₀⟩ := pow_unbounded_of_one_lt (Kc * cost) (one_lt_two (α := ℝ))
  refine ⟨t, fun i => (D i).C, fun i => (D i).s, fun i => (D i).gen,
    fun j => c₀ + (S.family.H j).log2 + 1,
    ((d.smallIndex_const c₀).add d.small_log2).add (d.smallIndex_const 1), ?_⟩
  -- A single regular function: the product of the denominators.
  have hr : completion k p (w.f (∏ i, (D i).r)) ≠ 0 := by
    rw [map_prod, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hD i
  filter_upwards [d.regular hr] with j ⟨q, hq₁, hq₂, hq₃⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hq₂
  -- Values of q lie in any ring containing the constants and the coordinates.
  have hqmem (M : Subring ℂ_[p]) (hkM : ∀ a : k, algebraMap k ℂ_[p] a ∈ M)
      (hgM : ∀ a : c.s, S.point j (.inl (.inl (.inl a))) ∈ M) (r : w.chart.R) : q r ∈ M := by
    rw [← hP r]
    induction P r using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, AlgHom.commutes]; exact hkM a
    | add P Q hP hQ => rw [map_add, map_add]; exact M.add_mem hP hQ
    | mul_X P a hP =>
      rw [map_mul, map_mul, MvPolynomial.aeval_X]
      exact M.mul_mem hP ((hq₃ a).symm ▸ hgM a)
  let E := IntermediateField.adjoin Ω (Set.range S.base)
  let L := IntermediateField.adjoin E (Set.range (S.point j))
  have hyL (i : Fin t) : q (D i).r ∈ L := by
    refine hqmem L.toSubalgebra.toSubring (fun a => ?_) (fun a => ?_) _
    · exact L.algebraMap_mem ⟨_, IntermediateField.algebraMap_mem E ⟨_, hk a⟩⟩
    · exact IntermediateField.subset_adjoin E _ ⟨_, rfl⟩
  obtain ⟨W, hΩ, ψ, hψ, -, hyW, hp, hH⟩ :=
    S.exists_place Ω j (fun i => q (D i).r) hyL fun i => hq₂ i (Finset.mem_univ i)
  obtain ⟨σ, hσc, hσid, hσq⟩ := π.A.exists_reduction Ω W hΩ ψ hψ
  refine ⟨σ, fun z => hσc z, fun z ⟨y, hy⟩ => hy ▸ hσid y, fun i => ?_⟩
  have hqW (r : w.chart.R) : π.restrict w.chart q r ∈ W :=
    hqmem W.toSubring (fun a => hΩ ⟨_, hk a⟩) (fun a => hp _) r
  obtain ⟨q', hq', hσ⟩ := hσq w.chart.R (x i) (π.restrict w.chart q) hqW
  have hz : (v i).val (d.projected (π.model c) j) =
      π.A.map (π.restrict w.chart q) (x i) := by
    rw [hx, hq₁]
    rfl
  have hr0 : Ω.val.comp q' (D i).r ≠ 0 := by
    obtain ⟨_, h⟩ := hyW i
    rw [AlgHom.comp_apply, hq']
    exact fun h' => h ((map_eq_zero_iff Ω.val Ω.val.injective).mp h')
  obtain ⟨g, hg, hgb⟩ := (D i).computes (Ω.val.comp q') hr0
  let γ (a : (D i).s) : Ω := q' ((D i).b a) / q' (D i).r ^ (D i).n a
  have hr0' : Ω.val (q' (D i).r) ≠ 0 := hr0
  have hgγ (a : (D i).s) : g a = γ a := by
    have h := hgb a
    change g a = Ω.val (q' ((D i).b a) / q' (D i).r ^ (D i).n a)
    rw [map_div₀, map_pow, eq_div_iff (pow_ne_zero _ hr0')]
    exact h
  refine ⟨i, g, hg.trans (by rw [hz, hσ]), fun r => ?_, ?_⟩
  · have hrange : Set.range g ⊆ Ω := Chart.range_subset g (D i).gen (by
      rintro _ ⟨a, ha, rfl⟩
      rw [hgγ ⟨a, ha⟩]
      exact (γ ⟨a, ha⟩).property)
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨g r, hrange ⟨r, rfl⟩⟩ : Ω)).algebraMap
  -- The height estimate.
  let q'k : w.chart.R →ₐ[k] Ω :=
    { q'.toRingHom with
      commutes' := fun a => by
        apply Subtype.ext
        change ((q' (algebraMap k w.chart.R a) : Ω) : ℂ_[p]) = algebraMap k ℂ_[p] a
        rw [hq']
        have h := hψ ⟨_, hk a⟩
        have e : (⟨π.restrict w.chart q (algebraMap k w.chart.R a), hqW _⟩ : W) =
            ⟨_, hΩ ⟨_, hk a⟩⟩ := Subtype.ext (q.commutes a)
        rw [e, h] }
  let X := affineHeight fun a : c.s => q'k a
  have hX0 : 0 ≤ X := affineHeight_nonneg _
  have hXH : 1 + X ≤ cost * S.family.H j := by
    refine le_trans (add_le_add_right ?_ 1) hH
    have e : (fun a : c.s => q'k a) =
        (fun l => ψ ⟨S.point j l, hp l⟩) ∘ fun a : c.s => (.inl (.inl (.inl a))) := by
      funext a
      change q' a = ψ ⟨S.point j (.inl (.inl (.inl a))), hp _⟩
      rw [hq']
      exact congrArg ψ (Subtype.ext (hq₃ a))
    rw [show X = affineHeight (fun a : c.s => q'k a) from rfl, e]
    exact affineHeight_comp_le (x := fun l => ψ ⟨S.point j l, hp l⟩) (Set.finite_range _)
      fun a : c.s => (.inl (.inl (.inl a)))
  have hq'h (r : w.chart.R) : height (q' r) ≤ A r + B r * X := by
    have e : q' r = MvPolynomial.aeval (fun a : c.s => q'k a) (P r) := by
      change q'k r = _
      conv_lhs => rw [← hP r]
      exact MvPolynomial.comp_aeval_apply (φ := q'k) (p := P r) _
    rw [e]
    exact hAB r _
  have hγ : affineHeight γ ≤ Ki i * (1 + X) := by
    refine (affineHeight_le_sum γ).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    refine (height_div_le _ _).trans ?_
    rw [height_pow]
    have h₁ := hq'h ((D i).b a)
    have h₂ := hq'h (D i).r
    have := hA ((D i).b a); have := hB ((D i).b a); have := hA (D i).r; have := hB (D i).r
    have hn : (0 : ℝ) ≤ (D i).n a := Nat.cast_nonneg _
    calc height (q' ((D i).b a)) + (D i).n a * height (q' (D i).r)
        ≤ (A ((D i).b a) + B ((D i).b a) * X) + (D i).n a * (A (D i).r + B (D i).r * X) :=
          add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hn)
      _ ≤ (A ((D i).b a) + B ((D i).b a) + (D i).n a * (A (D i).r + B (D i).r)) * (1 + X) := by
          refine le_of_sub_nonneg ?_
          have e : (A ((D i).b a) + B ((D i).b a) + (D i).n a * (A (D i).r + B (D i).r)) *
              (1 + X) - ((A ((D i).b a) + B ((D i).b a) * X) +
                (D i).n a * (A (D i).r + B (D i).r * X)) =
              A ((D i).b a) * X + B ((D i).b a) + (D i).n a * (A (D i).r * X + B (D i).r) := by
            ring
          rw [e]
          positivity
  have hKi' : Ki i ≤ Kc := Finset.single_le_sum (fun l _ => hKi l) (Finset.mem_univ i)
  have hHlt : (S.family.H j : ℝ) ≤ 2 ^ ((S.family.H j).log2 + 1) := by
    exact_mod_cast (Nat.lt_log2_self (n := S.family.H j)).le
  have e : (fun r : (D i).s => g r) = fun a => Ω.val (γ a) := funext hgγ
  rw [e, affineHeight_map Ω.val γ]
  calc affineHeight γ ≤ Ki i * (1 + X) := hγ
    _ ≤ Kc * (cost * S.family.H j) :=
        mul_le_mul hKi' hXH (by positivity) hKc
    _ = Kc * cost * S.family.H j := by ring
    _ ≤ 2 ^ c₀ * 2 ^ ((S.family.H j).log2 + 1) :=
        mul_le_mul hc₀.le hHlt (Nat.cast_nonneg _) (by positivity)
    _ = 2 ^ (c₀ + (S.family.H j).log2 + 1) := by rw [← pow_add, add_assoc]

end

end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared
