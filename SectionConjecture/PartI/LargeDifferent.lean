import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.NumberTheory.ShaAV.Statement.Points
import SectionConjecture.AbelianVarieties.Logarithm
import SectionConjecture.AbelianVarieties.PointTrace
import SectionConjecture.AbelianVarieties.SpecialMultiplication
import SectionConjecture.Foundations.IntSubringDVR
import SectionConjecture.Foundations.LogTransport
import SectionConjecture.PartI.DifferentTower
import SectionConjecture.PartI.LocalLogDivision
import SectionConjecture.PartI.LogBounded
import SectionConjecture.PartI.TraceFibers
import SectionConjecture.AbelianVarieties.PointTraceTower
import SectionConjecture.PartI.UniformTrace

/-!
# Large differents and the logarithm (#715, Lemma 2.2 `lem:large`)

Draft §2, `intnorms.tex` l.88–102: "If `B/k` has potentially good reduction of `p`-rank zero,
there are `D ≥ 2` and `C` depending only on `B, k` and the basis such that for any finite
extension `L/k` and any `P ∈ B(L)`, `v_p(Tr_{L/k} log_B P) ≥ ∂(L/k)/D − C`. After increasing
`C`, for every integer `m ≥ 0` we also have `∂(L/k) ≥ D(m + C) ⟹ Tr_{L/k} P ∈ p^m B(k)^∧_p`
where the trace on the right is taken in the group and then mapped to the completion."

The setting is that of §2 (l.3): `p` is odd and `k/ℚ_p` is finite and unramified. As in
`Foundations/CpExtensions.lean`, `k ⊆ ℂ_p` and `L` is a finite extension of `k` inside `ℂ_p`.

* **The logarithm.** `log_B` is `HasLog` for an origin chart `O` of `B`, with values on the chart
  functions. The draft's fixed basis is a finite set `s` of chart functions, and
  `v_p(x) ≥ c` is `‖x‖ ≤ p^{-c}`. The logarithm is additive and commutes with the continuous
  embeddings `σ : L → ℂ_p` (`HasLog.add_point`, `HasLog.map`), so
  `Tr_{L/k} log_B P = ∑_σ σ(log_B P) = log_B (Tr_{L/k} P)`. The statement bounds the logarithm of
  the trace.
* **The trace in the group.** `Tr_{L/k} P` is `CpExt.pointTrace`, a point over `ℂ_p`. The group
  `B(k)` is compact with an open subgroup isomorphic to `ℤ_p^g`, so
  `B(k)^∧_p / p^m = B(k) / p^m B(k)`. Hence the image of `Tr_{L/k} P ∈ B(k)` lies in
  `p^m B(k)^∧_p` exactly when `Tr_{L/k} P = p^m Q` for some `Q ∈ B(k)`.

We derive the logarithm bound from divisibility using boundedness on `B(k)`.
`TraceFibers` partitions the embeddings and `DifferentTower` bounds the loss in the
different after extending the base. Over the field of good reduction, we deduce
`exists_good_trace_bound` from `uniform_good_trace_baseChange` and the scaling estimate
of `LocalLogDivision`, which also supplies the local division radius. We prove that the
geometric residue field has characteristic `p` and specialize the shared Frobenius bound
to the good model. The open inputs are `exists_frobeniusBound_of_no_geometric_p_torsion`
in `FrobeniusBound` and `uniform_good_trace` in `UniformTrace`.
-/

noncomputable section

namespace SectionConjecture.PartI

open CpExt

/-- The sum of conjugates in draft §2, `intnorms.tex` l.35–37, is defined over `k`
for every finite extension, as used in Lemma 2.2 (`lem:large`, l.95–101). This is
`CpExt.exists_pointTrace_eq_map` (`AbelianVarieties/PointTraceTower.lean`) for `k/ℚ_p`. -/
theorem pointTrace_rational (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
    [Algebra k ℂ_[p]] (B : SAV.AbVar k) (L : IntermediateField k ℂ_[p])
    [FiniteDimensional k L] (P : B.Point L) :
    ∃ Q : B.Point k, pointTrace p B L P = B.map (Algebra.ofId k ℂ_[p]) Q :=
  exists_pointTrace_eq_map p B L P

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- In Lemma 2.2 (draft §2, `intnorms.tex` l.88–102), the logarithms of `p^m B(k)`
in the fixed coordinates have norm at most `p^b / p^m`, uniformly in `m`. -/
private theorem exists_log_bound_p_pow_smul {B : SAV.AbVar k} (O : AV.OriginChart B)
    (s : Finset O.R) :
    ∃ b : ℕ, ∀ (m : ℕ) (Q : B.Point k) (w : O.R → ℂ_[p]),
      O.HasLog (B.map (Algebra.ofId k ℂ_[p]) ((p ^ m) • Q)) w →
        ∀ a ∈ s, ‖w a‖ ≤ (p : ℝ) ^ (b : ℝ) * ((p : ℝ) ^ m)⁻¹ := by
  let i := IsScalarTower.toAlgHom ℚ_[p] k ℂ_[p]
  let : NormedField k := NormedField.induced k ℂ_[p] i i.injective
  let : NormedAlgebra ℚ_[p] k := NormedAlgebra.induced ℚ_[p] k ℂ_[p] i
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : IsUltrametricDist k := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have : ProperSpace k := FiniteDimensional.proper ℚ_[p] k
  have hi : Isometry (Algebra.ofId k ℂ_[p]) := fun _ _ ↦ rfl
  have hp := (Fact.out : p.Prime)
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnorm : ‖(p : k)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] k), norm_algebraMap', Padic.norm_p]
  have hv : ‖(p : k)‖ < 1 := hnorm.trans_lt (inv_lt_one_of_one_lt₀ hp')
  obtain ⟨u⟩ := O.exists_logarithm hp hv
  obtain ⟨A, hA⟩ := AV.Local.OriginChart.Logarithm.exists_bound u hp hv s
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt A hp'
  refine ⟨b, fun m Q w hw a ha ↦ ?_⟩
  have hlog := ((u.spec Q).nsmul (p ^ m)).map (Algebra.ofId k ℂ_[p]) hi.continuous
  rw [hw.unique hlog, Function.comp_apply, Pi.smul_apply]
  change ‖(p ^ m) • u.log Q a‖ ≤ _
  rw [nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow, hnorm, inv_pow, mul_comm,
    Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right ((hA Q a ha).trans hb.le) (by positivity)

/-- Round down the exponent in Lemma 2.2 (draft §2, `intnorms.tex` l.93–98).
The loss is at most one even when the different is too small for divisibility. -/
private theorem exists_trace_exponent {D : ℝ} (hD : 0 < D) (C₀ δ : ℝ) (b : ℕ) :
    ∃ m : ℕ, (m = 0 ∨ D * (m + C₀) ≤ δ) ∧
      (p : ℝ) ^ (b : ℝ) * ((p : ℝ) ^ m)⁻¹ ≤ (p : ℝ) ^ (C₀ + b + 1 - δ / D) := by
  let m := ⌊δ / D - C₀⌋₊
  refine ⟨m, ?_, ?_⟩
  · by_cases hm : m = 0
    · exact Or.inl hm
    · have h : (m : ℝ) ≤ δ / D - C₀ := (Nat.le_floor_iff' hm).mp le_rfl
      exact Or.inr ((le_div_iff₀' hD).mp (le_sub_iff_add_le.mp h))
  · have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have h : δ / D - C₀ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← Real.rpow_natCast (p : ℝ) m, ← div_eq_mul_inv, ← Real.rpow_sub (zero_lt_one.trans hp)]
    exact Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)

/-- In Lemma 2.2 (draft §2, `intnorms.tex` l.88–102, 207–230), divisibility of the
group trace implies both estimates after increasing the constant. Rationality of the
trace supplies the case `m = 0` for every different. -/
theorem large_different_of_divisibility (B : SAV.AbVar k) (O : AV.OriginChart B)
    (s : Finset O.R) (D : ℕ) (hD : 2 ≤ D) (C₀ : ℝ)
    (hdiv : ∀ m : ℕ, ∀ (L : IntermediateField k ℂ_[p]), FiniteDimensional k L →
      D * (m + C₀) ≤ different p k L → ∀ P : B.Point L,
        ∃ Q : B.Point k, pointTrace p B L P = B.map (Algebra.ofId k ℂ_[p]) ((p ^ m) • Q)) :
    ∃ C : ℝ, C₀ ≤ C ∧
      (∀ (L : IntermediateField k ℂ_[p]), FiniteDimensional k L →
        ∀ (P : B.Point L) (w : O.R → ℂ_[p]), O.HasLog (pointTrace p B L P) w →
          ∀ a ∈ s, ‖w a‖ ≤ (p : ℝ) ^ (C - different p k L / D)) ∧
      (∀ m : ℕ, ∀ (L : IntermediateField k ℂ_[p]), FiniteDimensional k L →
        D * (m + C) ≤ different p k L → ∀ P : B.Point L,
          ∃ Q : B.Point k, pointTrace p B L P = B.map (Algebra.ofId k ℂ_[p]) ((p ^ m) • Q)) := by
  obtain ⟨b, hb⟩ := exists_log_bound_p_pow_smul p O s
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hD)
  have hC : C₀ ≤ C₀ + b + 1 := by linarith [Nat.cast_nonneg (α := ℝ) b]
  refine ⟨C₀ + b + 1, hC, ?_, ?_⟩
  · intro L hL P w hw
    obtain ⟨m, hm, hpow⟩ := exists_trace_exponent p hD' C₀ (different p k L) b
    have htrace : ∃ Q : B.Point k,
        pointTrace p B L P = B.map (Algebra.ofId k ℂ_[p]) ((p ^ m) • Q) := by
      rcases hm with rfl | hm
      · simpa only [pow_zero, one_smul] using pointTrace_rational p B L P
      · exact hdiv m L hL hm P
    obtain ⟨Q, hQ⟩ := htrace
    rw [hQ] at hw
    exact fun a ha ↦ (hb m Q w hw a ha).trans hpow
  · intro m L hL h
    exact hdiv m L hL ((mul_le_mul_of_nonneg_left (add_le_add_right hC _) hD'.le).trans h)

/-- Descent of a chart ball along an isometric field embedding, as in the intersection
with `B(k)` in Lemma 2.2 (draft §2, `intnorms.tex` l.219–225). -/
private theorem mem_chartBall_of_map_mem {K : Type} [Field K] {B : SAV.AbVar K}
    {O : AV.OriginChart B} {s : Finset O.R} {F E : Type} [NormedField F] [NormedField E]
    [Algebra K F] [Algebra K E] {e : F →ₐ[K] E} (he : Isometry e) {Y : B.Point F} {t : ℝ}
    (h : B.map e Y ∈ AV.Local.chartBall O s E t) : Y ∈ AV.Local.chartBall O s F t := by
  obtain ⟨x, hx, hn⟩ := h
  obtain ⟨y, hy⟩ := SAV.lift_spec_patch O.inclusion (Additive.toMul Y) (by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum F) z default]
    change AV.image Y ∈ _
    rw [← AV.image_map e Y, ← hx]
    exact ⟨(SAV.specMap x).left (default : PrimeSpectrum E), rfl⟩)
  have hy' : O.toChart.point y = Y := congrArg Additive.ofMul hy
  have hxy : e.comp y = x := O.toChart.point_injective (by
    rw [← O.toChart.map_point, hy', hx])
  rw [← hxy, ← O.atZero_comp e] at hn
  refine ⟨y, hy', fun a ha ↦ ?_⟩
  rw [← dist_eq_norm, ← he.dist_eq, dist_eq_norm]
  exact hn a ha

/-- In Lemma 2.2 (draft §2, `intnorms.tex` l.210–230), a prime-to-`p` multiple of the
trace in a symmetric chart ball of radius `‖p‖ ^ m * r` gives a `p ^ m`-division point
of the trace over `k`. The same positive radius works for all extensions and multipliers. -/
theorem exists_pointTrace_division_of_nsmul_mem_symBall (B : SAV.AbVar k)
    (O : AV.OriginChart B) (s : Finset O.R) (hs : Algebra.adjoin k (s : Set O.R) = ⊤) :
    ∃ r : ℝ, 0 < r ∧ ∀ (m : ℕ) (L : IntermediateField k ℂ_[p]) [FiniteDimensional k L]
      (P : B.Point L) (N : ℕ), N.Coprime p →
        N • pointTrace p B L P ∈ AV.Local.symBall O s ℂ_[p] (‖(p : ℚ_[p])‖ ^ m * r) →
          ∃ Q : B.Point k, pointTrace p B L P = B.map (Algebra.ofId k ℂ_[p]) ((p ^ m) • Q) := by
  let i := IsScalarTower.toAlgHom ℚ_[p] k ℂ_[p]
  let : NormedField k := NormedField.induced k ℂ_[p] i i.injective
  let : NormedAlgebra ℚ_[p] k := NormedAlgebra.induced ℚ_[p] k ℂ_[p] i
  have hi : Isometry (Algebra.ofId k ℂ_[p]) := fun _ _ ↦ rfl
  obtain ⟨r, hr, hdiv⟩ := AV.Local.exists_p_pow_division_of_mem_symBall (O := O) (L := k) p hs
  refine ⟨r, hr, ?_⟩
  intro m L _ P N hN h
  obtain ⟨T, hT⟩ := pointTrace_rational p B L P
  rw [hT, ← map_nsmul] at h
  obtain ⟨V, hV⟩ := hdiv m (N • T)
    ⟨mem_chartBall_of_map_mem hi h.1, mem_chartBall_of_map_mem hi (by
      rw [map_neg]
      exact h.2)⟩
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr (hN.pow_right m)
  refine ⟨a • V + b • T, hT.trans (congrArg (B.map (Algebra.ofId k ℂ_[p])) ?_)⟩
  rw [nsmul_add, smul_comm (p ^ m) a, smul_comm (p ^ m) b, hV]
  simpa only [add_zsmul, mul_zsmul, natCast_zsmul, one_zsmul] using
    congrArg (fun z : ℤ ↦ z • T) hab.symm

open AlgebraicGeometry TauCeti in
/-- In Lemma 2.2 (draft §2, `intnorms.tex` l.107–115), the first torsion level of
the geometric special fibre has just one point when the Tate module has rank zero. -/
private theorem geometric_p_torsion_eq_zero_of_pRank_eq_zero {K : Type} [Field K]
    {A : SAV.AbVar K} {O : ValuationSubring K} (𝒜 : A.GoodModel O) (h𝒜 : 𝒜.pRank p = 0)
    (x : 𝒜.PointOf (specialGeometric O)) (hx : p • x = 0) : x = 0 := by
  let t := Spec.map (CommRingCat.ofHom (specialGeometric O))
  obtain ⟨f, hf⟩ := AV.card_pow_torsion_geometric 𝒜.sch t p
  have hcard (n : ℕ) :
      Nat.card (TateModuleLevel p (𝒜.PointOf (specialGeometric O)) n) = (p ^ n) ^ f :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ AddSubgroup.torsionBy.nsmul_iff)).trans
      (hf n)
  have hrank : 𝒜.pRank p = f := TateModule.finrank_eq_of_natCard hcard
  have hone := hcard 1
  rw [← hrank, h𝒜, pow_zero] at hone
  have := (Nat.card_eq_one_iff_unique.mp hone).1
  let y : TateModuleLevel p (𝒜.PointOf (specialGeometric O)) 1 :=
    ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr (by rwa [pow_one])⟩
  exact congrArg Subtype.val (Subsingleton.elim y 0)

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- The geometric residue field in Lemmas 2.2 (`intnorms.tex` l.113–126) and 4.1
(`splitlocal.tex` l.179–191) has characteristic `p`, since `‖p‖ < 1` in `ℂ_[p]`. -/
theorem charP_geometric_intSubring (E : IntermediateField k ℂ_[p]) :
    CharP (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E))) p := by
  have : CharP (IsLocalRing.ResidueField (intSubring p E)) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (IsLocalRing.residue _),
      IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnit_intSubring_iff]
    have hp : ‖(p : ℂ_[p])‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
      exact Padic.norm_p_lt_one
    simpa using hp.ne
  infer_instance

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- **Special-fibre Frobenius bound** for Lemma 2.2 (draft §2, `intnorms.tex` l.113–126).
Specialize `exists_frobeniusBound_of_no_geometric_p_torsion` to the good model at its
geometric special point. The resulting kernel inclusion holds on every test algebra,
including nonreduced ones. -/
theorem exists_frobeniusBound_of_geometric_p_torsion_eq_zero (B : SAV.AbVar k)
    (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E]
    (𝒜 : (B.baseChange E).GoodModel (intSubring p E))
    (h : ∀ x : 𝒜.PointOf (specialGeometric (intSubring p E)), p • x = 0 → x = 0) :
    ∃ D : ℕ, 2 ≤ D ∧ 𝒜.FrobeniusBound p D := by
  have := charP_geometric_intSubring p E
  exact exists_frobeniusBound_of_no_geometric_p_torsion 𝒜.sch p
    (specialGeometric (intSubring p E)) h

/-- Extension of a chart ball along an isometric field embedding in Lemma 2.2
(draft §2, `intnorms.tex` l.210–225). -/
private theorem map_mem_chartBall {K : Type} [Field K] {B : SAV.AbVar K}
    {O : AV.OriginChart B} {s : Finset O.R} {F E : Type} [NormedField F] [NormedField E]
    [Algebra K F] [Algebra K E] {e : F →ₐ[K] E} (he : Isometry e) {Y : B.Point F} {t : ℝ}
    (h : Y ∈ AV.Local.chartBall O s F t) : B.map e Y ∈ AV.Local.chartBall O s E t := by
  obtain ⟨x, rfl, hn⟩ := h
  refine ⟨e.comp x, (O.toChart.map_point e x).symm, fun a ha ↦ ?_⟩
  rw [← O.atZero_comp e, AlgHom.comp_apply, AlgHom.comp_apply, ← dist_eq_norm,
    he.dist_eq, dist_eq_norm]
  exact hn a ha

/-- **Good-reduction trace estimate** for Lemma 2.2 (draft §2, `intnorms.tex` l.103–230).
Choose the Frobenius exponent from the geometric special fibre. For each radius,
apply `uniform_good_trace_baseChange` at exponent `m + t`, where the fixed extra
power `p ^ t` and a prime-to-`p` multiplier put the trace in the required symmetric
chart ball over `E`. The isometry `E → ℂ_[p]` preserves both chart bounds. -/
theorem exists_good_trace_bound (hp : p ≠ 2) (B : SAV.AbVar k)
    (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E]
    (𝒜 : (B.baseChange E).GoodModel (intSubring p E)) (h𝒜 : 𝒜.pRank p = 0)
    (O : AV.OriginChart B) (s : Finset O.R) (hs : Algebra.adjoin k (s : Set O.R) = ⊤) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ r : ℝ, 0 < r → ∃ C : ℝ,
      ∀ (m : ℕ) (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M],
        D * (m + C) ≤ different p E M → ∀ P : B.Point M,
          ∃ N : ℕ, N.Coprime p ∧
            N • (∑ τ : M →ₐ[E] ℂ_[p], B.map (τ.restrictScalars k) P) ∈
              AV.Local.symBall O s ℂ_[p] (‖(p : ℚ_[p])‖ ^ m * r) := by
  obtain ⟨D, hD, hF⟩ := exists_frobeniusBound_of_geometric_p_torsion_eq_zero p B E 𝒜
    (geometric_p_torsion_eq_zero_of_pRank_eq_zero p 𝒜 h𝒜)
  obtain ⟨C₀, hgood⟩ := uniform_good_trace_baseChange p hp hD E
  have hfin : FiniteDimensional ℚ_[p] E := Module.Finite.trans k E
  have : IsScalarTower ℚ_[p] E ℂ_[p] := IsScalarTower.to₁₃₄ ℚ_[p] k E ℂ_[p]
  let i := IsScalarTower.toAlgHom ℚ_[p] E ℂ_[p]
  let nE := NormedField.induced E ℂ_[p] i i.injective
  let aE := NormedAlgebra.induced ℚ_[p] E ℂ_[p] i
  have hi : Isometry E.val := fun _ _ ↦ rfl
  refine ⟨D, hD, fun r hr ↦ ?_⟩
  obtain ⟨t, N, hN, hscale⟩ :=
    @AV.Local.exists_nsmul_p_pow_mem_symBall k _ B O s E nE _ p _ aE hfin hs r hr
  refine ⟨(t : ℝ) + C₀, ?_⟩
  intro m M _ hδ P
  have hM : D * (↑(m + t) + C₀) ≤ different p E M := by
    rw [Nat.cast_add, add_assoc]
    exact hδ
  obtain ⟨Q, hQ⟩ := hgood B 𝒜 hF (m + t) M hM P
  refine ⟨N, hN, ?_⟩
  rw [hQ, ← map_nsmul]
  have h := hscale m Q
  exact ⟨map_mem_chartBall hi h.1, by
    rw [← map_neg]
    exact map_mem_chartBall hi h.2⟩

/-- Prime-to-`p` saturation combines the multipliers of the orbit sums in Lemma 2.2
(draft §2, `intnorms.tex` l.210–217). -/
private def primeToPSaturation {A : Type*} [AddCommGroup A] (H : AddSubgroup A) :
    AddSubgroup A where
  carrier := {x | ∃ N : ℕ, N.Coprime p ∧ N • x ∈ H}
  zero_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨n * m, hn.mul_left hm, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm n m x]
    exact H.add_mem (H.nsmul_mem hx m) (H.nsmul_mem hy n)
  neg_mem' := by
    rintro x ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [smul_neg]; exact H.neg_mem hx⟩

/-- Descent of the group estimate in Lemma 2.2 (draft §2, `intnorms.tex` l.200–230).
Each orbit sum lies in the prime-to-`p` saturation of the same small symmetric ball. -/
private theorem exists_pointTrace_divisibility (hp : p ≠ 2) (B : SAV.AbVar k)
    (hB : PotentiallyGoodPRankZero p B) (O : AV.OriginChart B) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ C : ℝ,
      ∀ m : ℕ, ∀ (L : IntermediateField k ℂ_[p]), FiniteDimensional k L →
        D * (m + C) ≤ different p k L → ∀ P : B.Point L,
          ∃ Q : B.Point k, pointTrace p B L P = B.map (Algebra.ofId k ℂ_[p]) ((p ^ m) • Q) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨E, hE, 𝒜, h𝒜⟩ := hB
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := k) (A := O.R)
  obtain ⟨r₁, hr₁, hdiv⟩ := exists_pointTrace_division_of_nsmul_mem_symBall p B O t ht
  obtain ⟨r₂, hr₂⟩ := AV.Local.exists_smallRadius O ℂ_[p] ht
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂.1
  obtain ⟨D, hD, hgood⟩ := exists_good_trace_bound p hp B E 𝒜 h𝒜 O t ht
  obtain ⟨C, hC⟩ := hgood r hr
  obtain ⟨c, hc⟩ := exists_different_le_add p E
  refine ⟨D, hD, C + c / D, ?_⟩
  intro m L hL hδ P
  have hp₀ : 0 < ‖(p : ℚ_[p])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hsmall : AV.Local.SmallRadius O t ℂ_[p] (‖(p : ℚ_[p])‖ ^ m * r) :=
    hr₂.mono (mul_pos (pow_pos hp₀ m) hr)
      ((mul_le_of_le_one_left hr.le (pow_le_one₀ hp₀.le Padic.norm_p_lt_one.le)).trans
        (min_le_right _ _))
  let H := AV.Local.symBallSubgroup O t ℂ_[p] hsmall
  have htrace : pointTrace p B L P ∈ primeToPSaturation p H := by
    rw [pointTrace, finsum_eq_sum_of_fintype, AddMonoidHom.finsetSum_apply]
    refine sum_embeddings_mem E _ (fun σ : L →ₐ[k] ℂ_[p] ↦ B.map σ P) ?_
    intro M _ ι
    have hM : D * (m + C) ≤ different p E M := by
      have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hD)
      have h := hδ.trans (hc L M ι)
      rw [← add_assoc, mul_add, mul_div_cancel₀ _ hD'.ne'] at h
      exact le_of_add_le_add_right h
    simp only [B.map_comp]
    exact hC m M hM (B.map ι P)
  obtain ⟨N, hN, hmem⟩ := htrace
  exact hdiv m L P N hN (AV.Local.symBall_mono
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_pos hp₀ m).le) hmem)

/-- **Lemma 2.2** (`lem:large`, draft §2 l.88–102). For `B/k` with potentially good reduction of
`p`-rank zero there are `D ≥ 2` and `C` such that for every finite extension `L/k` in `ℂ_p` and
every `P ∈ B(L)`:
* `v_p(log_B (Tr_{L/k} P)) ≥ ∂(L/k)/D − C` in the coordinates `s`;
* if `∂(L/k) ≥ D(m + C)`, then `Tr_{L/k} P ∈ p^m B(k)`.

Proof in the draft (l.103–230): over a finite extension with good reduction, multiplication by
the prime-to-`p` order of the special fibre reduces to formal points. `p`-rank zero gives
`[p^{r(D−1)}]` factoring through `F^{rD}` on the special fibre. This bounds the coefficients of
the formal logarithm and of `[p^{r(D−1)}]`, and `v_p(Tr x) ≥ v_p(x) + ∂ − 1/e` (eq:diffmet)
then gives both bounds. -/
theorem large_different (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (B : SAV.AbVar k) (hB : PotentiallyGoodPRankZero p B) (O : AV.OriginChart B)
    (s : Finset O.R) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ C : ℝ,
      (∀ (L : IntermediateField k ℂ_[p]), FiniteDimensional k L →
        ∀ (P : B.Point L) (w : O.R → ℂ_[p]), O.HasLog (pointTrace p B L P) w →
          ∀ a ∈ s, ‖w a‖ ≤ (p : ℝ) ^ (C - different p k L / D)) ∧
      (∀ m : ℕ, ∀ (L : IntermediateField k ℂ_[p]), FiniteDimensional k L →
        D * (m + C) ≤ different p k L → ∀ P : B.Point L,
          ∃ Q : B.Point k, pointTrace p B L P = B.map (Algebra.ofId k ℂ_[p]) ((p ^ m) • Q)) := by
  -- The comparison of differents and local division work even for ramified k.
  obtain ⟨D, hD, C₀, hdiv⟩ := exists_pointTrace_divisibility p hp B hB O
  obtain ⟨C, -, hlog, htrace⟩ := large_different_of_divisibility p B O s D hD C₀ hdiv
  exact ⟨D, hD, C, hlog, htrace⟩

end SectionConjecture.PartI
