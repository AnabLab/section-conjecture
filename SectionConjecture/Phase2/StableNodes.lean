import SectionConjecture.Phase2.NodeParts
import SectionConjecture.Phase2.RootOfSplit

/-!
# Node data from the collar norm

Fix a finite extension `D` of `K₀`, a function `t` and integers `r, a, b`. The regular
functions over the punctured line are uniformly bounded on the rank-one points of the
closed collar `a / r ≤ v(t) ≤ b / r`, so their valuation bounds there define a ring norm.
A completion in this norm models the algebra of the inverse image of the collar in §4
of *The p-adic section conjecture* (6 October 2026). The regular functions are dense in
it, every rank-one point of the collar evaluates continuously, and `p` has norm less
than one. Thus `HasNodeData` reduces to annular factors of `t` in every such completion.
-/

namespace SectionConjecture.Phase2

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

section DenseBaseChange

/-- The Laurent polynomials in `t` are regular over the punctured line. -/
theorem laurent_mem_collarRing (D : IntermediateField K₀ (Ω F)) {t : K₀} (ht : t ≠ 0)
    {x : Ω F} (hx : x ∈ Algebra.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹}) :
    x ∈ collarRing D t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact (collarUnit D t ht : collarRing D t).2
    · exact ((collarUnit D t ht)⁻¹ : (collarRing D t)ˣ).val.2
  | algebraMap c =>
    exact ⟨D.algebraMap_mem ⟨c, IntermediateField.subset_adjoin F _ c.2⟩,
      fun _ V hV _ ↦ coe_mem_of_liesOver hV c⟩
  | add x y _ _ hx hy => exact (collarRing D t).add_mem hx hy
  | mul x y _ _ hx hy => exact (collarRing D t).mul_mem hx hy

/-- Density of the regular functions gives the base change data of `IsDenseBaseChange`,
with `B` the closure of the Laurent polynomials. When the target is the algebra of the
inverse annulus, this closure is the image of the completed annulus algebra. -/
theorem IsDenseBaseChange.of_denseRange {D : IntermediateField K₀ (Ω F)} {t : K₀}
    (ht : t ≠ 0) {A : Type} [NormedCommRing A] {f : collarRing D t →+* A}
    (hf : DenseRange f) : IsDenseBaseChange D t f := by
  unfold IsDenseBaseChange
  intro S
  let φ : S →+* collarRing D t :=
    { toFun := fun s ↦ ⟨s, laurent_mem_collarRing D ht s.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let ψ : S →+* A := f.comp φ
  let B : Subring A := ψ.range.topologicalClosure
  let ι : S →+* B :=
    { toFun := fun s ↦ ⟨ψ s, ψ.range.le_topologicalClosure (ψ.mem_range_self s)⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ψ _ _)
      map_zero' := Subtype.ext (map_zero ψ)
      map_add' := fun _ _ ↦ Subtype.ext (map_add ψ _ _) }
  let : Algebra S (collarRing D t) := φ.toAlgebra
  let : Algebra S A := ψ.toAlgebra
  let : Algebra S B := ι.toAlgebra
  let : Algebra B A := B.subtype.toAlgebra
  have : IsScalarTower S B A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g : collarRing D t →ₐ[S] A := { f with commutes' := fun _ ↦ rfl }
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, g, fun _ ↦ rfl, rfl, ?_, continuous_subtype_val, ?_⟩
  · refine Subtype.dense_iff.mpr fun y hy ↦ closure_mono ?_ hy
    rintro _ ⟨s, rfl⟩
    exact ⟨ι s, ⟨s, rfl⟩, rfl⟩
  · refine hf.mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ x, by simp [g]⟩

end DenseBaseChange

section NodeData

variable {p ℓ : ℕ} {W : ValuationSubring (Ω F)} {r a b : ℕ}

/-- The closed collar `a / r ≤ v(t) ≤ b / r` is the closed collar of `t ^ r`
with endpoints `a` and `b`. -/
theorem mem_collarValuations_pow {t : K₀} {V : ValuationSubring (Ω F)} :
    V ∈ collarValuations p W (t ^ r) a b ↔ IsCoatom V ∧
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) ∧
        V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) ^ r ∧
          V.valuation (t : Ω F) ^ r ≤ V.valuation (p : Ω F) ^ a := by
  simp only [collarValuations, Set.mem_ofPred_eq, IntermediateField.coe_pow, map_pow]

/-- Annular factors of `t` in a completion of the regular functions, for a norm given
by the valuation bounds on the closed collar, give the data of `HasNodeData`. -/
theorem HasNodeData.of_ringNorm [Fact p.Prime] {D : IntermediateField K₀ (Ω F)} {t : K₀}
    (ht : t ≠ 0) {L : RingNorm (collarRing D t)}
    (hL : ∀ (x : collarRing D t) (n : ℤ), L x ≤ (p : ℝ) ^ n ↔
      ∀ V ∈ collarValuations p W (t ^ r) a b,
        V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ (-n))
    {A : Type} [NormedCommRing A] {f : collarRing D t →+* A} (hd : DenseRange f)
    (hn : ∀ x, ‖f x‖ = L x)
    (hfac : HasAnnularFactors ℓ (f (collarUnit D t ht : collarRing D t))) :
    HasNodeData p ℓ W D t r a b := by
  refine ⟨ht, A, inferInstance, f, IsDenseBaseChange.of_denseRange ht hd, ?_, hfac, ?_⟩
  · rw [← map_natCast f, hn]
    refine ((hL _ (-1)).mpr fun V _ ↦ ?_).trans_lt ?_
    · simp
    · rw [zpow_neg_one]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  · intro V hV hcV hb ht'
    refine ⟨1, one_pos, fun x hx ↦ (V.valuation_le_one_iff _).mp ?_⟩
    have h := (hL x 0).mp (by rw [zpow_zero, ← hn]; exact hx.le) V
      (mem_collarValuations_pow.mpr ⟨hV, hcV, hb, ht'⟩)
    rwa [neg_zero, zpow_zero] at h

/-- Over a closed collar without rank-one points, the zero ring, the algebra of the
empty inverse image, gives the data of `HasNodeData`. -/
theorem HasNodeData.of_not_nonempty {D : IntermediateField K₀ (Ω F)} {t : K₀} (ht : t ≠ 0)
    (h : ¬ (collarValuations p W (t ^ r) a b).Nonempty) : HasNodeData p ℓ W D t r a b := by
  let f : collarRing D t →+* PUnit :=
    { toFun := fun _ ↦ PUnit.unit
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine ⟨ht, PUnit, inferInstance, f,
    IsDenseBaseChange.of_denseRange ht (Function.Surjective.denseRange fun _ ↦ ⟨0, rfl⟩),
    by simp, ⟨Empty, inferInstance, fun _ ↦ PUnit, fun i ↦ i.elim, fun i ↦ i.elim,
      fun i ↦ i.elim, fun i ↦ i.elim, RingEquiv.ofUnique, fun i ↦ i.elim⟩,
    fun V hV hcV hb ht' ↦ (h ⟨V, mem_collarValuations_pow.mpr ⟨hV, hcV, hb, ht'⟩⟩).elim⟩

/-- **Node data from the collar norm.** The regular functions are bounded on the
rank-one points of the closed collar, so their valuation bounds there define a ring norm,
and they have a completion in it. Annular factors of `t` in every such completion give
the data of `HasNodeData`. A collar without rank-one points needs no norm. -/
theorem HasNodeData.of_forall_ringNorm [CharZero k] [Fact p.Prime] (hF : IsCurveFunctionField k F)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (hr0 : 0 < r) {D : IntermediateField K₀ (Ω F)}
    {t : K₀} (ht : t ≠ 0)
    (h : ∀ L : RingNorm (collarRing D t),
      (∀ (x : collarRing D t) (n : ℤ), L x ≤ (p : ℝ) ^ n ↔
        ∀ V ∈ collarValuations p W (t ^ r) a b,
          V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ (-n)) →
      ∀ (A : Type) [NormedCommRing A] [CompleteSpace A] (f : collarRing D t →+* A),
        DenseRange f → (∀ x, ‖f x‖ = L x) →
          ∃ s : collarRing D t, (s : Ω F) = t ∧ HasAnnularFactors ℓ (f s)) :
    HasNodeData p ℓ W D t r a b := by
  by_cases hS : (collarValuations p W (t ^ r) a b).Nonempty
  · let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    let S := collarValuations p W (t ^ r) a b
    have hpS (V) (hV : V ∈ S) : (p : Ω F)⁻¹ ∉ V :=
      fun h ↦ hp ((hV.2.1 (p : Kbar k F)⁻¹).mp h)
    have hbnd (x : collarRing D t) :
        ∃ n : ℕ, ∀ V ∈ S, (p : Ω F) ^ n * (x : Ω F) ∈ V := by
      obtain ⟨n, hn⟩ := exists_uniform_pow_mul_mem_of_constants_bounded hF
        (a := a) (b := b) hr0 W hp (fun c ↦ exists_mul_pow_mem_of_isCoatom hr hp c) x
      refine ⟨n, fun V hV ↦ ?_⟩
      obtain ⟨hv, hcV, hb, ht'⟩ := mem_collarValuations_pow.mp hV
      exact hn V hv hcV hb ht'
    obtain ⟨L, hL⟩ := exists_ringNorm_iff_valuation_bounds (collarRing D t) S hS p hpS hbnd
      (fun V hV ↦ exists_mul_pow_mem_of_isCoatom hV.1 (hpS V hV))
    obtain ⟨A, _, _, f, hd, hn⟩ := exists_dense_completion L
    obtain ⟨s, hs, hfac⟩ := h L hL A f hd hn
    refine HasNodeData.of_ringNorm ht hL hd hn ?_
    rwa [show (collarUnit D t ht : collarRing D t) = s from Subtype.ext hs.symm]
  · exact HasNodeData.of_not_nonempty ht hS

end NodeData

end SectionConjecture.Phase2

namespace SectionConjecture.Phase2

section Goals

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- **Annular factors on stable node collars**, *The p-adic section conjecture*
(6 October 2026), §4, `lem:etale-collars`, `lem:stable-edge-root` and
`lem:annular-unit`. Near each zero of `t`, use its order and the valuation of the
leading unit to translate a common deep interval to the local parameter. Choose node
annuli by blowups and apply model domination. The part outside the source node annuli
over a closed interval is compact. Its levels are rational, by the vertex and smooth
tube cases of `lem:etale-collars`; they form `S`.

Over a closed collar avoiding these levels, its inverse image lies in the source node
annuli. A common étale cover extracts `ℓ`-th roots of their stable edge coordinates.
By `lem:annular-unit`, on each annulus above the collar `t` is a constant times a
power of the edge coordinate times a principal unit. A norm given by the valuation
bounds on the collar is within a factor `p` of the uniform norm there. So a completion
of the regular functions in it is the algebra of the inverse image, the product of
these closed annuli: the regular functions are finite over the Laurent polynomials in
`t`, which are dense in the annulus algebra. This needs further decomposition. -/
theorem exists_stable_annular_factors [CharZero k]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F) (N : ℕ) :
    ∃ (u v : ℝ) (S : Set ℝ), (N : ℝ) ≤ u ∧ u < v ∧
      IsCompact S ∧ (∀ x ∈ S, ∃ q : ℚ, (q : ℝ) = x) ∧
      ∀ r a b : ℕ, 0 < r → a < b →
        Set.Icc ((a : ℝ) / r) ((b : ℝ) / r) ⊆ Set.Ioo u v \ S →
          ∃ Y : IntermediateField K₀ (Ω F), FiniteDimensional K₀ Y ∧
            (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
              ∀ x ∈ Y, ∃ a : K₀, V.valuation x = V.valuation (a : Ω F)) ∧
            ∀ L : RingNorm (collarRing Y t),
              (∀ (x : collarRing Y t) (n : ℤ), L x ≤ (p : ℝ) ^ n ↔
                ∀ V ∈ collarValuations p W (t ^ r) a b,
                  V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ (-n)) →
              ∀ (A : Type) [NormedCommRing A] [CompleteSpace A] (f : collarRing Y t →+* A),
                DenseRange f → (∀ x, ‖f x‖ = L x) →
                  ∃ s : collarRing Y t, (s : Ω F) = t ∧ HasAnnularFactors ℓ (f s) := by
  sorry

end Goals

end SectionConjecture.Phase2
