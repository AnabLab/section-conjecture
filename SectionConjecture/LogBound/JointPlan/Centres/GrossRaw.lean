import SectionConjecture.LogBound.JointPlan.Centres.ActiveLevels
import SectionConjecture.LogBound.JointPlan.Centres.ColumnMarkers
import SectionConjecture.LogBound.JointPlan.Centres.DormantParams
import SectionConjecture.LogBound.JointPlan.Centres.RowLevels

/-!
# Gross against raw ranks, per row

Step 3 of the rank calculation of Lemma 17.1 (`lem:table`, trrank 268–287) in #1944 (part 4e):
for each of the ten rows, the gross length of the row's chart is the length column of the
table, `Construction.raw H a (f.lengths r η)`.

The gross length is `RankTests.gross` of three pieces:
* the column markers of the chart: `presentMarker` on the presented charts and
  `(f.marker ∘ Sum.inr) ∘ σ` on the scalar charts, as in `present_cutoff`, `ph_cutoff` and
  `select_cutoff`;
* the active tape before the jets: `rowTape` on the rows `PI`, `I`, `P_c`, `P_c C` and `G`,
  `scalarTape` on `CX`, `C` and `CN`, and the pullback of the flag itself on `top` and `CXO`,
  whose rank column is `0`;
* the pullback of the dormant flag by the chart (through `matInr` on the scalar list).

This is the computation of the induced flags in the proof (trrank 290–304), at every right
endpoint `r`, every `η` and every shift `σ` of the source columns. The ranks of the last
column and the comparison with the actual restriction lengths (trrank 323–361) are not
used here. All ten rows hold with equality, so `.le` gives the hypothesis of `Input.of_star`
(upper rows `I`, `P_c`, `top`, `CX`, `C`) and `.ge` that of `Check.lower_of_star` (lower rows
`PI`, `P_c C`, `G`, `CXO`, `CN`).

The presented rows go through `gross_eq_add_of_finrank` (#2109): the raw kernel length
`Presentation.rawLength`, then the parameter levels. The active levels are those of
`activeCount` (#2112, #2132, #2148) and `finrank_top_active`; the dormant levels are those of
step 1 (`finrank_pull_dormant`, `sum_dormant_start` and its siblings, #2276) and step 2
(`finrank_top_dormant`, #2272, #2277). The scalar rows read their levels from step 2 through
`gross_eq_sum_levels`. The markers come from step 4 (`presentMarker_eq`, `marker_shared`,
#2317), and the lengths from `CentralFlags.lengths`.

The hypotheses are the central flags, `Fits` for the active and dormant flags with any
bounds, and on the rows with the uncut tape the kernel projection `PZ` of `exists_kernelProj`.
The arc row `G` needs a location on the arc, where the Hodge data record the omitted index
`e_d`; every other row holds at both locations.

## Main statements

* `gross_start_eq_raw`, `gross_last_eq_raw`, `gross_pc_eq_raw`, `gross_pcC_eq_raw`,
  `gross_top_eq_raw`: the rows `PI`, `I`, `P_c`, `P_c C` and `top`.
* `gross_ph_eq_raw`: the arc row `G`.
* `gross_cx_eq_raw`, `gross_c_eq_raw`, `gross_cxo_eq_raw`, `gross_cn_eq_raw`: the scalar rows
  `CX`, `C`, `CXO` and `CN`.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups FlagInterpolation
open Matrix Module

/-! ### Heights from levels on the coordinates -/

section Levels

variable {K : Type} [Field K] {D : Type} [Fintype D]

/-- The height of a tape whose level `t` has one dimension for each coordinate of level at
least `t` is the sum of the levels. -/
theorem ht_eq_sum_levels {n : ℕ} {F : Tape K D} (hF : Fits n F) (lev : D → ℕ)
    (hn : ∀ b, lev b ≤ n)
    (hlev : ∀ t, finrank K (F t) = (Finset.univ.filter fun b => t ≤ (lev b : ℤ)).card) :
    ht F = ∑ b, (lev b : ℤ) := by
  have h0 : F 0 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hlev 0, Finset.filter_true_of_mem fun b _ => Int.natCast_nonneg (lev b),
      Finset.card_univ, Module.finrank_fintype_fun_eq_card]
  rw [hF.ht_pos h0, ← sum_card_levels lev hn]
  exact Finset.sum_congr rfl fun t _ => by rw [hlev t]

/-- The gross length of a row whose active and dormant levels are levels on its coordinates:
each coordinate contributes its marker term and its two indices. -/
theorem gross_eq_sum_levels {n : ℕ} {F G : Tape K D} (hF : Fits n F) (hG : Fits n G)
    (levA levD : D → ℕ) (hA : ∀ b, levA b ≤ n) (hD : ∀ b, levD b ≤ n)
    (hFl : ∀ t, finrank K (F t) = (Finset.univ.filter fun b => t ≤ (levA b : ℤ)).card)
    (hGl : ∀ t, finrank K (G t) = (Finset.univ.filter fun b => t ≤ (levD b : ℤ)).card)
    (w : D → ℝ) (r η : ℝ) :
    RankTests.gross w F G r η =
      ∑ b, (2 * (r - w b) + 2 * (η * levA b + (1 - η) * levD b)) := by
  unfold RankTests.gross
  rw [ht_eq_sum_levels hF levA hA hFl, ht_eq_sum_levels hG levD hD hGl]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]

end Levels

/-! ### Sums of markers and levels -/

section Sums

variable {h d R : ℕ}

/-- The marker term of the `P` columns: the marker of `P_μ` is `200 R + E + |μ| / 2`
(`columnMarker`). -/
theorem sum_sub_columnMarker_inl (energy r : ℝ) :
    ∑ μ : Request h d, (r - columnMarker (h := h) (d := d) R energy (.inl μ)) =
      Fintype.card (Request h d) * (r - (200 * R + energy)) -
        (∑ μ : Request h d, (μ.degree : ℝ)) / 2 := by
  have hμ : ∀ μ : Request h d, r - columnMarker (h := h) (d := d) R energy (.inl μ) =
      (r - (200 * R + energy)) - (μ.degree : ℝ) / 2 := fun μ => by
    simp only [columnMarker]
    ring
  rw [Finset.sum_congr rfl fun μ _ => hμ μ, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.sum_div]

/-- The marker term of the `D` columns: the marker of `D (μ, ν)` is `200 R + E + 200 |ν|`
(`columnMarker`). -/
theorem sum_sub_columnMarker_inr (energy r : ℝ) :
    ∑ z : Coeff h d R, (r - columnMarker R energy (.inr z)) =
      Fintype.card (Request h d) * (Fintype.card (Request h (R - 1)) * (r - (200 * R + energy)) -
        200 * ∑ ν : Request h (R - 1), (ν.degree : ℝ)) := by
  have hz : ∀ z : Coeff h d R, r - columnMarker R energy (.inr z) =
      (r - (200 * R + energy)) - 200 * (z.2.degree : ℝ) := fun z => by
    simp only [columnMarker]
    ring
  rw [Finset.sum_congr rfl fun z _ => hz z, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]

/-- The diagonal coefficient kernel of Lemma 14.3 in closed form. -/
theorem HodgeData.coefficientKernel_eq (r energy η : ℝ) :
    HodgeData.coefficientKernel h d R r energy η = Fintype.card (Request h d) *
      (Fintype.card (Request h (R - 1)) * (2 * (r - (200 * R + energy)) + 2 * ((1 - η) * R)) -
        398 * ∑ ν : Request h (R - 1), (ν.degree : ℝ)) := by
  unfold HodgeData.coefficientKernel
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  have hν : ∀ ν : Request h (R - 1),
      2 * (r - (200 * R + energy + 200 * ν.degree)) + 2 * ((ν.degree : ℝ) + (1 - η) * R) =
        (2 * (r - (200 * R + energy)) + 2 * ((1 - η) * R)) - 398 * (ν.degree : ℝ) :=
    fun ν => by ring
  rw [Finset.sum_congr rfl fun ν _ => hν ν, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

/-- The length of the split output in closed form. -/
theorem HodgeData.outputLength_eq {S : MarkedWires.Shape} {H : Ranks.Hodge h d R}
    (A : HodgeData S H) (r : ℝ) :
    A.outputLength r = 2 * Fintype.card S.output.α * r -
      398 * ∑ o, ((A.outputColumns o).val.degree : ℝ) := by
  unfold HodgeData.outputLength
  have ho : ∀ o : S.output.α,
      2 * (r - 200 * ((A.outputColumns o).val.degree : ℝ)) +
        2 * ((A.outputColumns o).val.degree : ℝ) =
        2 * r - 398 * ((A.outputColumns o).val.degree : ℝ) := fun o => by ring
  rw [Finset.sum_congr rfl fun o _ => ho o, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  ring

/-- The constant column has degree `0`. -/
theorem degree_origin : (DigitBlocks.origin h d).degree = 0 := by
  simp [Request.degree, DigitBlocks.origin]

/-- A sum over the requests other than the origin. -/
theorem sum_nonOrigin (φ : Request h d → ℝ) :
    ∑ μ : NonOrigin h d, φ μ.val = ∑ μ, φ μ - φ (DigitBlocks.origin h d) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_subtype (Finset.univ.erase (DigitBlocks.origin h d))
    (fun μ => by simp) φ, Finset.sum_erase_add _ _ (Finset.mem_univ _)]

/-- There is one request fewer off the origin. -/
theorem card_nonOrigin :
    (Fintype.card (NonOrigin h d) : ℝ) = Fintype.card (Request h d) - 1 := by
  have h1 := sum_nonOrigin (h := h) (d := d) fun _ => (1 : ℝ)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  exact h1

/-- The marker term of the `P` columns off the origin, kept by the arc row `G`. The constant
column has marker `200 R + E`. -/
theorem sum_sub_columnMarker_nonOrigin (energy r : ℝ) :
    ∑ μ : NonOrigin h d, (r - columnMarker (h := h) (d := d) R energy (.inl μ.val)) =
      (Fintype.card (Request h d) - 1) * (r - (200 * R + energy)) -
        (∑ μ : Request h d, (μ.degree : ℝ)) / 2 := by
  rw [sum_nonOrigin (fun μ => r - columnMarker (h := h) (d := d) R energy (.inl μ)),
    sum_sub_columnMarker_inl]
  simp only [columnMarker, degree_origin, Nat.cast_zero, zero_div, add_zero]
  ring

/-- A sum over the scalar list, block by block: `C`, `X`, `N` and the output `O`. -/
theorem sum_shared {S : MarkedWires.Shape} (φ : S.shared.α → ℝ) :
    ∑ t, φ t = φ (Sum.inl ()) + ∑ i, φ (Sum.inr (Sum.inl i)) +
      ∑ i, φ (Sum.inr (Sum.inr (Sum.inl i))) + ∑ o, φ (Sum.inr (Sum.inr (Sum.inr o))) := by
  refine (Fintype.sum_sum_type (α₁ := Unit) (α₂ := S.inputs.α ⊕ S.inputs.α ⊕ S.output.α)
    φ).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [PUnit.default_eq_unit]
  ring

end Sums

/-! ### Charts and tapes -/

section Charts

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d}

/-- The kernel tape fits as the flag does: the presented kernel coordinates are independent. -/
theorem Presentation.kernel_fits (e : Presentation c L R) {F : Tape ℂ (ListIndex S)} {n : ℕ}
    (hF : Fits n F) : Fits n (e.kernel F) where
  anti _ _ hst := Submodule.comap_mono (hF.anti hst)
  lo := by
    change (F _).comap _ = ⊤
    rw [hF.lo, Submodule.comap_top]
  hi := by
    change (F _).comap _ = ⊥
    rw [hF.hi, Submodule.comap_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h0 : (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0 =
        (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ 0 := by
      rw [centralMatrix_mulVec, Matrix.mulVec_zero]
      exact hz
    funext l
    exact congrFun (centralMatrix_injective e h0) (.inl l)

/-- A selection of coordinates is injective on complex vectors. -/
theorem select_mulVec_injective {T D : Type} [DecidableEq T] [Fintype D] {σ : D → T}
    (hσ : Function.Injective σ) :
    Function.Injective ((select σ).map (Int.cast : ℤ → ℂ)).mulVec := fun x y hxy =>
  mv_select_injective hσ (by rwa [mulVec_intCast, mulVec_intCast] at hxy)

/-- The coefficients `D` lie in every row space that is not scalar. -/
theorem mk_D_mem_rowSpace {mode : Preliminary} (hmode : mode ≠ .scalar)
    (keepI keepC keepX keepN : Bool) (D : Coeff h d R → ℂ) :
    Param.mk 0 D 0 0 0 0 0 ∈ rowSpace (S := S) mode keepI keepC keepX keepN := by
  refine ⟨⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩
  cases mode
  · trivial
  · exact ⟨0, by rw [Param.P_mk, Pi.single_zero]⟩
  · rfl
  · exact absurd rfl hmode

/-- The coefficients `D` lie in the parameters of the arc row `G`. -/
theorem mk_D_mem_arcSpace (D : Coeff h d R → ℂ) :
    Param.mk 0 D 0 0 0 0 0 ∈ arcSpace (S := S) (h := h) (d := d) (R := R) :=
  ⟨rfl, rfl, (neg_zero (G := S.inputs.α → ℂ)).symm, rfl⟩

variable (e : Presentation c L R) (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)

/-- The range of the chart `top` as a row space: every presented vector, all parameters
free. -/
theorem top_rowRange (y : ListIndex S → ℂ) :
    (∃ x, (presentMatrix e (shift σ * select (id : Source L h d R → Source L h d R))
      (select id) (select (id : S.shared.α → S.shared.α))).map (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔
      ∃ z, ∃ q ∈ (⊤ : Submodule ℂ (Param S h d R → ℂ)),
        y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q := by
  rw [top_range]
  simp_rw [centralMatrix_mulVec]
  constructor
  · rintro ⟨z, P, D, I, C, X, N, O, rfl⟩
    exact ⟨z, Param.mk P D I C X N O, Submodule.mem_top, rfl⟩
  · rintro ⟨z, q, -, rfl⟩
    exact ⟨z, _, _, _, _, _, _, _, rfl⟩

end Charts

/-! ### Presented rows -/

section RowTape

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} {E : Extension b} {f : Display S} {energy : ℝ}
  {m : L.α → ℝ}

variable (e : Presentation c L R) (g : CentralFlags e E f energy m)

include g in
/-- The active parameter dimensions of a presented row, summed over the orders `1, …, N`:
index `R` on the parameters other than `D`, and index `|ν|` on the coefficient `D (μ, ν)`. -/
theorem sum_activeCount (hanti : Antitone f.active) {Sq : Submodule ℂ (Param S h d R → ℂ)}
    (hD : ∀ D : Coeff h d R → ℂ, Param.mk 0 D 0 0 0 0 0 ∈ Sq) {N : ℕ} (hN : R ≤ N) :
    ∑ t ∈ Finset.Icc 1 (N : ℤ), (activeCount E Sq t : ℝ) =
      R * ((finrank ℂ Sq : ℝ) - Fintype.card (Request h d) * Fintype.card (Request h (R - 1))) +
        Fintype.card (Request h d) * ∑ ν : Request h (R - 1), (ν.degree : ℝ) := by
  have hpt : ∀ t ∈ Finset.Icc 1 (N : ℤ), (activeCount E Sq t : ℝ) =
      ((Finset.univ.filter fun _ : Unit => t ≤ (R : ℤ)).card : ℝ) *
        ((finrank ℂ Sq : ℝ) - Fintype.card (Request h d) * Fintype.card (Request h (R - 1))) +
      Fintype.card (Request h d) *
        ((Finset.univ.filter fun ν : Request h (R - 1) => t ≤ (ν.degree : ℤ)).card : ℝ) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    by_cases htR : t ≤ R
    · have h' := congrArg (Nat.cast : ℕ → ℝ) (activeCount_step e g hanti hD ⟨by omega, htR⟩)
      push_cast at h'
      rw [Finset.filter_true_of_mem fun _ _ => htR, Finset.card_univ, Fintype.card_unit,
        Nat.cast_one]
      linear_combination h'
    · rw [activeCount_high E Sq (by omega), Finset.filter_false_of_mem fun _ _ => htR,
        Finset.filter_false_of_mem fun ν _ => by have := ν.degree_le; omega]
      simp
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_card_levels_real (fun _ : Unit => R) (fun _ => hN),
    sum_card_levels_real (fun ν : Request h (R - 1) => ν.degree)
      (fun ν => by have := ν.degree_le; omega)]
  simp

include g in
/-- The marker term of a presented chart: the source markers, `200 R + E` on the equation
columns, and the paper's markers on the scalar columns. -/
theorem sum_presentMarker {Ds DI Dh : Type} [Fintype Ds] [Fintype DI] [Fintype Dh]
    (τ : Ds → Source L h d R) (ιI : DI → S.equations.α) (ιh : Dh → S.shared.α) (r : ℝ) :
    ∑ j, (r - presentMarker m energy f.marker τ ιI ιh j) =
      ∑ s, (r - sourceMarker m energy (τ s)) + Fintype.card DI * (r - (200 * R + energy)) +
        ∑ t, (r - scalarMarker A energy (ιh t)) := by
  rw [g.presentMarker_eq τ ιI ιh, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

variable {Sq : Submodule ℂ (Param S h d R → ℂ)} (hout : ∀ q ∈ Sq, Param.output q = 0)
  (hD : ∀ D : Coeff h d R → ℂ, Param.mk 0 D 0 0 0 0 0 ∈ Sq)
  {PZ : Matrix (ListIndex S) (ListIndex S) ℂ}
  (hPF : ∀ t, ∀ y ∈ f.active t, PZ *ᵥ y ∈ f.active t)
  (hPfix : ∀ z, PZ *ᵥ ((centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) =
    (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0)
  (hPrange : ∀ y, ∃ z, PZ *ᵥ y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0)
  {D : Type} [Fintype D] {G : Matrix (ListIndex S) D ℂ} (hG : Function.Injective G.mulVec)
  (hrange : ∀ y, (∃ x, G *ᵥ x = y) ↔
    ∃ z, ∃ q ∈ Sq, y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q)

include g hout hD hPF hPfix hPrange hG hrange in
/-- The length of a presented zero-output row from its levels, given the sum `Dsum` of the
dormant parameter dimensions. -/
theorem gross_rowTape_eq {na nd : ℕ} (hFa : Fits na f.active) (hFd : Fits nd f.dormant)
    {Dsum : ℝ} (hDsum : ∀ n : ℕ, R + max d (R - 1) ≤ n →
      ∑ t ∈ Finset.Icc 1 (n : ℤ), (finrank ℂ (dormantSpace E Sq t) : ℝ) = Dsum)
    (w : D → ℝ) (r η : ℝ) :
    RankTests.gross w (rowTape e E PZ G f.active Sq) (pull G f.dormant) r η =
      e.rawLength f m r η + 2 * (∑ j, (r - w j) - ∑ l, (r - m l)) +
      2 * (η * (R * ((finrank ℂ Sq : ℝ) -
          Fintype.card (Request h d) * Fintype.card (Request h (R - 1))) +
          Fintype.card (Request h d) * ∑ ν : Request h (R - 1), (ν.degree : ℝ)) +
        (1 - η) * Dsum) := by
  have hmax : max d (R - 1) ≤ d + R := max_le (by omega) (by omega)
  have hFa' := hFa.mono (N' := na + nd + R + (d + R)) (by omega)
  have hFd' := hFd.mono (N' := na + nd + R + (d + R)) (by omega)
  have hR : R ≤ na + nd + R + (d + R) := by omega
  rw [gross_eq_add_of_finrank w m r η
    (rowTape_fits e g hFa.anti hPF hPfix hPrange hG hrange hFa' hR) (hFd'.preimage hG)
    (e.kernel_fits hFa') (e.kernel_fits hFd') (activeCount E Sq)
    (fun t => finrank ℂ (dormantSpace E Sq t)) (finrank ℂ Sq) (card_of_chart e hG hrange)
    (finrank_rowTape e g hFa.anti hout hPF hPfix hPrange hG hrange)
    (fun t ht => activeCount_nonpos E Sq ht) (finrank_pull_dormant e g hG hrange)
    (fun t ht => by
      show finrank ℂ (dormantSpace E Sq t) = _
      rw [dormantSpace_of_nonpos E hout ht]),
    sum_activeCount e g hFa.anti hD hR, hDsum _ (by omega)]
  rfl

end RowTape

/-! ### The rows `PI`, `I`, `P_c` and `P_c C` -/

section Presented

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} {E : Extension b} {f : Display S} {energy : ℝ}
  {m : L.α → ℝ}

variable (e : Presentation c L R) (g : CentralFlags e E f energy m)
  {PZ : Matrix (ListIndex S) (ListIndex S) ℂ}
  (hPF : ∀ t, ∀ y ∈ f.active t, PZ *ᵥ y ∈ f.active t)
  (hPfix : ∀ z, PZ *ᵥ ((centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) =
    (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0)
  (hPrange : ∀ y, ∃ z, PZ *ᵥ y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0)
  (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)
  {na nd : ℕ} (hFa : Fits na f.active) (hFd : Fits nd f.dormant)

include g hPF hPfix hPrange hFa hFd in
/-- **Lemma 17.1, row `PI`** (`lem:table`, trrank 276). The gross length of the chart `PI`
(`startChart`), on the tape before the jets of the parameters `(P, D, I)`, is the length
`B₀ + J + L_I` of the table. A lower row: the equality gives `raw ≤ gross`. -/
theorem gross_start_eq_raw (r η : ℝ) :
    RankTests.gross (presentMarker m energy f.marker id id Empty.elim)
      (rowTape e E PZ ((presentMatrix e (shift σ * select (id : Source L h d R → Source L h d R))
        (select id) (select Empty.elim)).map (Int.cast : ℤ → ℂ)) f.active
        (rowSpace .full true false false false))
      (pull ((presentMatrix e (shift σ * select (id : Source L h d R → Source L h d R))
        (select id) (select Empty.elim)).map (Int.cast : ℤ → ℂ)) f.dormant) r η =
      Construction.raw H .PI (f.lengths r η) := by
  obtain ⟨heta, hl⟩ := g.lengths r η
  have hSq : (finrank ℂ (rowSpace (S := S) (h := h) (d := d) (R := R)
      .full true false false false) : ℝ) = Fintype.card (Request h d) +
        Fintype.card (Request h d) * Fintype.card (Request h (R - 1)) +
        Fintype.card S.equations.α := by
    have hc := congrArg (Nat.cast : ℕ → ℝ) (card_of_chart e (start_injective e σ)
      (start_rowRange e σ))
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_empty, Nat.cast_add,
      Nat.cast_mul, Nat.cast_zero] at hc
    linarith
  rw [gross_rowTape_eq e g (fun q hq => rowSpace_output hq) (mk_D_mem_rowSpace (by nofun) _ _ _ _)
      hPF hPfix hPrange (start_injective e σ) (start_rowRange e σ) hFa hFd
      (fun n hn => sum_dormant_start E hn), sum_presentMarker e g, hSq]
  have hraw : Construction.raw H .PI (f.lengths r η) = (f.lengths r η) .base +
      ((Request.count h d : ℝ) * (f.lengths r η) .scalar - (Request.weight h d : ℝ) +
        2 * (1 - (f.lengths r η) .eta) * ∑ ν, (H.p ν : ℝ)) + (f.lengths r η) .eqs := rfl
  rw [hraw, hl.base, hl.equations, hl.scalar, heta, HodgeData.coefficientKernel_eq]
  simp only [Fintype.sum_sum_type, id_eq, sourceMarker, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_eq_empty, Finset.sum_empty, sum_sub_columnMarker_inr, sum_sub_columnMarker_inl,
    Request.count, Request.weight, HodgeData.scalarLength]
  push_cast [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

include g hPF hPfix hPrange hFa hFd in
/-- **Lemma 17.1, row `I`** (`lem:table`, trrank 277). The gross length of the chart `I`
(`lastChart`), on the tape before the jets of the parameters `(D, I)`, is the length
`B₀ + L_I` of the table. An upper row: the equality gives `gross ≤ raw`. -/
theorem gross_last_eq_raw (r η : ℝ) :
    RankTests.gross (presentMarker m energy f.marker lastLabels id Empty.elim)
      (rowTape e E PZ ((presentMatrix e
        (shift σ * select (lastLabels (L := L) (h := h) (d := d) (R := R))) (select id)
        (select Empty.elim)).map (Int.cast : ℤ → ℂ)) f.active
        (rowSpace .zero true false false false))
      (pull ((presentMatrix e
        (shift σ * select (lastLabels (L := L) (h := h) (d := d) (R := R))) (select id)
        (select Empty.elim)).map (Int.cast : ℤ → ℂ)) f.dormant) r η =
      Construction.raw H .equations (f.lengths r η) := by
  obtain ⟨heta, hl⟩ := g.lengths r η
  have hSq : (finrank ℂ (rowSpace (S := S) (h := h) (d := d) (R := R)
      .zero true false false false) : ℝ) =
        Fintype.card (Request h d) * Fintype.card (Request h (R - 1)) +
        Fintype.card S.equations.α := by
    have hc := congrArg (Nat.cast : ℕ → ℝ) (card_of_chart e (last_injective e σ)
      (last_rowRange e σ))
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_empty, Nat.cast_add,
      Nat.cast_mul, Nat.cast_zero] at hc
    linarith
  rw [gross_rowTape_eq e g (fun q hq => rowSpace_output hq) (mk_D_mem_rowSpace (by nofun) _ _ _ _)
      hPF hPfix hPrange (last_injective e σ) (last_rowRange e σ) hFa hFd
      (fun n hn => sum_dormant_last E (le_trans (Nat.add_le_add_left (le_max_right _ _) _) hn)),
    sum_presentMarker e g, hSq]
  have hraw : Construction.raw H .equations (f.lengths r η) =
      (f.lengths r η) .base + (f.lengths r η) .eqs := rfl
  rw [hraw, hl.base, hl.equations, hl.scalar, heta, HodgeData.coefficientKernel_eq]
  simp only [Fintype.sum_sum_type, lastLabels, sourceMarker, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_eq_empty, Finset.sum_empty, sum_sub_columnMarker_inr, HodgeData.scalarLength]
  push_cast [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

include g hPF hPfix hPrange hFa hFd in
/-- **Lemma 17.1, row `P_c`** (`lem:table`, trrank 278). The gross length of the chart `P_c`
(`pcChart`), on the tape before the jets of the constant line of `P` and of `D`, is the length
`B₀ + L` of the table. The constant column has marker `200 R + E` and both indices `R`
(trrank 301–304). An upper row. -/
theorem gross_pc_eq_raw (r η : ℝ) :
    RankTests.gross (presentMarker m energy f.marker pcLabels Empty.elim Empty.elim)
      (rowTape e E PZ ((presentMatrix e
        (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
        (select (Empty.elim : Empty → S.equations.α))
        (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ)) f.active
        (rowSpace .constant false false false false))
      (pull ((presentMatrix e
        (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
        (select (Empty.elim : Empty → S.equations.α))
        (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ)) f.dormant) r η =
      Construction.raw H .pc (f.lengths r η) := by
  obtain ⟨heta, hl⟩ := g.lengths r η
  have hSq : (finrank ℂ (rowSpace (S := S) (h := h) (d := d) (R := R)
      .constant false false false false) : ℝ) =
        1 + Fintype.card (Request h d) * Fintype.card (Request h (R - 1)) := by
    have hc := congrArg (Nat.cast : ℕ → ℝ) (card_of_chart e (pc_injective e σ)
      (pc_rowRange e σ))
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_empty, Fintype.card_unit,
      Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one] at hc
    linarith
  rw [gross_rowTape_eq e g (fun q hq => rowSpace_output hq) (mk_D_mem_rowSpace (by nofun) _ _ _ _)
      hPF hPfix hPrange (pc_injective e σ) (pc_rowRange e σ) hFa hFd
      (fun n hn => sum_dormant_pc E (le_trans (Nat.add_le_add_left (le_max_right _ _) _) hn)),
    sum_presentMarker e g, hSq]
  have hraw : Construction.raw H .pc (f.lengths r η) =
      (f.lengths r η) .base + (f.lengths r η) .scalar := rfl
  rw [hraw, hl.base, hl.scalar, heta, HodgeData.coefficientKernel_eq]
  simp only [Fintype.sum_sum_type, pcLabels, sourceMarker, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_eq_empty, Finset.sum_empty, sum_sub_columnMarker_inr, HodgeData.scalarLength,
    Fintype.sum_unique, Fintype.card_empty]
  simp only [columnMarker, degree_origin]
  push_cast [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

include g hPF hPfix hPrange hFa hFd in
/-- **Lemma 17.1, row `P_c C`** (`lem:table`, trrank 279). The gross length of the chart
`P_c C` (`pcCChart`), on the tape before the jets of the constant line of `P`, of `D` and of
`C`, is the length `B₀ + 2 L` of the table. A lower row. -/
theorem gross_pcC_eq_raw (r η : ℝ) :
    RankTests.gross (presentMarker m energy f.marker pcLabels Empty.elim cLabels)
      (rowTape e E PZ ((presentMatrix e
        (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
        (select (Empty.elim : Empty → S.equations.α))
        (select (cLabels (S := S)))).map (Int.cast : ℤ → ℂ)) f.active
        (rowSpace .constant false true false false))
      (pull ((presentMatrix e
        (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
        (select (Empty.elim : Empty → S.equations.α))
        (select (cLabels (S := S)))).map (Int.cast : ℤ → ℂ)) f.dormant) r η =
      Construction.raw H .pcC (f.lengths r η) := by
  obtain ⟨heta, hl⟩ := g.lengths r η
  have hSq : (finrank ℂ (rowSpace (S := S) (h := h) (d := d) (R := R)
      .constant false true false false) : ℝ) =
        2 + Fintype.card (Request h d) * Fintype.card (Request h (R - 1)) := by
    have hc := congrArg (Nat.cast : ℕ → ℝ) (card_of_chart e (pcC_injective e σ)
      (pcC_rowRange e σ))
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_empty, Fintype.card_unit,
      Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one] at hc
    linarith
  rw [gross_rowTape_eq e g (fun q hq => rowSpace_output hq) (mk_D_mem_rowSpace (by nofun) _ _ _ _)
      hPF hPfix hPrange (pcC_injective e σ) (pcC_rowRange e σ) hFa hFd
      (fun n hn => sum_dormant_pcC E (le_trans (Nat.add_le_add_left (le_max_right _ _) _) hn)),
    sum_presentMarker e g, hSq]
  have hraw : Construction.raw H .pcC (f.lengths r η) =
      (f.lengths r η) .base + 2 * (f.lengths r η) .scalar := rfl
  rw [hraw, hl.base, hl.scalar, heta, HodgeData.coefficientKernel_eq]
  simp only [Fintype.sum_sum_type, pcLabels, cLabels, sourceMarker, scalarMarker, Sum.elim_inl,
    Sum.elim_inr, sum_sub_columnMarker_inr, HodgeData.scalarLength, Fintype.sum_unique,
    Fintype.card_empty]
  simp only [columnMarker, degree_origin]
  push_cast [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

include g hFa hFd in
/-- **Lemma 17.1, row `top`** (`lem:table`, trrank 280). The gross length of the chart `top`
(`topChart`), on the pullback of the active flag (the rank column is `0`), is the length
`B₀ + J + L_I + 2 L_X + L + L_O` of the table. An upper row. -/
theorem gross_top_eq_raw (r η : ℝ) :
    RankTests.gross (presentMarker m energy f.marker id id id)
      (pull ((presentMatrix e (shift σ * select (id : Source L h d R → Source L h d R))
        (select id) (select (id : S.shared.α → S.shared.α))).map (Int.cast : ℤ → ℂ)) f.active)
      (pull ((presentMatrix e (shift σ * select (id : Source L h d R → Source L h d R))
        (select id) (select (id : S.shared.α → S.shared.α))).map (Int.cast : ℤ → ℂ))
        f.dormant) r η =
      Construction.raw H .top (f.lengths r η) := by
  obtain ⟨heta, hl⟩ := g.lengths r η
  have hG := top_injective e σ
  have hrange := top_rowRange e σ
  have hcard := card_of_chart e hG hrange
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hcard
  have hlev : ∀ k, activeLevel A k ≤ na + nd + 2 * R + d ∧
      dormantLevel A k ≤ na + nd + 2 * R + d := by
    rintro (μ | z | i | u | i | i | o) <;>
      simp only [activeLevel, dormantLevel, Param.level, Sum.elim_inl, Sum.elim_inr]
    · have := hodge_p_le (H := H) μ
      omega
    · have := z.2.degree_le
      omega
    · omega
    · omega
    · omega
    · omega
    · have := (A.outputColumns o).property
      omega
  have hFa' := hFa.mono (N' := na + nd + 2 * R + d) (by omega)
  have hFd' := hFd.mono (N' := na + nd + 2 * R + d) (by omega)
  rw [gross_eq_add_of_finrank (presentMarker m energy f.marker id id id) m r η
    (hFa'.preimage hG) (hFd'.preimage hG) (e.kernel_fits hFa') (e.kernel_fits hFd')
    (fun t => (Finset.univ.filter fun k : Param S h d R => t ≤ (activeLevel A k : ℤ)).card)
    (fun t => (Finset.univ.filter fun k : Param S h d R => t ≤ (dormantLevel A k : ℤ)).card)
    (Fintype.card (Param S h d R)) hcard (finrank_top_active e hG hrange g)
    (fun t ht => by
      rw [Finset.filter_true_of_mem fun k _ => le_trans ht (Int.natCast_nonneg _),
        Finset.card_univ])
    (finrank_top_dormant e hG hrange g)
    (fun t ht => by
      rw [Finset.filter_true_of_mem fun k _ => le_trans ht (Int.natCast_nonneg _),
        Finset.card_univ]),
    sum_card_levels_real (activeLevel A) fun k => (hlev k).1,
    sum_card_levels_real (dormantLevel A) fun k => (hlev k).2,
    sum_presentMarker e g, sum_shared,
    show RankTests.gross m (e.kernel f.active) (e.kernel f.dormant) r η = e.rawLength f m r η
      from rfl]
  have hraw : Construction.raw H .top (f.lengths r η) = (f.lengths r η) .base +
      ((Request.count h d : ℝ) * (f.lengths r η) .scalar - (Request.weight h d : ℝ) +
        2 * (1 - (f.lengths r η) .eta) * ∑ ν, (H.p ν : ℝ)) + (f.lengths r η) .eqs +
      2 * (f.lengths r η) .inputs + (f.lengths r η) .scalar + (f.lengths r η) .output := rfl
  rw [hraw, hl.base, hl.equations, hl.inputs, hl.output, hl.scalar, heta,
    HodgeData.coefficientKernel_eq, HodgeData.outputLength_eq]
  dsimp only [id]
  simp only [Fintype.sum_sum_type, sourceMarker, scalarMarker, activeLevel, dormantLevel,
    Param.level, Sum.elim_inl, Sum.elim_inr, sum_sub_columnMarker_inr, sum_sub_columnMarker_inl,
    Request.count, Request.weight, HodgeData.scalarLength, Fintype.sum_unique]
  simp only [Fintype.sum_prod_type]
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

end Presented

/-! ### The arc row `G` -/

section Arc

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {b : Location A true} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}

variable (e : Presentation c L R) (g : CentralFlags e E f energy m)
  {PZ : Matrix (ListIndex S) (ListIndex S) ℂ}
  (hPF : ∀ t, ∀ y ∈ f.active t, PZ *ᵥ y ∈ f.active t)
  (hPfix : ∀ z, PZ *ᵥ ((centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) =
    (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0)
  (hPrange : ∀ y, ∃ z, PZ *ᵥ y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0)
  (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)
  {na nd : ℕ} (hFa : Fits na f.active) (hFd : Fits nd f.dormant)

include g hPF hPfix hPrange hFa hFd in
/-- **Lemma 17.1, arc row `G`** (`lem:table`, trrank 281). On the arc, the gross length of the
chart `G` (`phChart`), on the tape before the jets of `P` off the origin, `D`, `I` and
`N = -X`, is the length `B₀ + J - L - e_d + L_I + L_X` of the table
(`Ranks.Costs.hyperplane`). The hyperplane `P(0) = 0` loses the constant column, of marker
`200 R + E` and indices `R` and `R + e_d`; the columns identified by `N = -X` count once, with
the marker of `X` (trrank 296–301). A lower row. -/
theorem gross_ph_eq_raw (r η : ℝ) :
    RankTests.gross (presentMarker m energy f.marker phLabels id
        (fun k => Sum.inr (Sum.inl k) : S.inputs.α → S.shared.α))
      (rowTape e E PZ ((presentMatrix e
        (shift σ * select (phLabels (L := L) (h := h) (d := d) (R := R))) (select id)
        oppositeMatrix).map (Int.cast : ℤ → ℂ)) f.active arcSpace)
      (pull ((presentMatrix e
        (shift σ * select (phLabels (L := L) (h := h) (d := d) (R := R))) (select id)
        oppositeMatrix).map (Int.cast : ℤ → ℂ)) f.dormant) r η =
      Construction.raw H .G (f.lengths r η) := by
  obtain ⟨heta, hl⟩ := g.lengths r η
  have hSq : (finrank ℂ (arcSpace (S := S) (h := h) (d := d) (R := R)) : ℝ) =
      (Fintype.card (Request h d) - 1) +
        Fintype.card (Request h d) * Fintype.card (Request h (R - 1)) +
        Fintype.card S.equations.α + Fintype.card S.inputs.α := by
    have hc := congrArg (Nat.cast : ℕ → ℝ) (card_of_chart e (ph_injective e σ)
      (ph_rowRange e σ))
    simp only [Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul] at hc
    rw [card_nonOrigin] at hc
    linarith
  -- The markers of the `x` columns are elaborated in the unfolded scalar list, so `rw` cannot
  -- see the marker sum; `hm` evaluates it by unification instead.
  have hm : ∑ j, (r - presentMarker m energy f.marker
      (phLabels (L := L) (h := h) (d := d) (R := R)) id
      (fun k => Sum.inr (Sum.inl k) : S.inputs.α → S.shared.α) j) =
      ∑ l, (r - m l) + ((Fintype.card (Request h d) - 1) * (r - (200 * R + energy)) -
        (∑ μ : Request h d, (μ.degree : ℝ)) / 2) +
      Fintype.card (Request h d) * (Fintype.card (Request h (R - 1)) * (r - (200 * R + energy)) -
        200 * ∑ ν : Request h (R - 1), (ν.degree : ℝ)) +
      Fintype.card S.equations.α * (r - (200 * R + energy)) +
      Fintype.card S.inputs.α * (r - (200 * R + energy)) := by
    refine (sum_presentMarker e g _ _ _ r).trans ?_
    simp only [Fintype.sum_sum_type, phLabels, sourceMarker, scalarMarker, Sum.elim_inl,
      Sum.elim_inr, sum_sub_columnMarker_inr, sum_sub_columnMarker_nonOrigin, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  rw [gross_rowTape_eq e g (Sq := arcSpace) (fun _ hq => hq.2.2.2) mk_D_mem_arcSpace
      hPF hPfix hPrange (ph_injective e σ) (ph_rowRange e σ) hFa hFd
      (fun n hn => eq_sub_of_add_eq (sum_dormant_ph E hn)), hm, hSq]
  have hraw : Construction.raw H .G (f.lengths r η) = (f.lengths r η) .base +
      ((Request.count h d : ℝ) * (f.lengths r η) .scalar - (Request.weight h d : ℝ) +
        2 * (1 - (f.lengths r η) .eta) * ∑ ν, (H.p ν : ℝ) -
        ((f.lengths r η) .scalar + 2 * (1 - (f.lengths r η) .eta) * H.omitted)) +
      (f.lengths r η) .eqs + (f.lengths r η) .inputs := rfl
  rw [hraw, hl.base, hl.equations, hl.inputs, hl.scalar, heta, HodgeData.coefficientKernel_eq]
  simp only [Request.count, Request.weight, HodgeData.scalarLength]
  push_cast [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Arc

/-! ### The scalar rows `CX`, `C`, `CXO` and `CN` -/

section Scalar

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} {E : Extension b} {f : Display S} {energy : ℝ}
  {m : L.α → ℝ}

variable (e : Presentation c L R) (g : CentralFlags e E f energy m)
  {na nd : ℕ} (hFa : Fits na f.active) (hFd : Fits nd f.dormant)

include g hFa hFd in
/-- **Lemma 17.1, row `CX`** (`lem:table`, trrank 282). On the scalar list the gross length of
the chart `CX` (`cxChart`) is `L + L_X`: each column has marker `200 R + E` and both indices
`R`. An upper row. -/
theorem gross_cx_eq_raw (r η : ℝ) :
    RankTests.gross ((f.marker ∘ Sum.inr) ∘ cxLabels)
      (scalarTape R ((select (cxLabels (S := S))).map (Int.cast : ℤ → ℂ)) f.active)
      (pull ((select (cxLabels (S := S))).map (Int.cast : ℤ → ℂ))
        (pull (matInr S.extra.α S.shared.α ℂ) f.dormant)) r η =
      Construction.raw H .CX (f.lengths r η) := by
  obtain ⟨-, hl⟩ := g.lengths r η
  have hG := select_mulVec_injective (cxLabels_injective (S := S))
  have hFa' := (hFa.mono (N' := na + nd + R) (by omega)).preimage
    (minj_matInr (n := S.extra.α) (m := S.shared.α) (R := ℂ))
  have hFd' := (hFd.mono (N' := na + nd + R) (by omega)).preimage
    (minj_matInr (n := S.extra.α) (m := S.shared.α) (R := ℂ))
  rw [gross_eq_sum_levels
    (scalarTape_fits e g (fun _ hq => rowSpace_scalar hq) hG (cx_rowRange e) hFa' (by omega))
    (hFd'.preimage hG) (fun _ => R) (fun _ => R) (fun _ => by omega) (fun _ => by omega)
    (finrank_scalarTape e g (fun _ hq => rowSpace_scalar hq) hG (cx_rowRange e))
    (finrank_scalar_dormant e g (fun _ hq => rowSpace_scalar hq) hG (cx_rowRange e))]
  have hraw : Construction.raw H .CX (f.lengths r η) =
      (f.lengths r η) .scalar + (f.lengths r η) .inputs := rfl
  have hw : (f.marker ∘ Sum.inr) ∘ cxLabels (S := S) = fun _ => 200 * (R : ℝ) + energy := by
    funext k
    rcases k with u | i <;> exact g.marker_shared _
  rw [hraw, hl.inputs, hl.scalar, hw]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_unit,
    nsmul_eq_mul, HodgeData.scalarLength]
  push_cast
  ring

include g hFa hFd in
/-- **Lemma 17.1, row `C`** (`lem:table`, trrank 283). On the scalar list the gross length of
the chart `C` (`cChart`) is `L`. An upper row. -/
theorem gross_c_eq_raw (r η : ℝ) :
    RankTests.gross ((f.marker ∘ Sum.inr) ∘ cLabels)
      (scalarTape R ((select (cLabels (S := S))).map (Int.cast : ℤ → ℂ)) f.active)
      (pull ((select (cLabels (S := S))).map (Int.cast : ℤ → ℂ))
        (pull (matInr S.extra.α S.shared.α ℂ) f.dormant)) r η =
      Construction.raw H .C (f.lengths r η) := by
  obtain ⟨-, hl⟩ := g.lengths r η
  have hG := select_mulVec_injective (cLabels_injective (S := S))
  have hFa' := (hFa.mono (N' := na + nd + R) (by omega)).preimage
    (minj_matInr (n := S.extra.α) (m := S.shared.α) (R := ℂ))
  have hFd' := (hFd.mono (N' := na + nd + R) (by omega)).preimage
    (minj_matInr (n := S.extra.α) (m := S.shared.α) (R := ℂ))
  rw [gross_eq_sum_levels
    (scalarTape_fits e g (fun _ hq => rowSpace_scalar hq) hG (c_rowRange e) hFa' (by omega))
    (hFd'.preimage hG) (fun _ => R) (fun _ => R) (fun _ => by omega) (fun _ => by omega)
    (finrank_scalarTape e g (fun _ hq => rowSpace_scalar hq) hG (c_rowRange e))
    (finrank_scalar_dormant e g (fun _ hq => rowSpace_scalar hq) hG (c_rowRange e))]
  have hraw : Construction.raw H .C (f.lengths r η) = (f.lengths r η) .scalar := rfl
  have hw : (f.marker ∘ Sum.inr) ∘ cLabels (S := S) = fun _ => 200 * (R : ℝ) + energy :=
    funext fun _ => g.marker_shared _
  rw [hraw, hl.scalar, hw]
  simp only [Fintype.sum_unique, HodgeData.scalarLength]
  ring

include g hFa hFd in
/-- **Lemma 17.1, row `CXO`** (`lem:table`, trrank 284). On the scalar list the gross length of
the chart `CXO` (`cxoChart`), on the pullback of the active flag (the rank column is `0`), is
`L + L_X + L_O`: an output column of degree `j` has marker `200 j` and both indices `j`. A lower
row. -/
theorem gross_cxo_eq_raw (r η : ℝ) :
    RankTests.gross ((f.marker ∘ Sum.inr) ∘ cxoLabels)
      (pull ((select (cxoLabels (S := S))).map (Int.cast : ℤ → ℂ))
        (pull (matInr S.extra.α S.shared.α ℂ) f.active))
      (pull ((select (cxoLabels (S := S))).map (Int.cast : ℤ → ℂ))
        (pull (matInr S.extra.α S.shared.α ℂ) f.dormant)) r η =
      Construction.raw H .CXO (f.lengths r η) := by
  obtain ⟨-, hl⟩ := g.lengths r η
  have hG := select_mulVec_injective (cxoLabels_injective (S := S))
  have hFa' := (hFa.mono (N' := na + nd + 2 * R) (by omega)).preimage
    (minj_matInr (n := S.extra.α) (m := S.shared.α) (R := ℂ))
  have hFd' := (hFd.mono (N' := na + nd + 2 * R) (by omega)).preimage
    (minj_matInr (n := S.extra.α) (m := S.shared.α) (R := ℂ))
  have hlev : ∀ k, cxoLevel A k ≤ na + nd + 2 * R := by
    rintro (u | i | o) <;> simp only [cxoLevel, Sum.elim_inl, Sum.elim_inr]
    · omega
    · omega
    · have := (A.outputColumns o).property
      omega
  rw [gross_eq_sum_levels (hFa'.preimage hG) (hFd'.preimage hG) (cxoLevel A) (cxoLevel A)
    hlev hlev (finrank_cxo_active e g hG (cxo_rowRange e))
    (finrank_cxo_dormant e g hG (cxo_rowRange e))]
  have hraw : Construction.raw H .CXO (f.lengths r η) =
      (f.lengths r η) .scalar + (f.lengths r η) .inputs + (f.lengths r η) .output := rfl
  have hw : (f.marker ∘ Sum.inr) ∘ cxoLabels (S := S) = Sum.elim (fun _ => 200 * (R : ℝ) + energy)
      (Sum.elim (fun _ => 200 * (R : ℝ) + energy)
        fun o => 200 * ((A.outputColumns o).val.degree : ℝ)) := by
    funext k
    rcases k with u | i | o <;> exact g.marker_shared _
  rw [hraw, hl.inputs, hl.output, hl.scalar, hw, HodgeData.outputLength_eq]
  simp only [Fintype.sum_sum_type, cxoLevel, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    HodgeData.scalarLength]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

include g hFa hFd in
/-- **Lemma 17.1, arc row `CN`** (`lem:table`, trrank 285). On the scalar list the gross length
of the chart `CN` (`cnChart`) is `L + L_X`; this holds at both locations. A lower row. -/
theorem gross_cn_eq_raw (r η : ℝ) :
    RankTests.gross ((f.marker ∘ Sum.inr) ∘ cnLabels)
      (scalarTape R ((select (cnLabels (S := S))).map (Int.cast : ℤ → ℂ)) f.active)
      (pull ((select (cnLabels (S := S))).map (Int.cast : ℤ → ℂ))
        (pull (matInr S.extra.α S.shared.α ℂ) f.dormant)) r η =
      Construction.raw H .CN (f.lengths r η) := by
  obtain ⟨-, hl⟩ := g.lengths r η
  have hG := select_mulVec_injective (cnLabels_injective (S := S))
  have hFa' := (hFa.mono (N' := na + nd + R) (by omega)).preimage
    (minj_matInr (n := S.extra.α) (m := S.shared.α) (R := ℂ))
  have hFd' := (hFd.mono (N' := na + nd + R) (by omega)).preimage
    (minj_matInr (n := S.extra.α) (m := S.shared.α) (R := ℂ))
  rw [gross_eq_sum_levels
    (scalarTape_fits e g (fun _ hq => rowSpace_scalar hq) hG (cn_rowRange e) hFa' (by omega))
    (hFd'.preimage hG) (fun _ => R) (fun _ => R) (fun _ => by omega) (fun _ => by omega)
    (finrank_scalarTape e g (fun _ hq => rowSpace_scalar hq) hG (cn_rowRange e))
    (finrank_scalar_dormant e g (fun _ hq => rowSpace_scalar hq) hG (cn_rowRange e))]
  have hraw : Construction.raw H .CN (f.lengths r η) =
      (f.lengths r η) .scalar + (f.lengths r η) .inputs := rfl
  have hw : (f.marker ∘ Sum.inr) ∘ cnLabels (S := S) = fun _ => 200 * (R : ℝ) + energy := by
    funext k
    rcases k with u | i <;> exact g.marker_shared _
  rw [hraw, hl.inputs, hl.scalar, hw]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_unit,
    nsmul_eq_mul, HodgeData.scalarLength]
  push_cast
  ring

end Scalar

end
end SectionConjecture.LogBound.JointPlan.Centres
