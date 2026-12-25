import SectionConjecture.LogBound.JointPlan.Centres.Matching
import SectionConjecture.LogBound.JointPlan.Centres.Dormant

/-!
# The dimensions of the active levels of a presented row

Lemma 17.1 (`lem:table`, trrank 289–304), with the active flag of `Extension.active`. The tape
before the jets of a presented zero-output row (`rowTape`) has at each level the kernel level
`e.kernel f.active t` (whose length is `rawLength`) and a space of parameters
(`finrank_rowTape`):

* all of the row space `Sq` through level `0`;
* the cumulative matching space `M_{t-1}` at the jet steps `1 ≤ t ≤ R`;
* nothing above `R`, where the active flag forces every parameter to vanish.

At the jet steps the matching space keeps the parameters other than `D`, and of the coefficients
`D (μ, ν)` those with `t ≤ |ν|` (`activeCount_step`): the induced equations at order `t - 1` fix
the jets of order `< t`, whose dimension is the number of exponents of degree `< t`
(`finrank_space`). So `D (μ, ν)` has active level `|ν|`, and the other parameters level `R`
(trrank 289–304; `coefficientKernel`, Lemma 14.3 `lem:coefs`).

`card_of_chart` counts the coordinates of the chart: the kernel and `Sq`.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds Groups FlagInterpolation
open Matrix Module

section Space

variable {h R : ℕ}

/-- The jets of order `≤ j` of the polynomials with exponents in `Request h (R - 1)`. -/
def jetOfCoeffs (j : ℕ) : (Request h (R - 1) → ℂ) →ₗ[ℂ] Ambient.Space ℂ (Fin h) (j + 1) where
  toFun c := Ideal.Quotient.mkₐ ℂ _ (polynomial c)
  map_add' c c' := by rw [polynomial_add, map_add]
  map_smul' t c := by rw [polynomial_smul, map_smul, RingHom.id_apply]

/-- **The dimension of the jets of order `≤ j`**: the number of exponents of degree `≤ j`. -/
theorem finrank_space {j : ℕ} (hj : j < R) :
    finrank ℂ (Ambient.Space ℂ (Fin h) (j + 1)) =
      (Finset.univ.filter fun ν : Request h (R - 1) => ν.degree ≤ j).card := by
  classical
  let U := coordSub fun ν : Request h (R - 1) => j < ν.degree
  let Φ := (jetOfCoeffs (h := h) (R := R) j).domRestrict U
  have hmem : ∀ c : Request h (R - 1) → ℂ, jetOfCoeffs j c = 0 ↔
      ∀ x : Fin h →₀ ℕ, x.degree < j + 1 → (polynomial c).coeff x = 0 := by
    intro c
    change Ideal.Quotient.mk _ (polynomial c) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_pow_idealOfVars_iff']
  -- An exponent of degree `≤ j` as a request.
  have hreq : ∀ x : Fin h →₀ ℕ, x.degree ≤ j →
      ∃ ν : Request h (R - 1), Finsupp.equivFunOnFinite.symm ν.exp = x ∧ ν.degree = x.degree := by
    intro x hx
    have hs : ∑ i, x i = x.degree := (Finsupp.degree_eq_sum x).symm
    refine ⟨⟨fun i => x i, by omega⟩, ?_, ?_⟩
    · ext i
      simp
    · simp [Request.degree, hs]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨c, hc⟩ h0
    have h0' : jetOfCoeffs j c = 0 := h0
    refine Subtype.ext (funext fun ν => ?_)
    by_cases hν : j < ν.degree
    · exact hc ν hν
    · have hx := (hmem c).1 h0' (Finsupp.equivFunOnFinite.symm ν.exp) (by
        rw [Finsupp.degree_eq_sum]
        change ν.degree < j + 1
        omega)
      rw [coeff_polynomial] at hx
      exact hx
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    let c : Request h (R - 1) → ℂ := fun ν =>
      if ν.degree ≤ j then p.coeff (Finsupp.equivFunOnFinite.symm ν.exp) else 0
    have hc : c ∈ U := fun ν hν => ite_eq_right_iff.2 fun h => absurd h (by omega)
    refine ⟨⟨c, hc⟩, ?_⟩
    change Ideal.Quotient.mk _ (polynomial c) = Ideal.Quotient.mk _ p
    rw [Ideal.Quotient.eq, mem_pow_idealOfVars_iff']
    intro x hx
    obtain ⟨ν, rfl, hdeg⟩ := hreq x (by omega)
    have h1 := coeff_polynomial c ν
    simp only [c, show ν.degree ≤ j by omega, ↓reduceIte] at h1
    rw [coeff_sub]
    exact sub_eq_zero.2 h1
  rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩), finrank_coordSub]
  congr 1
  ext ν
  simp

end Space

section Active

open Classical

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} {E : Extension b} {f : Display S} {energy : ℝ}
  {m : L.α → ℝ} {D : Type} [Fintype D]

/-- The parameter dimension of the active level `t` of a presented zero-output row: all of `Sq`
through level `0`, the cumulative matching space `M_{t-1}` at the jet steps, nothing above `R`. -/
def activeCount (E : Extension b) (Sq : Submodule ℂ (Param S h d R → ℂ)) (t : ℤ) : ℕ :=
  if ht : 0 < t ∧ t ≤ R then finrank ℂ (matchSpace E Sq ⟨(t - 1).toNat, by omega⟩)
  else if t ≤ 0 then finrank ℂ Sq else 0

theorem activeCount_nonpos (E : Extension b) (Sq : Submodule ℂ (Param S h d R → ℂ)) {t : ℤ}
    (ht : t ≤ 0) : activeCount E Sq t = finrank ℂ Sq := by
  unfold activeCount
  split_ifs <;> first | rfl | (exfalso; omega)

theorem activeCount_high (E : Extension b) (Sq : Submodule ℂ (Param S h d R → ℂ)) {t : ℤ}
    (ht : (R : ℤ) < t) : activeCount E Sq t = 0 := by
  unfold activeCount
  split_ifs <;> first | rfl | (exfalso; omega)

theorem activeCount_succ (E : Extension b) (Sq : Submodule ℂ (Param S h d R → ℂ)) (j : Fin R) :
    activeCount E Sq ((j.val : ℤ) + 1) = finrank ℂ (matchSpace E Sq j) := by
  have ht : 0 < (j.val : ℤ) + 1 ∧ (j.val : ℤ) + 1 ≤ R := by omega
  have hj : (⟨(((j.val : ℤ) + 1) - 1).toNat, by omega⟩ : Fin R) = j := Fin.ext (by simp)
  unfold activeCount
  rw [dite_eq_left_of_eq_true (eq_true ht), hj]

/-- The kernel term of a chart through the central matrix is the kernel tape. -/
theorem comap_zPart_central (e : Presentation c L R) (F : Tape ℂ (ListIndex S)) (t : ℤ) :
    (F t).comap (zPart ((centralMatrix e).map (Int.cast : ℤ → ℂ))) = e.kernel F t := by
  ext z
  simp only [Submodule.mem_comap, zPart_apply, centralMatrix_mulVec]
  rfl

/-- A parameter with all its blocks zero is zero. -/
theorem Param.eq_zero {q : Param S h d R → ℂ} (hP : Param.P q = 0) (hD : Param.D q = 0)
    (hI : Param.I q = 0) (hc : Param.c q = 0) (hx : Param.x q = 0) (hn : Param.n q = 0)
    (ho : Param.output q = 0) : q = 0 := by
  funext k
  rcases k with μ | z | j | ⟨⟩ | j | j | j
  · exact congrFun hP μ
  · exact congrFun hD z
  · exact congrFun hI j
  · exact hc
  · exact congrFun hx j
  · exact congrFun hn j
  · exact congrFun ho j

variable (e : Presentation c L R) (g : CentralFlags e E f energy m) (hanti : Antitone f.active)
  {Sq : Submodule ℂ (Param S h d R → ℂ)} (hout : ∀ q ∈ Sq, Param.output q = 0)
  {PZ : Matrix (ListIndex S) (ListIndex S) ℂ}
  (hPF : ∀ t, ∀ y ∈ f.active t, PZ *ᵥ y ∈ f.active t)
  (hPfix : ∀ z, PZ *ᵥ ((centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) =
    (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0)
  (hPrange : ∀ y, ∃ z, PZ *ᵥ y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0)
  {G : Matrix (ListIndex S) D ℂ} (hG : Function.Injective G.mulVec)
  (hrange : ∀ y, (∃ x, G *ᵥ x = y) ↔
    ∃ z, ∃ q ∈ Sq, y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q)

include hG hrange in
/-- The coordinates of a chart of a presented row: the kernel and the row space. -/
theorem card_of_chart : Fintype.card D = Fintype.card L.α + finrank ℂ Sq := by
  obtain ⟨Lv, hLv⟩ := exists_centralMatrix_leftInverse e
  have h := finrank_comap_chart hLv hG hrange ⊤
  have hp : ((⊤ : Submodule ℂ (ListIndex S → ℂ)).comap G.mulVecLin).map (chartParams Lv G) =
      Sq := by
    ext q
    rw [mem_map_comap_chart hLv hrange ⊤ q]
    simp
  rw [hp, Submodule.comap_top, Submodule.comap_top, finrank_top, finrank_top,
    finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card] at h
  omega

include g hanti hout hPF hPfix hPrange hG hrange in
/-- **The active levels of a presented row.** Each level of the tape before the jets is the
kernel level plus `activeCount` dimensions of parameters. -/
theorem finrank_rowTape (t : ℤ) :
    finrank ℂ (rowTape e E PZ G f.active Sq t) =
      finrank ℂ (e.kernel f.active t) + activeCount E Sq t := by
  obtain ⟨Lv, hLv⟩ := exists_centralMatrix_leftInverse e
  by_cases ht : 0 < t ∧ t ≤ R
  · obtain ⟨j, rfl⟩ : ∃ j : Fin R, t = (j.val : ℤ) + 1 :=
      ⟨⟨(t - 1).toNat, by omega⟩, by simp only; omega⟩
    rw [activeCount_succ, rowTape_step, finrank_uncut hLv hG hrange (hPF _) hPfix hPrange
      (matchSpace_le E Sq j) (active_params_iff e g hanti hout j), comap_zPart_central, add_comm]
  · rw [rowTape_off e PZ G f.active Sq (by omega), finrank_comap_chart hLv hG hrange,
      comap_zPart_central, add_comm]
    congr 1
    by_cases h0 : t ≤ 0
    · rw [activeCount_nonpos E Sq h0]
      have hp : ((f.active t).comap G.mulVecLin).map (chartParams Lv G) = Sq := by
        ext q
        rw [mem_map_comap_chart hLv hrange _ q]
        refine ⟨fun hq => hq.1, fun hq => ⟨hq, ?_⟩⟩
        simp_rw [centralMatrix_mulVec]
        exact (g.active _ _ _ _ _ _ _ _).2
          ⟨fun i hi => absurd hi (by omega), fun hR => absurd hR (by omega)⟩
      rw [hp]
    · rw [activeCount_high E Sq (by omega), Submodule.finrank_eq_zero, eq_bot_iff]
      intro q hq
      rw [mem_map_comap_chart hLv hrange _ q] at hq
      obtain ⟨hq, z, hz⟩ := hq
      rw [centralMatrix_mulVec] at hz
      obtain ⟨-, h2⟩ := (g.active _ _ _ _ _ _ _ _).1 ⟨z, hz⟩
      obtain ⟨hP, hD, hI, hc, hx, hn, -⟩ := h2 (by omega)
      exact (Submodule.mem_bot ℂ).2 (Param.eq_zero hP hD hI hc hx hn (hout q hq))

include g hanti in
/-- **The parameters at a jet step.** At the step `t` the matching space keeps the parameters
other than `D`, and the coefficients `D (μ, ν)` with `t ≤ |ν|`. -/
theorem activeCount_step (hD : ∀ D : Coeff h d R → ℂ, Param.mk 0 D 0 0 0 0 0 ∈ Sq) {t : ℤ}
    (ht : 0 < t ∧ t ≤ R) :
    activeCount E Sq t + Fintype.card (Request h d) * Fintype.card (Request h (R - 1)) =
      finrank ℂ Sq + Fintype.card (Request h d) *
        (Finset.univ.filter fun ν : Request h (R - 1) => t ≤ (ν.degree : ℤ)).card := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin R, t = (j.val : ℤ) + 1 :=
    ⟨⟨(t - 1).toNat, by omega⟩, by simp only; omega⟩
  rw [activeCount_succ]
  have hM := finrank_matchSpace E e g hanti Sq j hD
  rw [finrank_space (h := h) (R := R) j.isLt] at hM
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun ν : Request h (R - 1) => ν.degree ≤ j.val)
  rw [Finset.card_univ] at hsplit
  have hfilt : (Finset.univ.filter fun ν : Request h (R - 1) => ¬ν.degree ≤ j.val) =
      Finset.univ.filter fun ν : Request h (R - 1) => (j.val : ℤ) + 1 ≤ (ν.degree : ℤ) := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hfilt] at hsplit
  rw [← hsplit, Nat.mul_add]
  omega

end Active

end
end SectionConjecture.LogBound.JointPlan.Centres
