import SectionConjecture.LogBound.JointPlan.Centres.RowBounds
import SectionConjecture.LogBound.JointPlan.Centres.Uncut

/-!
# The count of one upper row at one order

Lemma 17.1 (`lem:table`), `blueprint/Proof-RankTable.md`, "Why do the ten rank tests use the same
kernel term?" and "The ten rows". `Input.of_star` asks at each order `j + 1` for

  `charge + dim (pull G F (j + 1)) ≤ dim (B (j + 1))`

where `B` is the tape before the jets. Take for `B` the uncut level (`uncut`) with the
cumulative matching space

  `M_j = Sq ∩ {q | matchesRows i (P q) (D q) for all i ≤ j}`

of a zero-output restriction `Sq`. Then:

* `Extension.scalar_zero_iff`: with zero output the scalar equation is the vanishing of the effect,
  since the ramp is a unit and `includeJet` is injective;
* `active_params_iff`: a parameter of `Sq` has a presented vector in the active level `F (j + 1)`
  exactly when it lies in `M_j` and its effect at order `j` vanishes (this is the hypothesis of
  `finrank_uncut`; the antitone flag gives the lower orders of `matchesRows`);
* `count_of_rank`: the count holds as soon as the effect at order `j` has rank at least the charge
  on `M_j`.

The matching spaces decrease with `j` (`matchSpace_anti`), so the uncut levels form a tape
(`rowTape`). This serves the presented rows with zero output: `I` and `P_c` (`rowTape_count`), and
the lower rows `PI`, `P_c C` and the arc row `G` (`rowTape_count_le`); `last_rowRange`,
`pc_rowRange`, `start_rowRange`, `pcC_rowRange` and `ph_rowRange` give their row spaces.

The scalar register is a copy of `CXNO` with no kernel term ("Which rank is being measured?":
the charges are the ranks of the total jets of order less than `i`). On a scalar row space the
active level at order `j + 1` is the kernel of the effect at order `j`
(`CentralFlags.scalar_active_iff`, `scalar_mem_iff`). So the tape before the jets is the whole
chart at the orders `1, …, R` (`scalarTape`), and the count is the rank of the effect on the row
space (`finrank_scalar_chart`, `scalarTape_count` for `CX` and `C`, `scalarTape_count_le` for the
arc row `CN`).

The rows `top` and `CXO` have charge `0` and free output, and take the pullback of the flag
itself as their tape.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds Groups FlagInterpolation
open Matrix Module

section Count

variable {T L Q D : Type} [Fintype T] [DecidableEq T] [Fintype L] [DecidableEq L] [Fintype Q]
  [DecidableEq Q] [Fintype D] {V : Matrix T (L ⊕ Q) ℂ} {Lv : Matrix (L ⊕ Q) T ℂ}
  {G : Matrix T D ℂ} {S M : Submodule ℂ (Q → ℂ)} {PZ : Matrix T T ℂ} {F : Submodule ℂ (T → ℂ)}
  {W : Type} [AddCommGroup W] [Module ℂ W] {e : (Q → ℂ) →ₗ[ℂ] W}

/-- **The count from a rank.** If the jet map has rank at least `c` on `M`, then `c` plus the
dimension of the pullback of `F` is at most the dimension of the uncut level. -/
theorem count_of_rank (hLv : Lv * V = 1) (hG : Function.Injective G.mulVec)
    (hrange : ∀ y, (∃ x, G *ᵥ x = y) ↔ ∃ z, ∃ q ∈ S, y = V *ᵥ paramVec z q)
    (hPF : ∀ y ∈ F, PZ *ᵥ y ∈ F)
    (hPfix : ∀ z, PZ *ᵥ (V *ᵥ paramVec z 0) = V *ᵥ paramVec z 0)
    (hPrange : ∀ y, ∃ z, PZ *ᵥ y = V *ᵥ paramVec z 0) (hMS : M ≤ S)
    (hA : ∀ q, (q ∈ S ∧ ∃ z, V *ᵥ paramVec z q ∈ F) ↔ (q ∈ M ∧ e q = 0))
    {c : ℕ} (hc : c ≤ finrank ℂ (M.map e)) :
    c + finrank ℂ (F.comap G.mulVecLin) ≤ finrank ℂ (uncut V G PZ F M) := by
  rw [finrank_uncut hLv hG hrange hPF hPfix hPrange hMS hA, finrank_comap_chart hLv hG hrange F]
  have hp : (F.comap G.mulVecLin).map (chartParams Lv G) = M ⊓ LinearMap.ker e := by
    ext q
    rw [mem_map_comap_chart hLv hrange F q, hA q]
    rfl
  rw [hp]
  have hl := RankTests.rank_loss M e
  have hle : finrank ℂ (M ⊓ LinearMap.ker e : Submodule ℂ (Q → ℂ)) ≤ finrank ℂ M :=
    Submodule.finrank_mono inf_le_left
  omega

end Count

section Match

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {a : HodgeData S H}
  {arc : Bool} {b : Location a arc} (E : Extension b)

namespace Extension

theorem matchesRows_zero (i : Fin R) : E.matchesRows i 0 0 := by
  have h := Outputs.matchesRows_single E i 0
  simp only [Pi.single_zero] at h
  exact h

theorem matchesRows_smul (i : Fin R) (t : ℂ) {P : Request h d → ℂ} {D : Coeff h d R → ℂ}
    (hm : E.matchesRows i P D) : E.matchesRows i (t • P) (t • D) := by
  intro μ
  have hr : Extension.row (t • D) μ = t • Extension.row D μ := polynomial_smul _ _
  rw [hr, polynomial_smul]
  simp only [map_smul]
  rw [coeff_smul_apply, hm μ]

theorem matchesRows_add (i : Fin R) {P P' : Request h d → ℂ} {D D' : Coeff h d R → ℂ}
    (hm : E.matchesRows i P D) (hm' : E.matchesRows i P' D') :
    E.matchesRows i (P + P') (D + D') := by
  have h := E.matchesRows_sub i hm (E.matchesRows_smul i (-1) hm')
  simp only [neg_one_smul, sub_neg_eq_add] at h
  exact h

/-- With zero output the scalar equation is the vanishing of the effect. -/
theorem scalar_zero_iff (i : Fin R) (P : Request h d → ℂ) (I : S.equations.α → ℂ) (c : ℂ)
    (x n : S.inputs.α → ℂ) :
    E.scalar i P I c x n 0 ↔ b.effect i P I c x n = 0 := by
  unfold Extension.scalar
  have h0 : Extension.out a (0 : S.output.α → ℂ) = 0 := by
    simp [Extension.out]
  have hj0 : a.includeJet i 0 = 0 := (a.includeJetL i).map_zero
  rw [h0, map_zero, map_zero, zero_add]
  constructor
  · intro h
    have hu := Units.inv_mul_cancel_left (E.ramp i) (a.includeJet i (b.effect i P I c x n))
    rw [h, mul_zero] at hu
    exact a.includeJetL_injective i (hu.symm.trans hj0.symm)
  · intro h
    rw [h, hj0, mul_zero]

end Extension

/-- The cumulative matching space of a restriction: the induced active equations on `D` at all
orders up to `j`. -/
def matchSpace (Sq : Submodule ℂ (Param S h d R → ℂ)) (j : Fin R) :
    Submodule ℂ (Param S h d R → ℂ) where
  carrier := {q | q ∈ Sq ∧ ∀ i : Fin R, i ≤ j → E.matchesRows i (Param.P q) (Param.D q)}
  add_mem' := by
    rintro q q' ⟨hq, hm⟩ ⟨hq', hm'⟩
    exact ⟨Sq.add_mem hq hq', fun i hi => E.matchesRows_add i (hm i hi) (hm' i hi)⟩
  zero_mem' := ⟨Sq.zero_mem, fun i _ => E.matchesRows_zero i⟩
  smul_mem' := by
    rintro t q ⟨hq, hm⟩
    exact ⟨Sq.smul_mem t hq, fun i hi => E.matchesRows_smul i t (hm i hi)⟩

theorem matchSpace_le (Sq : Submodule ℂ (Param S h d R → ℂ)) (j : Fin R) :
    matchSpace E Sq j ≤ Sq := fun _ hq => hq.1

theorem matchSpace_anti (Sq : Submodule ℂ (Param S h d R → ℂ)) {j k : Fin R} (hjk : j ≤ k) :
    matchSpace E Sq k ≤ matchSpace E Sq j :=
  fun _ hq => ⟨hq.1, fun i hi => hq.2 i (hi.trans hjk)⟩

end Match

section Active

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} {E : Extension b} {f : Display S} {energy : ℝ}
  {m : L.α → ℝ}

/-- **The active level on a zero-output restriction.** A parameter of `Sq` has a presented
vector in `F (j + 1)` exactly when it lies in the cumulative matching space and its effect at
order `j` vanishes. -/
theorem active_params_iff (e : Presentation c L R) (g : CentralFlags e E f energy m)
    (hanti : Antitone f.active) {Sq : Submodule ℂ (Param S h d R → ℂ)}
    (hout : ∀ q ∈ Sq, Param.output q = 0) (j : Fin R) (q : Param S h d R → ℂ) :
    (q ∈ Sq ∧ ∃ z, (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q ∈
        f.active (j.val + 1)) ↔
      (q ∈ matchSpace E Sq j ∧ b.effectL j q = 0) := by
  simp_rw [centralMatrix_mulVec]
  constructor
  · rintro ⟨hq, z, hz⟩
    have hact (i : Fin R) (hi : i ≤ j) : E.active (i.val + 1) (Param.P q) (Param.D q)
        (Param.I q) (Param.c q) (Param.x q) (Param.n q) (Param.output q) :=
      (g.active _ _ _ _ _ _ _ _).1 ⟨z, hanti (by simpa using hi) hz⟩
    refine ⟨⟨hq, fun i hi => ((hact i hi).1 i rfl).1⟩, ?_⟩
    have hs := ((hact j le_rfl).1 j rfl).2
    rw [hout q hq] at hs
    exact (E.scalar_zero_iff j _ _ _ _ _).1 hs
  · rintro ⟨⟨hq, hm⟩, he⟩
    refine ⟨hq, (g.active _ _ _ _ _ _ _ _).2 ⟨fun i hi => ?_, fun hR => ?_⟩⟩
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      refine ⟨hm i le_rfl, ?_⟩
      rw [hout q hq]
      exact (E.scalar_zero_iff i _ _ _ _ _).2 he
    · exact absurd hR (by omega)

end Active

section RowSpace

variable {S : MarkedWires.Shape} {h d R : ℕ}

theorem Restricted.smul {mode : Preliminary} {keepI keepC keepX keepN : Bool}
    {q : Param S h d R → ℂ} (t : ℂ) (hq : Restricted mode keepI keepC keepX keepN q) :
    Restricted mode keepI keepC keepX keepN (t • q) := by
  obtain ⟨hm, hI, hC, hX, hN⟩ := hq
  have hP : Param.P (t • q) = t • Param.P q := rfl
  have hD : Param.D (t • q) = t • Param.D q := rfl
  have hI' : Param.I (t • q) = t • Param.I q := rfl
  have hc : Param.c (t • q) = t * Param.c q := rfl
  have hx : Param.x (t • q) = t • Param.x q := rfl
  have hn : Param.n (t • q) = t • Param.n q := rfl
  refine ⟨?_, fun e => by rw [hI', hI e, smul_zero], fun e => by rw [hc, hC e, mul_zero],
    fun e => by rw [hx, hX e, smul_zero], fun e => by rw [hn, hN e, smul_zero]⟩
  cases mode
  · trivial
  · obtain ⟨s, hs⟩ := hm
    exact ⟨t * s, by rw [hP, hs, ← Pi.single_smul', smul_eq_mul]⟩
  · change Param.P (t • q) = 0
    rw [hP, hm, smul_zero]
  · obtain ⟨h1, h2, h3⟩ := hm
    exact ⟨by rw [hP, h1, smul_zero], by rw [hD, h2, smul_zero], by rw [hI', h3, smul_zero]⟩

/-- A zero-output restriction as a subspace of the parameters. -/
def rowSpace (mode : Preliminary) (keepI keepC keepX keepN : Bool) :
    Submodule ℂ (Param S h d R → ℂ) where
  carrier := {q | Restricted mode keepI keepC keepX keepN q ∧ Param.output q = 0}
  add_mem' := by
    rintro q q' ⟨hq, ho⟩ ⟨hq', ho'⟩
    have hs := hq.sub (hq'.smul (-1))
    simp only [neg_one_smul, sub_neg_eq_add] at hs
    refine ⟨hs, ?_⟩
    change Param.output q + Param.output q' = 0
    rw [ho, ho', add_zero]
  zero_mem' := by
    have hp := Restricted.pure (S := S) (h := h) (d := d) (R := R) mode keepI keepC keepX keepN 0
    rw [map_zero] at hp
    exact ⟨hp, rfl⟩
  smul_mem' := by
    rintro t q ⟨hq, ho⟩
    refine ⟨hq.smul t, ?_⟩
    change t • Param.output q = 0
    rw [ho, smul_zero]

theorem rowSpace_output {mode : Preliminary} {keepI keepC keepX keepN : Bool}
    {q : Param S h d R → ℂ} (hq : q ∈ rowSpace (S := S) mode keepI keepC keepX keepN) :
    Param.output q = 0 := hq.2

/-- The parameters of the arc row `G`: `P (0) = 0`, `N = -X`, no `C` and zero output. -/
def arcSpace : Submodule ℂ (Param S h d R → ℂ) where
  carrier := {q | Param.P q (DigitBlocks.origin h d) = 0 ∧ Param.c q = 0 ∧
    Param.n q = -Param.x q ∧ Param.output q = 0}
  add_mem' := by
    rintro q q' ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Param.P q _ + Param.P q' _ = 0
      rw [h1, h1', add_zero]
    · change Param.c q + Param.c q' = 0
      rw [h2, h2', add_zero]
    · change Param.n q + Param.n q' = -(Param.x q + Param.x q')
      rw [h3, h3', neg_add]
    · change Param.output q + Param.output q' = 0
      rw [h4, h4', add_zero]
  zero_mem' := ⟨rfl, rfl, (neg_zero (G := S.inputs.α → ℂ)).symm, rfl⟩
  smul_mem' := by
    rintro t q ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change t * Param.P q _ = 0
      rw [h1, mul_zero]
    · change t * Param.c q = 0
      rw [h2, mul_zero]
    · change t • Param.n q = -(t • Param.x q)
      rw [h3, smul_neg]
    · change t • Param.output q = 0
      rw [h4, smul_zero]

end RowSpace

section Ranges

open DigitBlocks

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d} (e : Presentation c L R)
  (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)

/-- A chart range in the form of `last_range'`, in terms of the row space. -/
theorem range_rowSpace {D : Type} [Fintype D] {G : Matrix (ListIndex S) D ℂ}
    {mode : Preliminary} {keepI keepC keepX keepN : Bool}
    (hG : ∀ y, (∃ x, G *ᵥ x = y) ↔ ∃ z q, (Restricted mode keepI keepC keepX keepN q ∧
      Param.output q = 0) ∧ y = e.vector z (Param.P q) (Param.D q) (Param.I q) (Param.c q)
        (Param.x q) (Param.n q) (Param.output q)) (y : ListIndex S → ℂ) :
    (∃ x, G *ᵥ x = y) ↔ ∃ z, ∃ q ∈ rowSpace (S := S) (h := h) (d := d) (R := R) mode keepI keepC
      keepX keepN, y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q := by
  simp_rw [centralMatrix_mulVec]
  exact hG y

/-- The range of the equations chart `I`. -/
theorem last_rowRange (y : ListIndex S → ℂ) :
    (∃ x, (presentMatrix e (shift σ * select (lastLabels (L := L) (h := h) (d := d) (R := R)))
      (select id) (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔
      ∃ z, ∃ q ∈ rowSpace (S := S) (h := h) (d := d) (R := R) .zero true false false false,
        y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q :=
  range_rowSpace e (last_range' e σ) y

/-- The range of the chart `P_c`. -/
theorem pc_rowRange (y : ListIndex S → ℂ) :
    (∃ x, (presentMatrix e (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
      (select (Empty.elim : Empty → S.equations.α))
      (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔
      ∃ z, ∃ q ∈ rowSpace (S := S) (h := h) (d := d) (R := R) .constant false false false false,
        y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q :=
  range_rowSpace e (pc_range' e σ) y

/-- The range of the chart `PI`. -/
theorem start_rowRange (y : ListIndex S → ℂ) :
    (∃ x, (presentMatrix e (shift σ * select (id : Source L h d R → Source L h d R))
      (select id) (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔
      ∃ z, ∃ q ∈ rowSpace (S := S) (h := h) (d := d) (R := R) .full true false false false,
        y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q := by
  rw [start_range]
  simp_rw [centralMatrix_mulVec]
  constructor
  · rintro ⟨z, P, D, I, rfl⟩
    exact ⟨z, Param.mk P D I 0 0 0 0, ⟨⟨trivial, fun h => absurd h (by decide), fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨z, q, ⟨⟨-, -, hc, hx, hn⟩, ho⟩, rfl⟩
    exact ⟨z, Param.P q, Param.D q, Param.I q, by rw [hc rfl, hx rfl, hn rfl, ho]⟩

/-- The range of the chart `P_c C`. -/
theorem pcC_rowRange (y : ListIndex S → ℂ) :
    (∃ x, (presentMatrix e (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
      (select (Empty.elim : Empty → S.equations.α)) (select cLabels)).map
      (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔
      ∃ z, ∃ q ∈ rowSpace (S := S) (h := h) (d := d) (R := R) .constant false true false false,
        y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q := by
  rw [pcC_range]
  simp_rw [centralMatrix_mulVec]
  constructor
  · rintro ⟨z, t, D, C, rfl⟩
    exact ⟨z, Param.mk (Pi.single (origin h d) t) D 0 C 0 0 0,
      ⟨⟨⟨t, rfl⟩, fun _ => rfl, fun h => absurd h (by decide), fun _ => rfl, fun _ => rfl⟩, rfl⟩,
      rfl⟩
  · rintro ⟨z, q, ⟨⟨⟨t, hP⟩, hI, -, hx, hn⟩, ho⟩, rfl⟩
    exact ⟨z, t, Param.D q, Param.c q, by rw [hP, hI rfl, hx rfl, hn rfl, ho]⟩

/-- The range of the arc chart `G`. -/
theorem ph_rowRange (y : ListIndex S → ℂ) :
    (∃ x, (presentMatrix e (shift σ * select (phLabels (L := L) (h := h) (d := d) (R := R)))
      (select id) oppositeMatrix).map (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔
      ∃ z, ∃ q ∈ arcSpace (S := S) (h := h) (d := d) (R := R),
        y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q := by
  rw [ph_range]
  simp_rw [centralMatrix_mulVec]
  constructor
  · rintro ⟨z, P, D, I, X, hP, rfl⟩
    exact ⟨z, Param.mk P D I 0 X (-X) 0, ⟨hP, rfl, rfl, rfl⟩, rfl⟩
  · rintro ⟨z, q, ⟨hP, hc, hn, ho⟩, rfl⟩
    exact ⟨z, Param.P q, Param.D q, Param.I q, Param.x q, hP, by rw [hc, hn, ho]⟩

end Ranges

section Tape

open Classical

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} {E : Extension b} {f : Display S} {energy : ℝ}
  {m : L.α → ℝ}

/-- The coordinate projection onto the raw kernel in a simultaneous frame: it preserves every
level, fixes the kernel and lands in it. -/
theorem exists_kernelProj (e : Presentation c L R) {F : Tape ℂ (ListIndex S)} {B : ℝ}
    (hS : Simultaneous e arc F B) : ∃ PZ : Matrix (ListIndex S) (ListIndex S) ℂ,
      (∀ t, ∀ y ∈ F t, PZ *ᵥ y ∈ F t) ∧
      (∀ z, PZ *ᵥ ((centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) =
        (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) ∧
      (∀ y, ∃ z, PZ *ᵥ y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) := by
  classical
  obtain ⟨dd, M, hshow, -, ⟨JZ, hJZ⟩, -⟩ := hS
  refine ⟨coordProj M JZ, fun t y hy => ?_, fun z => ?_, fun y => ?_⟩
  · obtain ⟨JF, hJF⟩ := Shows.adapted hshow t
    exact coordProj_mem hshow.unit hJF JZ hy
  · rw [centralMatrix_mulVec]
    exact coordProj_fix hshow.unit hJZ ⟨z, rfl⟩
  · obtain ⟨z, hz⟩ := coordProj_range hJZ y
    exact ⟨z, by rw [centralMatrix_mulVec]; exact hz.symm⟩

/-- A left inverse of the central matrix. -/
theorem exists_centralMatrix_leftInverse (e : Presentation c L R) :
    ∃ Lv : Matrix (L.α ⊕ Param S h d R) (ListIndex S) ℂ,
      Lv * (centralMatrix e).map (Int.cast : ℤ → ℂ) = 1 := by
  classical
  have hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ ∑ t', ∑ k', |(e.matrix t' k' : ℝ)| := fun t k =>
    (Finset.single_le_sum (f := fun k' => |(e.matrix t k' : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun t' => ∑ k',
        |(e.matrix t' k' : ℝ)|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ t))
  obtain ⟨Lv, hLv, -⟩ := exists_left_inverse (abs_centralMatrix_le e hC)
    (centralMatrix_injective e)
  exact ⟨Lv, hLv⟩

variable {D : Type} [Fintype D]

/-- **The tape before the jets of a presented row.** At the orders `1, …, R` the uncut level
with the cumulative matching space, elsewhere the pullback of the flag. -/
def rowTape (e : Presentation c L R) (E : Extension b) (PZ : Matrix (ListIndex S) (ListIndex S) ℂ)
    (G : Matrix (ListIndex S) D ℂ) (F : Tape ℂ (ListIndex S))
    (Sq : Submodule ℂ (Param S h d R → ℂ)) : Tape ℂ D :=
  uncutTape G F (fun j : Fin R => uncut ((centralMatrix e).map (Int.cast : ℤ → ℂ)) G PZ
    (F (j.val + 1)) (matchSpace E Sq j))

theorem rowTape_step (e : Presentation c L R) (PZ : Matrix (ListIndex S) (ListIndex S) ℂ)
    (G : Matrix (ListIndex S) D ℂ) (F : Tape ℂ (ListIndex S))
    (Sq : Submodule ℂ (Param S h d R → ℂ)) (j : Fin R) :
    rowTape e E PZ G F Sq (j.val + 1) =
      uncut ((centralMatrix e).map (Int.cast : ℤ → ℂ)) G PZ (F (j.val + 1)) (matchSpace E Sq j) :=
  uncutTape_step (G := G) F _ j

theorem rowTape_off (e : Presentation c L R) (PZ : Matrix (ListIndex S) (ListIndex S) ℂ)
    (G : Matrix (ListIndex S) D ℂ) (F : Tape ℂ (ListIndex S))
    (Sq : Submodule ℂ (Param S h d R → ℂ)) {t : ℤ} (ht : t ≤ 0 ∨ (R : ℤ) < t) :
    rowTape e E PZ G F Sq t = (F t).comap G.mulVecLin :=
  uncutTape_off (G := G) F _ ht

theorem rowTape_le (e : Presentation c L R) (PZ : Matrix (ListIndex S) (ListIndex S) ℂ)
    (G : Matrix (ListIndex S) D ℂ) (F : Tape ℂ (ListIndex S))
    (Sq : Submodule ℂ (Param S h d R → ℂ)) (j : Fin R) :
    (F (j.val + 1)).comap G.mulVecLin ≤ rowTape e E PZ G F Sq (j.val + 1) := by
  rw [rowTape_step]
  exact Submodule.comap_mono le_sup_left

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

include g hanti hout hPF hPfix hPrange hG hrange in
/-- **The count of a presented zero-output row at order `j + 1`** from the rank of the effect on
the cumulative matching space. -/
theorem rowTape_count (j : Fin R) {ch : ℕ}
    (hch : ch ≤ finrank ℂ ((matchSpace E Sq j).map (b.effectL j))) :
    ch + finrank ℂ ((f.active (j.val + 1)).comap G.mulVecLin) ≤
      finrank ℂ (rowTape e E PZ G f.active Sq (j.val + 1)) := by
  obtain ⟨Lv, hLv⟩ := exists_centralMatrix_leftInverse e
  rw [rowTape_step]
  exact count_of_rank hLv hG hrange (hPF _) hPfix hPrange (matchSpace_le E Sq j)
    (active_params_iff e g hanti hout j) hch

include g hanti hout hPF hPfix hPrange hG hrange in
/-- **The reverse count of a presented zero-output row at order `j + 1`**, for the lower rows:
from an upper bound on the rank of the effect on the cumulative matching space. -/
theorem rowTape_count_le (j : Fin R) {rel amb : ℕ}
    (hch : finrank ℂ ((matchSpace E Sq j).map (b.effectL j)) + rel ≤ amb) :
    finrank ℂ (rowTape e E PZ G f.active Sq (j.val + 1)) + rel ≤
      amb + finrank ℂ ((f.active (j.val + 1)).comap G.mulVecLin) := by
  obtain ⟨Lv, hLv⟩ := exists_centralMatrix_leftInverse e
  have hA := active_params_iff e g hanti hout j
  rw [rowTape_step, finrank_uncut hLv hG hrange (hPF _) hPfix hPrange (matchSpace_le E Sq j) hA,
    finrank_comap_chart hLv hG hrange]
  have hp : ((f.active (j.val + 1)).comap G.mulVecLin).map (chartParams Lv G) =
      matchSpace E Sq j ⊓ LinearMap.ker (b.effectL j) := by
    ext q
    rw [mem_map_comap_chart hLv hrange _ q, hA q]
    rfl
  rw [hp]
  have hl := RankTests.rank_loss (matchSpace E Sq j) (b.effectL j)
  have hle : finrank ℂ (matchSpace E Sq j ⊓ LinearMap.ker (b.effectL j) :
      Submodule ℂ (Param S h d R → ℂ)) ≤ finrank ℂ (matchSpace E Sq j) :=
    Submodule.finrank_mono inf_le_left
  omega

include g hanti hPF hPfix hPrange hG hrange in
/-- The tape before the jets of a presented zero-output row fits as the flag does. -/
theorem rowTape_fits {n : ℕ} (hF : Fits n f.active) (hR : R ≤ n) :
    Fits n (rowTape e E PZ G f.active Sq) := by
  refine uncutTape_fits hG hF hR (fun j hj => ?_) (fun j k hjk => ?_)
    (fun j => Submodule.comap_mono le_sup_left)
  · -- The first uncut level lies in the level zero of the flag.
    intro x hx
    obtain ⟨y, hy, q, hq, hxy⟩ := uncut_decomp hrange hPrange (matchSpace_le E Sq j) hx
    change G *ᵥ x ∈ f.active 0
    rw [hxy]
    refine (f.active 0).add_mem (hanti (by omega) hy) ?_
    have h0 : E.active 0 (Param.P q) (Param.D q) (Param.I q) (Param.c q) (Param.x q) (Param.n q)
        (Param.output q) := ⟨fun i hi => absurd hi (by omega), fun hR' => absurd hR' (by omega)⟩
    obtain ⟨z, hz⟩ := (g.active _ _ _ _ _ _ _ _).2 h0
    rw [← centralMatrix_mulVec] at hz
    exact liftLin_mem (hPF 0) hPfix hz
  · exact Submodule.comap_mono (sup_le_sup (hanti (by omega))
      (Submodule.map_mono (matchSpace_anti E Sq (Fin.le_def.2 (by omega)))))

end Tape

section ScalarCount

variable {T L Q D : Type} [Fintype T] [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
  [Fintype D] {V : Matrix T (L ⊕ Q) ℂ} {Lv : Matrix (L ⊕ Q) T ℂ} {G : Matrix T D ℂ}
  {S : Submodule ℂ (Q → ℂ)} {F : Submodule ℂ (T → ℂ)}
  {W : Type} [AddCommGroup W] [Module ℂ W] {e : (Q → ℂ) →ₗ[ℂ] W}

/-- **The count on a scalar chart.** A chart onto the presented vectors with zero kernel
coordinate and parameters in `S` reads its parameters bijectively. If the level `F` cuts out the
kernel of `e` on `S`, the pullback of `F` and the rank of `e` on `S` fill the chart. -/
theorem finrank_scalar_chart (hLv : Lv * V = 1) (hG : Function.Injective G.mulVec)
    (hrange : ∀ y, (∃ x, G *ᵥ x = y) ↔ ∃ q ∈ S, y = V *ᵥ paramVec 0 q)
    (hA : ∀ q ∈ S, V *ᵥ paramVec 0 q ∈ F ↔ e q = 0) :
    finrank ℂ (F.comap G.mulVecLin) + finrank ℂ (S.map e) = Fintype.card D := by
  have hq (x : D → ℂ) (q : Q → ℂ) (hx : G *ᵥ x = V *ᵥ paramVec 0 q) :
      chartParams Lv G x = q := by
    change qPart Lv (G *ᵥ x) = q
    rw [hx, qPart_V hLv]
  have hpres (x : D → ℂ) :
      G *ᵥ x = V *ᵥ paramVec 0 (chartParams Lv G x) ∧ chartParams Lv G x ∈ S := by
    obtain ⟨q, hqS, hx⟩ := (hrange _).1 ⟨x, rfl⟩
    rw [hq x q hx]
    exact ⟨hx, hqS⟩
  have hinj : Function.Injective (chartParams Lv G) := by
    intro x x' h
    apply hG
    rw [(hpres x).1, (hpres x').1, h]
  have hrange' : LinearMap.range (chartParams Lv G) = S := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact (hpres x).2
    · intro hqS
      obtain ⟨x, hx⟩ := (hrange _).2 ⟨q, hqS, rfl⟩
      exact ⟨x, hq x q hx⟩
  have hmap : (F.comap G.mulVecLin).map (chartParams Lv G) = S ⊓ LinearMap.ker e := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      change G *ᵥ x ∈ F at hx
      rw [(hpres x).1] at hx
      exact ⟨(hpres x).2, LinearMap.mem_ker.2 ((hA _ (hpres x).2).1 hx)⟩
    · rintro ⟨hqS, he⟩
      obtain ⟨x, hx⟩ := (hrange _).2 ⟨q, hqS, rfl⟩
      refine ⟨x, ?_, hq x q hx⟩
      change G *ᵥ x ∈ F
      rw [hx]
      exact (hA q hqS).2 (LinearMap.mem_ker.1 he)
  have h1 : finrank ℂ (F.comap G.mulVecLin) =
      finrank ℂ (S ⊓ LinearMap.ker e : Submodule ℂ (Q → ℂ)) := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq
  have h2 : Fintype.card D = finrank ℂ S := by
    rw [← hrange', LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  have hl := RankTests.rank_loss S e
  omega

end ScalarCount

section ScalarRanges

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d} (e : Presentation c L R)

/-- The scalar row spaces have no `P`, `D` and `I` and zero output. -/
theorem rowSpace_scalar {keepI keepC keepX keepN : Bool} {q : Param S h d R → ℂ}
    (hq : q ∈ rowSpace (S := S) .scalar keepI keepC keepX keepN) :
    Param.P q = 0 ∧ Param.D q = 0 ∧ Param.I q = 0 ∧ Param.output q = 0 :=
  ⟨hq.1.1.1, hq.1.1.2.1, hq.1.1.2.2, hq.2⟩

/-- A scalar chart range in the form of `cx_range`, in terms of the row space. -/
theorem scalarRange_rowSpace {D : Type} [Fintype D] {G : Matrix (ListIndex S) D ℂ}
    {keepI keepC keepX keepN : Bool}
    (hG : ∀ y, (∃ x, G *ᵥ x = y) ↔ ∃ q : Param S h d R → ℂ, (Restricted .scalar keepI keepC
      keepX keepN q ∧ Param.output q = 0) ∧ y = e.vector 0 (Param.P q) (Param.D q) (Param.I q)
        (Param.c q) (Param.x q) (Param.n q) (Param.output q)) (y : ListIndex S → ℂ) :
    (∃ x, G *ᵥ x = y) ↔ ∃ q ∈ rowSpace (S := S) (h := h) (d := d) (R := R) .scalar keepI keepC
      keepX keepN, y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q := by
  simp_rw [centralMatrix_mulVec]
  exact hG y

/-- The range of the chart `CN` on the long list: `C` and `N` free. -/
theorem cn_range (y : ListIndex S → ℂ) :
    (∃ x, fromRows 0 ((select (cnLabels (S := S))).map (Int.cast : ℤ → ℂ)) *ᵥ x = y) ↔
      ∃ q : Param S h d R → ℂ, (Restricted .scalar false true false true q ∧
        Param.output q = 0) ∧ y = e.vector 0 (Param.P q) (Param.D q) (Param.I q) (Param.c q)
          (Param.x q) (Param.n q) (Param.output q) := by
  have hv (x : Unit ⊕ S.inputs.α → ℂ) :
      fromRows 0 ((select (cnLabels (S := S))).map (Int.cast : ℤ → ℂ)) *ᵥ x =
        e.vector 0 0 0 0 (x (.inl ())) 0 (fun i => x (.inr i)) 0 := by
    rw [vector_scalar, fromRows_mulVec, Matrix.zero_mulVec, mulVec_intCast]
    funext k
    rcases k with k | (⟨⟩ | i | i | o)
    · rfl
    · exact mv_select cnLabels_injective x (.inl ())
    · exact mv_select_off x _ (by rintro (_ | _) h <;> cases h)
    · exact mv_select cnLabels_injective x (.inr i)
    · exact mv_select_off x _ (by rintro (_ | _) h <;> cases h)
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Param.mk 0 0 0 (x (.inl ())) 0 (fun i => x (.inr i)) 0,
      ⟨⟨⟨rfl, rfl, rfl⟩, fun _ => rfl, fun h => Bool.noConfusion h, fun _ => rfl,
        fun h => Bool.noConfusion h⟩, rfl⟩, hv x⟩
  · rintro ⟨q, ⟨⟨⟨hP, hD, hI⟩, -, -, hX, -⟩, hO⟩, rfl⟩
    refine ⟨Sum.elim (fun _ => Param.c q) (Param.n q), ?_⟩
    rw [hv, hP, hD, hI, hX rfl, hO]
    rfl

/-- The range of the chart `CX` as a scalar row space. -/
theorem cx_rowRange (y : ListIndex S → ℂ) :
    (∃ x, fromRows 0 ((select (cxLabels (S := S))).map (Int.cast : ℤ → ℂ)) *ᵥ x = y) ↔
      ∃ q ∈ rowSpace (S := S) (h := h) (d := d) (R := R) .scalar false true true false,
        y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q :=
  scalarRange_rowSpace e (cx_range e) y

/-- The range of the chart `C` as a scalar row space. -/
theorem c_rowRange (y : ListIndex S → ℂ) :
    (∃ x, fromRows 0 ((select (cLabels (S := S))).map (Int.cast : ℤ → ℂ)) *ᵥ x = y) ↔
      ∃ q ∈ rowSpace (S := S) (h := h) (d := d) (R := R) .scalar false true false false,
        y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q :=
  scalarRange_rowSpace e (c_range e) y

/-- The range of the arc chart `CN` as a scalar row space. -/
theorem cn_rowRange (y : ListIndex S → ℂ) :
    (∃ x, fromRows 0 ((select (cnLabels (S := S))).map (Int.cast : ℤ → ℂ)) *ᵥ x = y) ↔
      ∃ q ∈ rowSpace (S := S) (h := h) (d := d) (R := R) .scalar false true false true,
        y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q :=
  scalarRange_rowSpace e (cn_range e) y

end ScalarRanges

section ScalarTape

open Classical

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} {E : Extension b} {f : Display S} {energy : ℝ}
  {m : L.α → ℝ} {D : Type} [Fintype D]

variable (R) in
/-- **The tape before the jets of a scalar row**: the whole chart at the orders `1, …, R`, and
the pullback of the scalar flag elsewhere. -/
def scalarTape (G : Matrix S.shared.α D ℂ) (F : Tape ℂ (ListIndex S)) : Tape ℂ D :=
  uncutTape G (FlagInterpolation.pull (matInr S.extra.α S.shared.α ℂ) F) (fun _ : Fin R => ⊤)

theorem scalarTape_step (G : Matrix S.shared.α D ℂ) (F : Tape ℂ (ListIndex S)) (j : Fin R) :
    scalarTape R G F (j.val + 1) = ⊤ :=
  uncutTape_step (G := G) _ _ j

theorem scalarTape_off (G : Matrix S.shared.α D ℂ) (F : Tape ℂ (ListIndex S)) {t : ℤ}
    (ht : t ≤ 0 ∨ (R : ℤ) < t) :
    scalarTape R G F t =
      FlagInterpolation.pull G (FlagInterpolation.pull (matInr S.extra.α S.shared.α ℂ) F) t :=
  uncutTape_off (G := G) _ _ ht

theorem comap_matInr_comap (G : Matrix S.shared.α D ℂ) (F : Submodule ℂ (ListIndex S → ℂ)) :
    (F.comap (matInr S.extra.α S.shared.α ℂ).mulVecLin).comap G.mulVecLin =
      F.comap (fromRows 0 G).mulVecLin := by
  have hG : matInr S.extra.α S.shared.α ℂ * G = fromRows 0 G := by
    rw [matInr, fromRows_mul, Matrix.zero_mul, Matrix.one_mul]
  ext x
  simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
  rw [mulVec_mulVec, hG]

theorem fromRows_zero_injective {G : Matrix S.shared.α D ℂ} (hG : Function.Injective G.mulVec) :
    Function.Injective (fromRows (0 : Matrix S.extra.α D ℂ) G).mulVec := by
  intro x x' h
  rw [fromRows_mulVec, fromRows_mulVec] at h
  exact hG (funext fun i => congrFun h (.inr i))

variable (e : Presentation c L R) (g : CentralFlags e E f energy m)
  {Sq : Submodule ℂ (Param S h d R → ℂ)}
  (hSq : ∀ q ∈ Sq, Param.P q = 0 ∧ Param.D q = 0 ∧ Param.I q = 0 ∧ Param.output q = 0)
  {G : Matrix S.shared.α D ℂ} (hG : Function.Injective G.mulVec)
  (hrange : ∀ y, (∃ x, fromRows 0 G *ᵥ x = y) ↔
    ∃ q ∈ Sq, y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q)

include g hSq in
/-- On a scalar row space the active level at order `j + 1` is the kernel of the effect at
order `j`. -/
theorem scalar_mem_iff (j : Fin R) {q : Param S h d R → ℂ} (hq : q ∈ Sq) :
    (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q ∈ f.active (j.val + 1) ↔
      b.effectL j q = 0 := by
  obtain ⟨hP, hD, hI, hO⟩ := hSq q hq
  rw [centralMatrix_mulVec, hP, hD, hI, hO, g.scalar_active_iff]
  change _ ↔ b.effect j (Param.P q) (Param.I q) (Param.c q) (Param.x q) (Param.n q) = 0
  rw [hP, hI]
  constructor
  · intro h
    exact (E.scalar_zero_iff j _ _ _ _ _).1 (h.1 j rfl).2
  · intro he
    refine ⟨fun i hi => ?_, fun hR => absurd hR (by omega)⟩
    have hij : i = j := Fin.ext (by omega)
    subst hij
    exact ⟨E.matchesRows_zero i, (E.scalar_zero_iff i _ _ _ _ _).2 he⟩

include g hSq hG hrange in
/-- **The count of a scalar upper row at order `j + 1`** from the rank of the effect on the
scalar row space. -/
theorem scalarTape_count (j : Fin R) {ch : ℕ} (hch : ch ≤ finrank ℂ (Sq.map (b.effectL j))) :
    ch + finrank ℂ (FlagInterpolation.pull G
      (FlagInterpolation.pull (matInr S.extra.α S.shared.α ℂ) f.active) (j.val + 1)) ≤
      finrank ℂ (scalarTape R G f.active (j.val + 1)) := by
  obtain ⟨Lv, hLv⟩ := exists_centralMatrix_leftInverse e
  rw [scalarTape_step, finrank_top, Module.finrank_fintype_fun_eq_card]
  change ch + finrank ℂ (((f.active (j.val + 1)).comap
    (matInr S.extra.α S.shared.α ℂ).mulVecLin).comap G.mulVecLin) ≤ _
  rw [comap_matInr_comap]
  have := finrank_scalar_chart hLv (fromRows_zero_injective hG) hrange
    (fun q hq => scalar_mem_iff e g hSq j hq)
  omega

include g hSq hG hrange in
/-- **The reverse count of a scalar row at order `j + 1`**, for the lower rows. -/
theorem scalarTape_count_le (j : Fin R) {rel amb : ℕ}
    (hch : finrank ℂ (Sq.map (b.effectL j)) + rel ≤ amb) :
    finrank ℂ (scalarTape R G f.active (j.val + 1)) + rel ≤
      amb + finrank ℂ (FlagInterpolation.pull G
        (FlagInterpolation.pull (matInr S.extra.α S.shared.α ℂ) f.active) (j.val + 1)) := by
  obtain ⟨Lv, hLv⟩ := exists_centralMatrix_leftInverse e
  rw [scalarTape_step, finrank_top, Module.finrank_fintype_fun_eq_card]
  change _ ≤ amb + finrank ℂ (((f.active (j.val + 1)).comap
    (matInr S.extra.α S.shared.α ℂ).mulVecLin).comap G.mulVecLin)
  rw [comap_matInr_comap]
  have := finrank_scalar_chart hLv (fromRows_zero_injective hG) hrange
    (fun q hq => scalar_mem_iff e g hSq j hq)
  omega

include g hSq hG hrange in
/-- The tape before the jets of a scalar row fits as the scalar flag does: every scalar vector
lies in the level `0`. -/
theorem scalarTape_fits {n : ℕ}
    (hF : Fits n (FlagInterpolation.pull (matInr S.extra.α S.shared.α ℂ) f.active))
    (hR : R ≤ n) : Fits n (scalarTape R G f.active) := by
  refine uncutTape_fits hG hF hR (fun j _ x _ => ?_) (fun _ _ _ => le_rfl) (fun _ => le_top)
  change x ∈ (((f.active 0).comap (matInr S.extra.α S.shared.α ℂ).mulVecLin).comap
    G.mulVecLin)
  rw [comap_matInr_comap]
  change fromRows 0 G *ᵥ x ∈ f.active 0
  obtain ⟨q, hq, hx⟩ := (hrange _).1 ⟨x, rfl⟩
  obtain ⟨hP, hD, hI, hO⟩ := hSq q hq
  rw [hx, centralMatrix_mulVec, hP, hD, hI, hO, g.scalar_active_iff]
  exact ⟨fun i hi => absurd hi (by omega), fun hR' => absurd hR' (by omega)⟩

end ScalarTape

end
end SectionConjecture.LogBound.JointPlan.Centres
