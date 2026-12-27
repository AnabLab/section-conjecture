import SectionConjecture.LogBound.IntegralFrames.Dyadic
import SectionConjecture.LogBound.MeasuredFlags.Steps
import SectionConjecture.LogBound.PhysicalWindows.Active
import SectionConjecture.LogBound.PhysicalWindows.Reference
import SectionConjecture.LogBound.TapCoordinates.Fibres
import SectionConjecture.LogBound.TapCoordinates.Schedule
import SectionConjecture.LogBound.TapDistances.Pair
import SectionConjecture.LogBound.TapTemplates.Arrays

/-!
# Digit coordinates of the flag of a test

`blueprint/Proof-TemplateProducts.md` §1 (trmean.tex 21–31 and the proof of `lem:compile5`,
lines 53–60). Along the subgroups `A = F_0 ⊇ F_1 ⊇ ⋯ ⊇ F_b` tested by a flag, with `F_{b+1} = 0`,
set sections of the restrictions of characters give a bijection of the characters of `A` with
`∏_r (F_r / F_{r+1})^`, in which two characters agree on `F_l` exactly when their digits `r ≥ l`
agree. The sections need not be additive.

* `Flags.exists_digits`: the recursion, for a chain of subgroups `K 0 = ⊥ ≤ K 1 ≤ ⋯` of a finite
  abelian group (below, the annihilators of the `F_l`).
* `Flags.Registers.reference_zero`, `Flags.Registers.antitone_reference`: the five reference
  chains start with the whole group and are antitone.
* `JointFlags.exists_digits`: the digits of label strings, grouped over the string positions.
* `EndpointFlags.Cloud.exists_digits`: for the taps of a cloud at a window, warm digit registers,
  the remaining coordinates and the conversion to the physical register, in which the full tests
  are the digit tests of `TapTemplates.digit` and the test at zero.
-/

namespace SectionConjecture.LogBound.Flags

noncomputable section

/-- **Digit coordinates along a chain of subgroups** (`blueprint/Proof-TemplateProducts.md` §1,
"Choose set sections" and "Recursion gives a bijection"). Let `K 0 = ⊥ ≤ K 1 ≤ ⋯` be subgroups of
a finite abelian group `G`. Set sections give, for every `b`, a bijection of `G` with a product of
`b + 1` digits, each of size dividing `|G|`, such that for `l ≤ b` two elements differ by an
element of `K l` if and only if their digits `r ≥ l` agree. Digit `0` is `K 1`, and the others
are the digits of `G / K 1` for the image chain. -/
theorem exists_digits {G : Type} [AddCommGroup G] [Finite G] (b : ℕ) {K : ℕ → AddSubgroup G}
    (hK : Monotone K) (h0 : K 0 = ⊥) :
    ∃ (c : Fin (b + 1) → ℕ) (e : G ≃ ∀ r, Fin (c r)), (∀ r, c r ∣ Nat.card G) ∧
      ∀ l ≤ b, ∀ x y, x - y ∈ K l ↔ ∀ r : Fin (b + 1), l ≤ r → e x r = e y r := by
  induction b generalizing G with
  | zero =>
    refine ⟨fun _ => Nat.card G, (Finite.equivFin G).trans (Equiv.funUnique (Fin 1) _).symm,
      fun _ => dvd_rfl, fun l hl x y => ?_⟩
    obtain rfl : l = 0 := Nat.le_zero.mp hl
    rw [h0, AddSubgroup.mem_bot, sub_eq_zero]
    refine ⟨fun h r _ => by rw [h], fun h => ?_⟩
    exact (Finite.equivFin G).injective ((Equiv.funUnique (Fin 1) _).symm.injective
      (funext fun r => h r (Nat.zero_le _)))
  | succ b ih =>
    let q := QuotientAddGroup.mk' (K 1)
    have hq (l : ℕ) (x y : G) : x - y ∈ K (l + 1) ↔ q x - q y ∈ (K (l + 1)).map q := by
      rw [← map_sub, ← AddSubgroup.mem_comap, AddSubgroup.comap_map_eq, QuotientAddGroup.ker_mk',
        sup_eq_left.mpr (hK (by omega))]
    obtain ⟨c, e, hc, he⟩ := ih (G := G ⧸ K 1) (K := fun l => (K (l + 1)).map q)
      (fun _ _ h => AddSubgroup.map_mono (hK (by omega)))
      ((AddSubgroup.map_eq_bot_iff _).mpr (by rw [QuotientAddGroup.ker_mk']))
    let c' : Fin (b + 2) → ℕ := Fin.cons (Nat.card (K 1)) c
    let f : G ≃ ∀ r, Fin (c' r) :=
      (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := K 1)).trans
        ((Equiv.prodComm _ _).trans (((Finite.equivFin (K 1)).prodCongr e).trans
          (Fin.consEquiv fun r => Fin (c' r))))
    have hf (x : G) (r : Fin (b + 1)) : f x r.succ = e (q x) r := rfl
    refine ⟨c', f, fun r => ?_, fun l hl x y => ?_⟩
    · refine Fin.cases ?_ (fun r => ?_) r
      · exact AddSubgroup.card_addSubgroup_dvd_card (K 1)
      · exact (hc r).trans (AddSubgroup.index_dvd_card (K 1))
    · cases l with
      | zero =>
        rw [h0, AddSubgroup.mem_bot, sub_eq_zero]
        refine ⟨fun h r _ => by rw [h], fun h => f.injective (funext fun r => h r (Nat.zero_le _))⟩
      | succ l =>
        rw [hq, he l (by omega)]
        constructor
        · intro h r hr
          cases r using Fin.cases with
          | zero => exact absurd hr (by simp)
          | succ r => exact (hf x r).trans ((h r (by simpa using hr)).trans (hf y r).symm)
        · intro h r hr
          exact (hf x r).symm.trans ((h r.succ (by simpa using hr)).trans (hf y r))

/-- A single subgroup flag is antitone. -/
theorem antitone_single {A : Type} [AddCommGroup A] (Y : AddSubgroup A) : Antitone (single Y) :=
  antitone_nat_of_succ_le fun i => match i with
    | 0 => le_top
    | 1 => bot_le
    | _ + 2 => bot_le

namespace Registers

variable (r : Registers)

/-- Each of the five reference chains starts with the whole group (`Registers.reference`). -/
theorem reference_zero (j : Test) : r.reference j 0 = ⊤ := by
  cases j <;> rfl

/-- Each of the five reference chains is antitone: a single subgroup for H, E and the graph,
Lemma 16.1 for F (`Registers.flag_F`), and three convolutions for V
(`MeasuredFlags.Steps.flag_V`). -/
theorem antitone_reference (j : Test) : Antitone (r.reference j) := by
  cases j with
  | H => exact antitone_single _
  | F => exact r.flag_F.down
  | E => exact antitone_single _
  | graph => exact antitone_single _
  | V => exact (MeasuredFlags.Steps.flag_V r).down

end Registers

end
end SectionConjecture.LogBound.Flags

namespace SectionConjecture.LogBound.JointFlags

noncomputable section

open Flags

/-- **Digit coordinates of label strings** (`blueprint/Proof-TemplateProducts.md` §1). Let `F` be
an antitone chain of subgroups of a finite abelian group `A` with `F 0 = A`. Set sections give,
for every `b`, a bijection of the label strings `J → Â` with a product of `b + 1` digits, each of
size dividing `|A| ^ |J|`, such that for `l ≤ b` two strings have the same restrictions to `F l`
if and only if their digits `r ≥ l` agree. This is `Flags.exists_digits` for the annihilators of
the chain, taken at every position of the string. -/
theorem exists_digits {A J : Type} [AddCommGroup A] [Finite A] [Finite J] (b : ℕ) {F : Chain A}
    (hF : Antitone F) (h0 : F 0 = ⊤) :
    ∃ (c : Fin (b + 1) → ℕ) (e : Labels A J ≃ ∀ r, Fin (c r)),
      (∀ r, c r ∣ Nat.card A ^ Nat.card J) ∧ ∀ l ≤ b, ∀ x y,
        restrict (F l) x = restrict (F l) y ↔ ∀ r : Fin (b + 1), l ≤ r → e x r = e y r := by
  obtain ⟨c, e, hc, he⟩ := Flags.exists_digits b (G := Labels A J)
    (K := fun l => AddSubgroup.pi Set.univ fun _ => ann (F l))
    (fun _ _ h _ hx i hi => ann_anti (hF h) (hx i hi))
    (eq_bot_iff.mpr fun x hx => AddSubgroup.mem_bot.mpr (funext fun i => by
      have hi : x i ∈ ann (F 0) := hx i (Set.mem_univ i)
      rwa [h0, ann_top, AddSubgroup.mem_bot] at hi))
  refine ⟨c, e, fun r => ?_, fun l hl x y => ?_⟩
  · have hA : Nat.card (AddChar A ℂ) = Nat.card A := by
      let := Fintype.ofFinite A
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
    rw [← hA, ← Nat.card_fun]
    exact hc r
  · rw [restrict_eq, ← he l hl x y, AddSubgroup.mem_pi]
    simp

end
end SectionConjecture.LogBound.JointFlags

namespace SectionConjecture.LogBound.EndpointFlags.Cloud

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

open Tensor Schanuel Schanuel.Presentation Schanuel.Circuit
open TapTemplates (row)
open TapCoordinates (window)

variable {ι : Type} {W : ValuedEnvironment ι} {β : ChargeScale ι}

/-- **The digit coordinates of the taps of a cloud** (`blueprint/Proof-TemplateProducts.md` §1,
second and third paragraphs; trmean.tex 21–31). Take the taps `c.flag R σ ν j` of the test `j`
on the cloud `c` at the window with base zero, levels `0, …, N` and sites `(m + l u) z_k`. At each
index the chain of the test gives, by set sections (`JointFlags.exists_digits`), digits of the
characters of the register, grouped over the string positions. With the fibre of the label map
(`TapCoordinates.fibres`) and the modes as the remaining coordinates `Y`, they give digit
registers `D r` and a conversion `π` to the physical coordinates in which the full tests say
exactly: the digit `D r` agrees at zero and at every site `(m + l u) z_k` with `l ≤ r`, and `Y`
agrees at zero. The digits are warm: their sizes divide powers of the size of `Register Z K`, a
power of two allowed at the odd place (as in `TapDistances.allowed`), and they have finite rate
by the page bound `hr`. -/
theorem exists_digits {kd : DenseValueField} (c : Cloud b K C i ι)
    (R : ι → Central Z.shape K h d) (σ : ι → ℕ) (ν : ι → Request h d) (j : Test) (N : ℕ)
    (m u : ℝ) (z : ι → ℝ) (hz : ∀ k, |z k| ≤ W.eps k) {v₀ : ℝ}
    (hr : Tendsto (fun k => β.step k ^ 2 * Fintype.card (c.data k).positions.α) β.U (𝓝 v₀)) :
    ∃ (D : Fin (N + 1) → Safe (β.frost kd)) (Y : Safe (β.frost kd))
      (π : ∀ k, (row D ◇ Y).toReg k ≃ PhysicalWindows.active c k),
      (∀ r, (D r).Warm) ∧ ∀ k t (x y : (row D ◇ Y).toReg k),
        TapWindows.tested ((c.flag R σ ν j (window W N m u z hz)).flag k) t (π k x) (π k y) ↔
          (∀ r : Fin (N + 1), TapTemplates.digit m u r (z k) t (x.1 r) (y.1 r)) ∧
            (t = 0 → x.2 = y.2) := by
  have key (k : ι) : ∃ (cc : Fin (N + 1) → ℕ)
      (e : Labels (Register Z K) (c.data k).positions.α ≃ ∀ r, Fin (cc r)),
      (∀ r, cc r ∣ Nat.card (Register Z K) ^ Nat.card (c.data k).positions.α) ∧
      ∀ l ≤ N, ∀ x y, restrict (((R k).registers (σ k) (ν k)).reference j l) x =
          restrict (((R k).registers (σ k) (ν k)).reference j l) y ↔
        ∀ r : Fin (N + 1), l ≤ r → e x r = e y r :=
    JointFlags.exists_digits N (Registers.antitone_reference _ j) (Registers.reference_zero _ j)
  choose cc e hcc he using key
  have hpos (k : ι) (r : Fin (N + 1)) : 0 < cc k r := Fin.pos (e k 0 r)
  let Fib (k : ι) := (c.data k).indices.base ×
    (TapCoordinates.projection b (c.data k).positions.α K).ker
  have hfin (k : ι) : Finite (Fib k × c.sweep.modes k) := by
    have : Finite (Labels (Register Z K) (c.data k).positions.α × Fib k) :=
      Finite.of_equiv _ (TapCoordinates.fibres (c.data k).indices)
    have : Finite (Fib k) := Finite.prod_right (Labels (Register Z K) (c.data k).positions.α)
    infer_instance
  have hne (k : ι) : Nonempty (Fib k × c.sweep.modes k) := by
    obtain ⟨x⟩ := (c.data k).live
    exact ⟨((TapCoordinates.fibres (c.data k).indices x).2, Classical.arbitrary _)⟩
  let M (k : ι) := Nat.card (Fib k × c.sweep.modes k)
  have hM (k : ι) : 0 < M k := Nat.card_pos
  let eY (k : ι) : Fib k × c.sweep.modes k ≃ Fin (M k) := Finite.equivFin _
  let D (r : Fin (N + 1)) : Safe (β.frost kd) :=
    @Safe.mkOf _ _ (fun k => Fin (cc k r)) _ _ fun k => ⟨⟨0, hpos k r⟩⟩
  let Y : Safe (β.frost kd) := @Safe.mkOf _ _ (fun k => Fin (M k)) _ _ fun k => ⟨⟨0, hM k⟩⟩
  let π (k : ι) : (row D ◇ Y).toReg k ≃ PhysicalWindows.active c k :=
    ((e k).symm.prodCongr (eY k).symm).trans ((Equiv.prodAssoc _ _ _).symm.trans
      ((TapCoordinates.fibres (c.data k).indices).symm.prodCongr (Equiv.refl _)))
  have hπ (k : ι) (x : (row D ◇ Y).toReg k) :
      (c.data k).indices.read (π k x).1 = (e k).symm x.1 := by
    rw [← TapCoordinates.first]
    simp [π]
  have hL : (β.frost kd).fire.Allows (Nat.card (Register Z K)) := by
    obtain ⟨k₀, -⟩ := (Filter.Eventually.of_forall (f := (β.U : Filter ι))
      fun _ => True.intro).exists
    obtain ⟨n, hn⟩ := Alphabet.card (X := Register Z K)
    rw [hn]
    exact IntegralFrames.tame n (c.data k₀).final.odd
  refine ⟨D, Y, π, fun r => ?_, fun k t x y => ?_⟩
  · refine (Safe.hasRate_of_bound ((v₀ + 1) * Real.log (Nat.card (Register Z K))) ?_).warm hL
      fun k => ⟨Nat.card (c.data k).positions.α, by simpa [D] using hcc k r⟩
    filter_upwards [hr.eventually (ge_mem_nhds (lt_add_one v₀))] with k hk
    have hc : (cc k r : ℝ) ≤ (Nat.card (Register Z K) : ℝ) ^ Nat.card (c.data k).positions.α := by
      exact_mod_cast Nat.le_of_dvd (pow_pos Nat.card_pos _) (hcc k r)
    have hlog : Real.log (cc k r) ≤
        Nat.card (c.data k).positions.α * Real.log (Nat.card (Register Z K)) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast hpos k r) hc
    have hL0 : 0 ≤ Real.log (Nat.card (Register Z K)) :=
      Real.log_nonneg (by exact_mod_cast Nat.card_pos)
    rw [Nat.card_eq_fintype_card] at hlog
    change β.step k ^ 2 * Real.log (Fintype.card (Fin (cc k r))) ≤ _
    rw [Fintype.card_fin]
    calc β.step k ^ 2 * Real.log (cc k r)
        ≤ β.step k ^ 2 * (Fintype.card (c.data k).positions.α *
            Real.log (Nat.card (Register Z K))) := mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
      _ = β.step k ^ 2 * Fintype.card (c.data k).positions.α *
            Real.log (Nat.card (Register Z K)) := by ring
      _ ≤ (v₀ + 1) * Real.log (Nat.card (Register Z K)) := mul_le_mul_of_nonneg_right hk hL0
  · have key (l : Fin (N + 1)) :
        restrict (((R k).registers (σ k) (ν k)).reference j l) ((e k).symm x.1) =
          restrict (((R k).registers (σ k) (ν k)).reference j l) ((e k).symm y.1) ↔
        ∀ r : Fin (N + 1), (l : ℕ) ≤ r → x.1 r = y.1 r := by
      refine (he k l (Nat.le_of_lt_succ l.isLt) ((e k).symm x.1) ((e k).symm y.1)).trans ?_
      simp only [Equiv.apply_symm_apply]
    change ((t = 0 → π k x = π k y) ∧ ∀ l : Fin (N + 1), t = (m + l.val * u) * z k →
        restrict (((R k).registers (σ k) (ν k)).reference j l)
            ((c.data k).indices.read (π k x).1) =
          restrict (((R k).registers (σ k) (ν k)).reference j l)
            ((c.data k).indices.read (π k y).1)) ↔ _
    rw [hπ, hπ]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨fun r => ⟨fun ht => ?_, fun l hl ht => ?_⟩, fun ht => ?_⟩
      · rw [(π k).injective (h0 ht)]
      · exact (key ⟨l, lt_of_le_of_lt hl r.isLt⟩).mp (h1 ⟨l, lt_of_le_of_lt hl r.isLt⟩ ht) r hl
      · rw [(π k).injective (h0 ht)]
    · rintro ⟨h0, h1⟩
      refine ⟨fun ht => congrArg (π k) (Prod.ext (funext fun r => (h0 r).1 ht) (h1 ht)),
        fun l ht => (key l).mpr fun r hr => (h0 r).2 l hr ht⟩

end
end SectionConjecture.LogBound.EndpointFlags.Cloud
