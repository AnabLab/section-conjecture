import SectionConjecture.LogBound.ScanReading.Compiled
import SectionConjecture.LogBound.ScanReading.Clipping
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Phase
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixAction

/-!
# Two dials on the origin belt and the auxiliary compilation

Part of #2722 (part 2, carrying a moving shift through the native source). A real shift
`s` of the moving operand is produced by the compiled program itself, without changing its
bank or its common product of wires.

* `two_dials`: on a register of eventual size at least two, two diagonal gates (dials)
  with the balanced scores `(r, -r m / n)` and `(-r n / m, r)` have joined origin images
  equal to the origin shifted by `r ≥ 0`. This is `Matching.join` at the origin, since the
  pointwise maximum of the two scores is the constant `r`.
* `dialTerm`, `dialGates`: every leaf `(b, t)` of a term becomes the join of two leaves at
  `t - C`, gated by the two dials before the old gate `V b`.
* `read_dialled`: on a product `cellO W B ⊠ x`, whenever the dials join to the shift
  by `C + s`, the dialled term reads the old term shifted by `s`.
* `Compiled.dialled`: the auxiliary compilation with the same bank, the same product
  and the unchanged reference term, the moving upper shift raised by `s`.
* `dist_shift_le`: the shift costs at most `|s|` against any moving target.
-/

namespace SectionConjecture.LogBound.ScanReading

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Circuit
open Schanuel.ShiftedLattice Filter
open scoped Kronecker Classical

namespace Dials

section Scores

variable {Y : Type} [Fintype Y]

/-- A sum of a two-valued function over the coordinates. -/
theorem sum_ite_mem (t : Finset Y) (x y : ℝ) :
    ∑ j, (if j ∈ t then x else y) =
      t.card * x + ((Fintype.card Y - t.card : ℕ) : ℝ) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_univ_sdiff, nsmul_eq_mul, nsmul_eq_mul]

/-- Half of the coordinates, rounded down. -/
def halfCoords (Y : Type) [Fintype Y] : Finset Y :=
  (Finset.exists_subset_card_eq (s := (Finset.univ : Finset Y)) (n := Fintype.card Y / 2)
    (by simpa using Nat.div_le_self _ 2)).choose

theorem card_half : (halfCoords Y).card = Fintype.card Y / 2 :=
  (Finset.exists_subset_card_eq (s := (Finset.univ : Finset Y)) (n := Fintype.card Y / 2)
    (by simpa using Nat.div_le_self _ 2)).choose_spec.2

/-- The size of the half. -/
abbrev lower (Y : Type) [Fintype Y] : ℝ := ((Fintype.card Y / 2 : ℕ) : ℝ)

/-- The size of the complement of the half. -/
abbrev upper (Y : Type) [Fintype Y] : ℝ := ((Fintype.card Y - Fintype.card Y / 2 : ℕ) : ℝ)

/-- The first balanced score: `r` on the half, `-r m / n` off it. -/
def scoreOne (Y : Type) [Fintype Y] (r : ℝ) (j : Y) : ℝ :=
  if j ∈ halfCoords Y then r else -(r * lower Y / upper Y)

/-- The second balanced score: `-r n / m` on the half, `r` off it. -/
def scoreTwo (Y : Type) [Fintype Y] (r : ℝ) (j : Y) : ℝ :=
  if j ∈ halfCoords Y then -(r * upper Y / lower Y) else r

theorem max_scores {r : ℝ} (hr : 0 ≤ r) (j : Y) : max (scoreOne Y r j) (scoreTwo Y r j) = r := by
  have h1 : 0 ≤ r * lower Y / upper Y := by positivity
  have h2 : 0 ≤ r * upper Y / lower Y := by positivity
  unfold scoreOne scoreTwo
  split_ifs
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith)

/-- The sizes of the two parts when there are at least two coordinates. -/
theorem sizes (h : 2 ≤ Fintype.card Y) :
    1 ≤ lower Y ∧ lower Y ≤ upper Y ∧ upper Y ≤ 2 * lower Y ∧
      (Fintype.card Y : ℝ) = lower Y + upper Y := by
  have a : 1 ≤ Fintype.card Y / 2 := (Nat.le_div_iff_mul_le two_pos).mpr (by omega)
  have b : Fintype.card Y / 2 ≤ Fintype.card Y - Fintype.card Y / 2 := by omega
  have c : Fintype.card Y - Fintype.card Y / 2 ≤ 2 * (Fintype.card Y / 2) := by omega
  have d : Fintype.card Y / 2 ≤ Fintype.card Y := Nat.div_le_self _ 2
  refine ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c, ?_⟩
  rw [lower, upper, Nat.cast_sub d]
  ring

theorem sum_scoreOne (h : 2 ≤ Fintype.card Y) (r : ℝ) : ∑ j, scoreOne Y r j = 0 := by
  obtain ⟨hm, hmn, -, -⟩ := sizes h
  have hn : upper Y ≠ 0 := by linarith
  simp only [scoreOne]
  rw [sum_ite_mem, card_half]
  field_simp
  ring

theorem sum_scoreTwo (h : 2 ≤ Fintype.card Y) (r : ℝ) : ∑ j, scoreTwo Y r j = 0 := by
  obtain ⟨hm, -, -, -⟩ := sizes h
  have hm' : lower Y ≠ 0 := by linarith
  simp only [scoreTwo]
  rw [sum_ite_mem, card_half]
  field_simp
  ring

theorem sum_sq_scoreOne (h : 2 ≤ Fintype.card Y) (r : ℝ) :
    ∑ j, scoreOne Y r j ^ 2 ≤ 3 * r ^ 2 * Fintype.card Y := by
  obtain ⟨hm, hmn, hnm, hN⟩ := sizes h
  have hn : 0 < upper Y := by linarith
  have e : upper Y * (-(r * lower Y / upper Y)) ^ 2 = r ^ 2 * lower Y * (lower Y / upper Y) := by
    field_simp
  have q : lower Y / upper Y ≤ 1 := (div_le_one hn).mpr hmn
  have r2 : 0 ≤ r ^ 2 * lower Y := by positivity
  simp only [scoreOne, apply_ite (· ^ 2)]
  rw [sum_ite_mem, card_half, e, hN]
  nlinarith [mul_le_mul_of_nonneg_left q r2, sq_nonneg r]

theorem sum_sq_scoreTwo (h : 2 ≤ Fintype.card Y) (r : ℝ) :
    ∑ j, scoreTwo Y r j ^ 2 ≤ 3 * r ^ 2 * Fintype.card Y := by
  obtain ⟨hm, hmn, hnm, hN⟩ := sizes h
  have hm' : 0 < lower Y := by linarith
  have e : lower Y * (-(r * upper Y / lower Y)) ^ 2 = r ^ 2 * upper Y * (upper Y / lower Y) := by
    field_simp
  have q : upper Y / lower Y ≤ 2 := (div_le_iff₀ hm').mpr (by linarith)
  have r2 : 0 ≤ r ^ 2 * upper Y := by positivity
  simp only [scoreTwo, apply_ite (· ^ 2)]
  rw [sum_ite_mem, card_half, e, hN]
  nlinarith [mul_le_mul_of_nonneg_left q r2, sq_nonneg r]

end Scores

section Admissible

variable {ι : Type} {U : Filter ι} {A : Frame ι}

/-- A score with eventually zero sum and eventually bounded sum of squares is admissible. -/
theorem admissible_of_sums {s : ∀ i, A i → ℝ} {K : ℝ}
    (h : ∀ᶠ i in U, 2 ≤ Fintype.card (A i) ∧ ∑ j, s i j = 0 ∧
      ∑ j, s i j ^ 2 ≤ K * Fintype.card (A i)) :
    MatrixIso.Admissible U A s where
  center := by
    refine tendsto_const_nhds.congr' (h.mono fun i hi => ?_)
    show (0 : ℝ) = Finset.univ.expect fun j => s i j
    rw [Finset.expect_eq_sum_div_card, hi.2.1, zero_div]
  bdd := ⟨K, h.mono fun i hi => by
    have hN : (0 : ℝ) < Fintype.card (A i) := by exact_mod_cast (by omega : 0 < _)
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_le_iff₀ hN]
    exact hi.2.2⟩

theorem admissible_one (hA : ∀ᶠ i in U, 2 ≤ Fintype.card (A i)) (r : ℝ) :
    MatrixIso.Admissible U A (fun i => scoreOne (A i) r) :=
  admissible_of_sums (K := 3 * r ^ 2) (hA.mono fun _ hi =>
    ⟨hi, sum_scoreOne hi r, sum_sq_scoreOne hi r⟩)

theorem admissible_two (hA : ∀ᶠ i in U, 2 ≤ Fintype.card (A i)) (r : ℝ) :
    MatrixIso.Admissible U A (fun i => scoreTwo (A i) r) :=
  admissible_of_sums (K := 3 * r ^ 2) (hA.mono fun _ hi =>
    ⟨hi, sum_scoreTwo hi r, sum_sq_scoreTwo hi r⟩)

end Admissible

end Dials

open Dials

variable {ι : Type} {W : Env ι} [Presentation.Sound]

/-- The two dials of a register of eventual size at least two, indexed by `Bool`. -/
def dials (B : ThermalReg W.thermalScale)
    (hB : ∀ᶠ i in W.thermalScale.U, 2 ≤ Fintype.card (B i)) (r : ℝ) : Bool → B ⇝ B
  | false => MatrixIso.dial B (admissible_one hB r)
  | true => MatrixIso.dial B (admissible_two hB r)

/-- The two-dial lemma: the dials of the balanced scores `(r, -r m / n)` and `(-r n / m, r)`
join the origin images to the origin shifted by `r ≥ 0`. -/
theorem two_dials (B : ThermalReg W.thermalScale)
    (hB : ∀ᶠ i in W.thermalScale.U, 2 ≤ Fintype.card (B i)) {r : ℝ} (hr : 0 ≤ r) :
    (dials B hB r false).enter (cellO W B) ⊔ (dials B hB r true).enter (cellO W B) =
      shift (cellO W B) r := by
  apply Cell.ext
  have h := (MatrixIso.matching_origin B).join (MatrixIso.Admissible.zero _ _)
    (admissible_one hB r) (admissible_two hB r) r 0 0
    (fun i j => by simpa using (max_scores hr j).symm)
  rw [MatrixIso.dial_zero, MatrixIso.act_id, shift_zero, shift_zero] at h
  exact h.symm

/-- Charging the moving shift: a shift by `s` costs at most `|s|` in distance to any target. -/
theorem dist_shift_le {R : ThermalReg W.thermalScale} (y z : Cell W R) (s : ℝ) :
    dist (shift y s) z ≤ dist y z + |s| :=
  (dist_triangle _ y _).trans_eq (by rw [dist_shift_self, add_comm])

variable [HasCellAction]

/-- The action on cells is the [S] action, for any gate. -/
theorem enter_eq_run {A A' : ThermalReg W.thermalScale} (q : A ⇝ A') (x : Cell W A) :
    q.enter x = run q x := Cell.ext (Cell.run_val q x).symm

variable {α : Type}

/-- Replace every leaf `(b, t)` by the join of two leaves at `t - C`, tagged by the two dials.
The old tags remain free for an unchanged reference term. -/
def dialTerm (C : ℝ) : Term α → Term (α ⊕ Bool × α)
  | .leaf b t => .sup (.leaf (.inr (false, b)) (t - C)) (.leaf (.inr (true, b)) (t - C))
  | .sup u v => .sup (dialTerm C u) (dialTerm C v)
  | .inf u v => .inf (dialTerm C u) (dialTerm C v)

variable {B X : ThermalReg W.thermalScale}

/-- The leaf gates of the auxiliary compilation: on a dialled tag, the dial acts on the
belt factor before the old gate. -/
def dialGates (V : α → (B ◇ X) ⇝ (B ◇ X)) (d : Bool → B ⇝ B) :
    α ⊕ Bool × α → (B ◇ X) ⇝ (B ◇ X)
  | .inl b => V b
  | .inr (i, b) => (d i ⨷ idG) ⨟ V b

omit [HasCellAction] in
/-- The unchanged reference term reads the same at the auxiliary leaves. -/
theorem read_inl (V : α → (B ◇ X) ⇝ (B ◇ X)) (d : Bool → B ⇝ B) (g : Cell W (B ◇ X))
    (v : Term α) :
    (v.map Sum.inl).read (fun a => (dialGates V d a).enter g) =
      v.read (fun a => (V a).enter g) :=
  Term.interp_map ..

/-- One dialled leaf: the two dialled gates at `t - C` join to the old leaf at `t + s`. -/
theorem leaf_dialled (V : α → (B ◇ X) ⇝ (B ◇ X)) (d : Bool → B ⇝ B) (x : Cell W X)
    {C s : ℝ}
    (hd : (d false).enter (cellO W B) ⊔ (d true).enter (cellO W B) = shift (cellO W B) (C + s))
    (b : α) (t : ℝ) :
    shift ((dialGates V d (.inr (false, b))).enter (cellO W B ⊠ x)) (t - C) ⊔
        shift ((dialGates V d (.inr (true, b))).enter (cellO W B ⊠ x)) (t - C) =
      shift (shift ((V b).enter (cellO W B ⊠ x)) t) s := by
  simp only [dialGates, enter_eq_run] at hd ⊢
  rw [run_seq, run_seq, run_par, run_par, run_id, ← shift_sup, ← LatticeAction.run_sup,
    ← LatticeAction.sup_pack, hd, LatticeAction.shift_pack, LatticeAction.run_shift,
    shift_shift, shift_shift]
  congr 1
  ring

/-- The dialled term reads the old term shifted by `s`, on the product `cellO W B ⊠ x`. -/
theorem read_dialled (V : α → (B ◇ X) ⇝ (B ◇ X)) (d : Bool → B ⇝ B) (x : Cell W X)
    {C s : ℝ}
    (hd : (d false).enter (cellO W B) ⊔ (d true).enter (cellO W B) = shift (cellO W B) (C + s))
    (u : Term α) :
    (dialTerm C u).read (fun a => (dialGates V d a).enter (cellO W B ⊠ x)) =
      shift (u.read fun a => (V a).enter (cellO W B ⊠ x)) s := by
  induction u with
  | leaf b t => exact leaf_dialled V d x hd b t
  | sup u v hu hv =>
    exact (congrArg₂ (· ⊔ ·) hu hv).trans (shift_sup _ _ _).symm
  | inf u v hu hv =>
    exact (congrArg₂ (· ⊓ ·) hu hv).trans (shift_inf _ _ _).symm

variable {u v : Term α}

/-- The auxiliary compilation for a moving shift `s`: the same bank, gates dialled on the
moving term, the same common product `cellO W B ⊠ x`, the unchanged reference term, and the
moving upper shift raised by `s`. -/
def Compiled.dialled (A : Compiled W (B ◇ X) u v) (x : Cell W X) (hx : A.g = cellO W B ⊠ x)
    (d : Bool → B ⇝ B) (C s : ℝ)
    (hd : (d false).enter (cellO W B) ⊔ (d true).enter (cellO W B) = shift (cellO W B) (C + s)) :
    Compiled W (B ◇ X) (dialTerm C u) (v.map Sum.inl) where
  bank := A.bank
  mild := A.mild
  V := dialGates A.V d
  r b := bif b then A.r true else A.r false + s
  g := A.g
  hg := A.hg
  left := by
    have h := shift_mono_left s A.left
    beta_reduce at h
    rw [shift_shift] at h
    change _ ≤ shift A.g (A.r false + s)
    rw [hx] at h ⊢
    rw [read_dialled A.V d x hd]
    exact h
  right := by
    rw [read_inl]
    exact A.right

/-- The auxiliary output on the moving term is the old output shifted by `s`. -/
theorem Compiled.dialled_left (A : Compiled W (B ◇ X) u v) (x : Cell W X)
    (hx : A.g = cellO W B ⊠ x) (d : Bool → B ⇝ B) (C s : ℝ)
    (hd : (d false).enter (cellO W B) ⊔ (d true).enter (cellO W B) = shift (cellO W B) (C + s)) :
    (dialTerm C u).read (fun a => ((A.dialled x hx d C s hd).V a).enter (A.dialled x hx d C s hd).g)
      = shift (u.read fun a => (A.V a).enter A.g) s := by
  change (dialTerm C u).read (fun a => (dialGates A.V d a).enter A.g) = _
  rw [hx]
  exact read_dialled A.V d x hd u

/-- The auxiliary output on the reference term is the old one. -/
theorem Compiled.dialled_right (A : Compiled W (B ◇ X) u v) (x : Cell W X)
    (hx : A.g = cellO W B ⊠ x) (d : Bool → B ⇝ B) (C s : ℝ)
    (hd : (d false).enter (cellO W B) ⊔ (d true).enter (cellO W B) = shift (cellO W B) (C + s)) :
    (v.map Sum.inl).read
        (fun a => ((A.dialled x hx d C s hd).V a).enter (A.dialled x hx d C s hd).g) =
      v.read fun a => (A.V a).enter A.g :=
  read_inl A.V d A.g v

/-- With the two dials of `two_dials` at `r = C + s`, for any `|s| ≤ C`: the auxiliary
compilation exists on any register `B` of eventual size at least two. -/
theorem Compiled.exists_dialled (A : Compiled W (B ◇ X) u v) (x : Cell W X)
    (hx : A.g = cellO W B ⊠ x) (hB : ∀ᶠ i in W.thermalScale.U, 2 ≤ Fintype.card (B i))
    {C s : ℝ} (hs : |s| ≤ C) :
    ∃ A' : Compiled W (B ◇ X) (dialTerm C u) (v.map Sum.inl),
      A'.g = A.g ∧ A'.r false = A.r false + s ∧ A'.r true = A.r true ∧
      (dialTerm C u).read (fun a => (A'.V a).enter A'.g) =
        shift (u.read fun a => (A.V a).enter A.g) s ∧
      (v.map Sum.inl).read (fun a => (A'.V a).enter A'.g) = v.read fun a => (A.V a).enter A.g :=
  have hr : 0 ≤ C + s := by linarith [neg_abs_le s]
  have hd := two_dials B hB hr
  ⟨A.dialled x hx _ C s hd, rfl, rfl, rfl, A.dialled_left x hx _ C s hd,
    A.dialled_right x hx _ C s hd⟩

end
end SectionConjecture.LogBound.ScanReading
