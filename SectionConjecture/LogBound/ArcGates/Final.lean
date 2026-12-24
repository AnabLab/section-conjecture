import SectionConjecture.LogBound.ArcGates.Gate
import SectionConjecture.LogBound.ArcGates.Mid
import SectionConjecture.LogBound.FullRows.Interface

/-!
# The two final arc gates

trchoice §23.1 item 3 and Lemma 23.1 (`lem:cost4`, `fxgrid.tex` l.129–171; `pocode.tex` §18.6):
the two final arc gates are the Taylor gates of the arc frame from `w₀ = 2` to
`w_mid = 1 + θ − t` (`T₁`) and from `w_mid` to `1` (`T₂`).

* The centres: `twoCentre c₂` (`c₂^N = 2`), `midCentre e t N θ ρ` (`ρ^N = 1 + θ`, root
  `ρ (1 − t/(1+θ))^{1/N}` of `Mid.lean`) and `oneCentre`, with values `2`, `w_mid`, `1`
  (`twoCentre_pow`, `midCentre_pow`, `oneCentre_pow`).
* `arcGateUnit p q`: the gate `T_{pq}` as a unit, with inverse the gate back
  (`arcGate_inv`). For one fixed frame (one code `P`, `mon`, `deg` and one mode register `Λ`)
  the gates compose: `T_{qr} T_{pq} = T_{pr}` (`arcGate_trans`). In `pocode.tex` l.98–105 the
  second step adds `B_f` to the code of the first, so `T₁` and `T₂` have different frames: they
  are stored separately, sharing the middle root `midCentre e t N θ ρ` and the translation `T`
  (`stored_arcGates` in `Monomials.lean`), and `T₂ T₁` is not one gate `T_{2→1}`: it contains
  the change of code at the middle marking.
* `stored_arcGate`: over every number field `K` containing the coefficients, the gate is
  `FullRows.Stored` (interface of #1441) for every budget whose slopes pay for the marked roots
  and the centres at every place and whose offsets dominate `arcGateCost` for the gate and for its
  inverse. There is no pole.
* `stored_arcGateOne`, `stored_arcGateTwo`: the same for `T₁` and `T₂` with the costs of the
  three centres made explicit. The slope in `t` must pay `10 · wild v N + log ‖(1+θ)⁻¹‖_v`.
* At the chosen odd prime, where `N` is a power of two and `2`, `1 + θ`, `ρ`, `c₂` are units:
  the slope required in `t` is zero (`slope_wMid_eq_zero`), and the offsets of the gates vanish
  (`arcGateCost_eq_zero`, `arcGateCost_one_eq_zero`, `arcGateCost_two_eq_zero`). This is the
  last assertion of `lem:cost4`: the new large powers add zero slope at the chosen prime.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open ScalarGates
open Equiv (Perm)

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {N : ℕ} [NeZero N]
  {A Λ : Type} [Fintype A] [DecidableEq A] [Fintype Λ] [DecidableEq Λ]

/-! ### The three centres -/

omit [Fintype L] [CharZero K] in
/-- The centre `w₀ = 2`, with the constant root `c₂`. -/
def twoCentre (c₂ : K) (hc₂ : c₂ ≠ 0) : ArcCentre L K :=
  ⟨constUnit c₂ hc₂, aground_constUnit c₂ hc₂, aground_constUnit_inv c₂ hc₂⟩

omit [Fintype L] [CharZero K] in
/-- The centre `w₀ = 1`. -/
def oneCentre : ArcCentre L K :=
  ⟨1, aground_one, by simpa using (aground_one : Aground (1 : Puiseux L K))⟩

theorem wMidRoot_inv_val [DecidableEq L] (e : L → ℕ+) (t : L) (N : ℕ) (θ ρ : K) (hρ : ρ ≠ 0) :
    (↑(wMidRoot e t N θ ρ hρ)⁻¹ : Puiseux L K) =
      HahnSeries.C ρ⁻¹ * (↑(Puiseux.radical N (midSmall e t θ))⁻¹ : Puiseux L K) := by
  rw [wMidRoot, mul_inv, Units.val_mul]
  have hC : ((Units.map (HahnSeries.C : K →+* Puiseux L K).toMonoidHom (Units.mk0 ρ hρ))⁻¹ :
      (Puiseux L K)ˣ).val = HahnSeries.C ρ⁻¹ := by
    rw [← map_inv, Units.coe_map, Units.val_inv_eq_inv_val, Units.val_mk0]
    rfl
  rw [hC]

/-- The centre `w₀ = w_mid = 1 + θ − t`, with the root `ρ (1 − t/(1+θ))^{1/N}`. -/
def midCentre [DecidableEq L] (e : L → ℕ+) (t : L) (N : ℕ) (θ ρ : K) (hρ : ρ ≠ 0) :
    ArcCentre L K where
  root := wMidRoot e t N θ ρ hρ
  aground := by
    rw [wMidRoot_val]
    exact (aground_C ρ).mul (by simpa using radical_aground N (midSmall e t θ) 1)
  aground_inv := by
    rw [wMidRoot_inv_val]
    exact (aground_C _).mul (by simpa using radical_aground N (midSmall e t θ) (-1))

omit [Fintype L] [CharZero K] [NeZero N] in
theorem twoCentre_pow {c₂ : K} (hc₂ : c₂ ≠ 0) (h2 : c₂ ^ N = 2) :
    (((twoCentre (L := L) c₂ hc₂).root ^ N : (Puiseux L K)ˣ) : Puiseux L K) = 2 := by
  rw [Units.val_pow_eq_pow_val, twoCentre, constUnit_val, ← map_pow, h2, map_ofNat]

theorem midCentre_pow [DecidableEq L] (e : L → ℕ+) (t : L) {θ ρ : K} (hρ : ρ ≠ 0)
    (hN : ρ ^ N = 1 + θ) :
    (((midCentre e t N θ ρ hρ).root ^ N : (Puiseux L K)ˣ) : Puiseux L K) = wMid e t θ := by
  rw [Units.val_pow_eq_pow_val]
  exact wMidRoot_pow e t N θ ρ hρ hN

omit [Fintype L] [CharZero K] [NeZero N] in
theorem oneCentre_pow :
    (((oneCentre (L := L) (K := K)).root ^ N : (Puiseux L K)ˣ) : Puiseux L K) = 1 := by
  simp [oneCentre]

/-! ### The gates as units -/

/-- The arc gate `T_{pq}` as a unit; its inverse is the gate back. -/
def arcGateUnit (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {P : (A × ZMod N → ZMod N) → Perm Λ} (hP : ∀ d d', P (d + d') = P d * P d')
    {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d')
    (mon : A → Puiseux L K) (deg : A → ℕ) (p q : ArcCentre L K) :
    Matrix.GeneralLinearGroup (Λ × Fin D) (Puiseux L K) where
  val := arcGate D ζ P T mon deg p q
  inv := arcGate D ζ P T mon deg q p
  val_inv := arcGate_inv D hζ hP hT mon deg q p
  inv_val := arcGate_inv D hζ hP hT mon deg p q

/-! ### Stored over a number field -/

omit [CharZero K] [NeZero N] [Fintype A] [DecidableEq A] [Fintype Λ] [DecidableEq Λ] in
/-- Per-place costs with a common pole give the coefficient budget. -/
theorem full_of_quote [NumberField K] {X Y : Type} [Fintype X] [Fintype Y] {e : L → ℕ+}
    {s : GrowthBudget K e} {M : Matrix X Y (Puiseux L K)}
    {B : (v : Option Nat.Primes) → (K →+* completedAt v) → ℝ}
    (H : ∀ v σ, Quote e v σ (s.h v σ) 0 (B v σ) M) (hb : ∀ v σ, B v σ ≤ s.b v σ) :
    s.Full M :=
  ⟨(H none (Classical.choice (inferInstance : Nonempty (K →+* ℂ)))).pole.mono s.m_nonneg,
    fun v σ => ((H v σ).mono le_rfl (s.h_nonneg v σ) s.m_nonneg (hb v σ)).bulk⟩

section Stored

variable [NumberField K] (φ : K →+* qbar) {e : L → ℕ+}
  (s : GrowthBudget K e) (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
  {P : (A × ZMod N → ZMod N) → Perm Λ} (hP : ∀ d d', P (d + d') = P d * P d')
  {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d') (d : ℕ)
  (hdiff : ∀ χ, projector ζ P χ ≠ 0 →
    ∀ a, Radicals.cyclicDifference^[d] (fun b => χ (a, b)) = 0)
  {mon : A → Puiseux L K} {deg : A → ℕ} (hmon : ∀ a, Based (mon a))
  {β : (v : Option Nat.Primes) → (K →+* completedAt v) → A → ℝ}
  (Hmon : ∀ v σ a, Bill e v σ (s.h v σ) 0 (β v σ a) (mon a))
include hζ hdiff hmon Hmon

/-- **The arc gate is stored.** If at every place the `w₀`-free parts of the marked roots and
the roots of both centres (and their inverses) have offsets paid by the slopes of the budget,
with `offset(mon m) + deg m · (offset(c) + 𝟙_{v|∞}/N) ≤ rootCost v N d` at both centres, and
the offsets of the budget dominate `arcGateCost` for the gate and for the gate back, then the
gate is `FullRows.Stored` over `K`. -/
theorem stored_arcGate (p q : ArcCentre L K)
    {bp bp' bq bq' : (v : Option Nat.Primes) → (K →+* completedAt v) → ℝ}
    (Hp : ∀ v σ, Bill e v σ (s.h v σ) 0 (bp v σ) (p.root : Puiseux L K))
    (Hp' : ∀ v σ, Bill e v σ (s.h v σ) 0 (bp' v σ) ((p.root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (Hq : ∀ v σ, Bill e v σ (s.h v σ) 0 (bq v σ) (q.root : Puiseux L K))
    (Hq' : ∀ v σ, Bill e v σ (s.h v σ) 0 (bq' v σ) ((q.root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (hβp : ∀ v σ a, β v σ a + deg a * (bp v σ + infinity v / N) ≤ rootCost v N d)
    (hβq : ∀ v σ a, β v σ a + deg a * (bq v σ + infinity v / N) ≤ rootCost v N d)
    (hb : ∀ v σ, arcGateCost v N A D (10 * wild v N) (bp' v σ) (bq v σ) ≤ s.b v σ)
    (hb' : ∀ v σ, arcGateCost v N A D (10 * wild v N) (bq' v σ) (bp v σ) ≤ s.b v σ) :
    FullRows.Stored φ s (upU φ (arcGateUnit D hζ hP hT mon deg p q)) := by
  refine FullRows.Stored.of_carries ⟨full_of_quote (fun v σ => ?_) hb,
    full_of_quote (fun v σ => ?_) hb'⟩
  · exact quote_arcGate hζ d hdiff T D hmon (Hmon v σ) le_rfl (Hp v σ) (Hp' v σ) (Hq v σ)
      (hβp v σ) (hβq v σ)
  · exact quote_arcGate hζ d hdiff T D hmon (Hmon v σ) le_rfl (Hq v σ) (Hq' v σ) (Hp v σ)
      (hβq v σ) (hβp v σ)

variable [DecidableEq L] {t : L} {θ ρ c₂ : K} (hρ : ρ ≠ 0) (h1 : 1 + θ ≠ 0) (hc₂ : c₂ ≠ 0)
  (ht : ∀ v σ, 10 * wild v N + log ‖σ (1 + θ)⁻¹‖ ≤ s.h v σ t)
include h1 ht

/-- **`T₁` is stored**: the gate from `w₀ = 2` to `w₀ = 1 + θ − t`. -/
theorem stored_arcGateOne
    (hβ2 : ∀ v σ a, β v σ a + deg a * (log ‖σ c₂‖ + infinity v / N) ≤ rootCost v N d)
    (hβm : ∀ v σ a,
      β v σ a + deg a * (log ‖σ ρ‖ + infinity v / N + infinity v / N) ≤ rootCost v N d)
    (hb : ∀ v σ, arcGateCost v N A D (10 * wild v N) (log ‖σ c₂⁻¹‖)
      (log ‖σ ρ‖ + infinity v / N) ≤ s.b v σ)
    (hb' : ∀ v σ, arcGateCost v N A D (10 * wild v N) (log ‖σ ρ⁻¹‖ + infinity v / N)
      (log ‖σ c₂‖) ≤ s.b v σ) :
    FullRows.Stored φ s
      (upU φ (arcGateUnit D hζ hP hT mon deg (twoCentre c₂ hc₂) (midCentre e t N θ ρ hρ))) :=
  stored_arcGate φ s D hζ hP hT d hdiff hmon Hmon _ _
    (fun _ _ => (bill_constUnit c₂ hc₂).1) (fun _ _ => (bill_constUnit c₂ hc₂).2)
    (fun v σ => (bill_wMidRoot N θ ρ hρ h1 (ht v σ)).1)
    (fun v σ => (bill_wMidRoot N θ ρ hρ h1 (ht v σ)).2) hβ2 hβm hb hb'

/-- **`T₂` is stored**: the gate from `w₀ = 1 + θ − t` to `w₀ = 1`. -/
theorem stored_arcGateTwo
    (hβ1 : ∀ v σ a, β v σ a + deg a * (0 + infinity v / N) ≤ rootCost v N d)
    (hβm : ∀ v σ a,
      β v σ a + deg a * (log ‖σ ρ‖ + infinity v / N + infinity v / N) ≤ rootCost v N d)
    (hb : ∀ v σ, arcGateCost v N A D (10 * wild v N) (log ‖σ ρ⁻¹‖ + infinity v / N) 0 ≤
      s.b v σ)
    (hb' : ∀ v σ, arcGateCost v N A D (10 * wild v N) 0 (log ‖σ ρ‖ + infinity v / N) ≤
      s.b v σ) :
    FullRows.Stored φ s
      (upU φ (arcGateUnit D hζ hP hT mon deg (midCentre e t N θ ρ hρ) oneCentre)) := by
  have H1 : ∀ v (σ : K →+* completedAt v), Bill e v σ (s.h v σ) 0 0
      ((oneCentre (L := L) (K := K)).root : Puiseux L K) := fun v σ => by
    simpa [oneCentre] using (bill_one (e := e) (v := v) (σ := σ) (h := s.h v σ))
  have H1' : ∀ v (σ : K →+* completedAt v), Bill e v σ (s.h v σ) 0 0
      (((oneCentre (L := L) (K := K)).root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) := fun v σ => by
    simpa [oneCentre] using (bill_one (e := e) (v := v) (σ := σ) (h := s.h v σ))
  exact stored_arcGate φ s D hζ hP hT d hdiff hmon Hmon _ _
    (fun v σ => (bill_wMidRoot N θ ρ hρ h1 (ht v σ)).1)
    (fun v σ => (bill_wMidRoot N θ ρ hρ h1 (ht v σ)).2) H1 H1' hβm hβ1 hb hb'

end Stored

/-! ### Zero cost at the chosen prime -/

omit [Fintype L] [CharZero K] [DecidableEq A] in
/-- At a finite place not dividing `N`, the gate costs nothing once the root offsets are
nonpositive. -/
theorem arcGateCost_eq_zero {p : Nat.Primes} (hN : ¬ p.val ∣ N) (D : ℕ) {bp' bq : ℝ}
    (hbp' : bp' ≤ 0) (hbq : bq ≤ 0) :
    arcGateCost (some p) N A D (10 * wild (some p) N) bp' bq = 0 := by
  have hw : wild (some p) N = 0 := LocalEstimates.Facet.wild_coprime hN
  have hinf : infinity (some p) = 0 := by simp [infinity]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hs : (N : ℝ) * (bq + bp') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN0 (by linarith)
  simp only [arcGateCost, frameCost, cycCost, transCost, projCost, zCost, gapCost, hw, hinf,
    reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_div, max_eq_left hbq,
    max_eq_left hbp', max_eq_right hs]

omit [Fintype L] [CharZero K] [DecidableEq A] in
/-- `T₁` and its inverse cost nothing at the chosen odd prime when `c₂` and `ρ` are units
there. -/
theorem arcGateCost_one_eq_zero {p : Nat.Primes} (hN : ¬ p.val ∣ N) (D : ℕ)
    {σ : K →+* completedAt (some p)} {c₂ ρ : K} (h2 : ‖σ c₂‖ = 1) (hρ : ‖σ ρ‖ = 1) :
    arcGateCost (some p) N A D (10 * wild (some p) N) (log ‖σ c₂⁻¹‖)
        (log ‖σ ρ‖ + infinity (some p) / N) = 0 ∧
      arcGateCost (some p) N A D (10 * wild (some p) N) (log ‖σ ρ⁻¹‖ + infinity (some p) / N)
        (log ‖σ c₂‖) = 0 := by
  have hinf : infinity (some p) = 0 := by simp [infinity]
  refine ⟨arcGateCost_eq_zero hN D ?_ ?_, arcGateCost_eq_zero hN D ?_ ?_⟩ <;>
    simp [map_inv₀, norm_inv, h2, hρ, hinf]

omit [Fintype L] [CharZero K] [DecidableEq A] in
/-- `T₂` and its inverse cost nothing at the chosen odd prime when `ρ` is a unit there. -/
theorem arcGateCost_two_eq_zero {p : Nat.Primes} (hN : ¬ p.val ∣ N) (D : ℕ)
    {σ : K →+* completedAt (some p)} {ρ : K} (hρ : ‖σ ρ‖ = 1) :
    arcGateCost (some p) N A D (10 * wild (some p) N) (log ‖σ ρ⁻¹‖ + infinity (some p) / N)
        0 = 0 ∧
      arcGateCost (some p) N A D (10 * wild (some p) N) 0
        (log ‖σ ρ‖ + infinity (some p) / N) = 0 := by
  have hinf : infinity (some p) = 0 := by simp [infinity]
  refine ⟨arcGateCost_eq_zero hN D ?_ le_rfl, arcGateCost_eq_zero hN D le_rfl ?_⟩ <;>
    simp [map_inv₀, norm_inv, hρ, hinf]

end

end SectionConjecture.LogBound.ArcGates
