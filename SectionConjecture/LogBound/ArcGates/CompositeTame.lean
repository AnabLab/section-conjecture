import SectionConjecture.LogBound.ArcGates.CompositeEval
import SectionConjecture.LogBound.ArcGates.Final

/-!
# The two final arc steps at a tame place, with the shared middle endpoint

`Proof-LastGates.md` §§3–4 and Lemma 23.1 (`lem:cost4`): the data of `ArcGates.CompositeEval`
(`ArcStepAligned`, the routes `A`, `B` with `A.right = B.left`) from the per-place costs and
from the endpoint at the end of the `J` steps.

* `ArcStepAligned.of_bill`: at a tame place (`wild v n = 0`), the convergence of the frame roots,
  the sheet radicals and the small-argument conditions at both ends follow from the per-place
  costs of the frames, strictly inside the polydisc of the slopes (as in
  `arcGate_basic_of_bill`). What is left is the alignment: generator, moving roots at the two
  centres and marked monomials. `sheet_of_bill` is the sheet radical at one end.
* `eval_wMid`, `eval_midCentre_pow`: at `t = θ` (`z_t ^ e_t = σ θ`) the middle value
  `w_mid = 1 + θ - t` evaluates to `1`, so the evaluated middle root `ρ (1 - t/(1+θ))^{1/N}` is
  an `N`-th root of unity (`midCentre_pow`). It need not be `1`.
* `rerooted`, `middleRoute`, `finalRoute`: from the endpoint `a` at the end of the `J` steps
  (values `x`), the first step's route `A = Route.arrange a m` to the middle endpoint `m`, whose
  moving root is the evaluated middle root `u`, and the second step's route
  `B = Route.arrange A.right q`, whose final moving root is `1`. The values at the middle and at
  the end are `Function.update x i 1`. All other roots and the generator are those of `a`, and
  `A.right = B.left` holds by `rfl`.
* `collected_arcPair_of_bill`: at the receiver (`n = 2^k`, `ν 2 = 1`, `x_i = 2`), for the two
  final arc steps `p → midCentre → oneCentre` along these routes, the value of the composite
  `arcPairUnit` and of its inverse are collected over the returns of the first code. The data
  to supply: the costs of the marked monomials and of the centres with the root-cost
  inequalities, the tame place, and from the `J` steps the generator, the moving root at `p`
  and the marked monomials of both codes at `a`; at the middle, `ρ ^ N = 1 + θ` and
  `z_t ^ e_t = σ θ`.
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
open OAI.NumberTheory.Transcendence.PolyAction (monoEval)
open HahnSeries (C)
open ScalarGates
open TorusActions TorusCovariance
open Equiv (Perm)
open scoped Kronecker

set_option autoImplicit false

/-! ### The aligned steps from the costs -/

section Tame

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {e : Option L → ℕ+}
  {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : Option L → ℝ}
  {z : L → completedAt v} (ι : completedAt v →+* ℂ) {ν : AbsoluteValue ℂ ℝ}
  {S : Polylogarithm.Shape} {n : ℕ} [NeZero n] {c : S.Code} {i : S.Q}

/-- **The sheet radicals at one end, from the costs**: at an endpoint whose generator, moving
root and marked monomials are the evaluated ones, the evaluated sheet radicals of the frame at
the centre `p` are the endpoint's actual branches. -/
theorem sheet_of_bill (hw : wild v n = 0) (hν : ∀ x, ν (ι x) = ‖x‖) (hνa : IsNonarchimedean ν)
    {ζ : K} (hζn : IsPrimitiveRoot ζ n) (d : ℕ) {mon : S.active c i → Puiseux L K}
    {deg : S.active c i → ℕ} {β : S.active c i → ℝ} {p : ArcCentre L K} {bp : ℝ}
    (hmon : ∀ e, Based (mon e)) (hdeg : ∀ e, deg e = e.val i)
    (Hmon : ∀ a, Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 (β a) (mon a))
    (Hp : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bp (p.root : Puiseux L K))
    (hβp : ∀ a, β a + deg a * (bp + infinity v / n) ≤ rootCost v n d)
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j)
    (hpc : ArcRootsConverge σ z n ζ p.root mon deg) {w : S.Q → ℂˣ} (a : Endpoint n w)
    (hζ : ι (σ ζ) = a.ζ) (hra : ι (eval σ z p.root) = a.r i)
    (hma : ∀ e, ι (eval σ z (mon e)) =
      monoEval e.val (Function.update (fun j => (a.r j : ℂ)) i 1)) (s : S.Sheet c i (ZMod n)) :
    ι (eval σ z (sheetRoot n ζ (fun e => mon e * (p.root : Puiseux L K) ^ deg e) s :
      Puiseux L K)) = (actual ν c i a).w s := by
  rw [eval_sheetRoot_eq_branchRoot ι hw hν hνa hζn
    (fun a => (hmon a).mul (p.aground.pow _)) (bill_sheetBase hw d Hmon Hp hβp) hz s,
    map_eval_sheetArg (r := fun j => (a.r j : ℂ)) ι hpc.absolute_root hpc.marked hdeg
      hra hma s, hζ]
  rfl

/-- **An aligned step from the costs, with small arguments at both ends.** At a tame place, if
the marked monomials and the roots of both centres (and their inverses) have offsets paid by
the slopes, strictly inside the polydisc of the slopes, then the step along `A` is aligned as
soon as the generator, the moving roots at both centres and the marked monomials are the
evaluated ones; both ends have small arguments. -/
theorem ArcStepAligned.of_bill (hw : wild v n = 0) (hν : ∀ x, ν (ι x) = ‖x‖)
    (hνa : IsNonarchimedean ν) {y y' : S.Q → ℂˣ} (A : Route n i y y') {ζ : K}
    (hζn : IsPrimitiveRoot ζ n) (d : ℕ) {mon : S.active c i → Puiseux L K}
    {deg : S.active c i → ℕ} {β : S.active c i → ℝ} {p q : ArcCentre L K} {bp bp' bq bq' : ℝ}
    (hmon : ∀ e, Based (mon e)) (hdeg : ∀ e, deg e = e.val i)
    (Hmon : ∀ a, Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 (β a) (mon a))
    (Hp : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bp (p.root : Puiseux L K))
    (Hp' : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bp'
      ((p.root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (Hq : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bq (q.root : Puiseux L K))
    (Hq' : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bq'
      ((q.root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (hβp : ∀ a, β a + deg a * (bp + infinity v / n) ≤ rootCost v n d)
    (hβq : ∀ a, β a + deg a * (bq + infinity v / n) ≤ rootCost v n d)
    (hy0 : 10 * wild v n ≤ h none / (e none : ℕ))
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j)
    (hζ : ι (σ ζ) = A.left.ζ)
    (hra : ι (eval σ z p.root) = A.left.r i) (hrb : ι (eval σ z q.root) = A.right.r i)
    (hma : ∀ e, ι (eval σ z (mon e)) =
      monoEval e.val (Function.update (fun j => (A.left.r j : ℂ)) i 1)) :
    ArcStepAligned (σ := σ) (z := z) ι ν c A ζ mon deg p q ∧ Small ν c i y ∧
      Small ν c i y' := by
  have hpc := arcRootsConverge_of_bill hw hζn d hmon Hmon Hp Hp' hβp hy0 hz
  have hqc := arcRootsConverge_of_bill hw hζn d hmon Hmon Hq Hq' hβq hy0 hz
  have hmb : ∀ e, ι (eval σ z (mon e)) =
      monoEval e.val (Function.update (fun j => (A.right.r j : ℂ)) i 1) :=
    fun e => (hma e).trans (congrArg _ (update_left_eq_right A))
  refine ⟨⟨hpc, hqc, hmon, hdeg, hζ, hra, hrb, hma, ?_, ?_⟩, ?_, ?_⟩
  · exact sheet_of_bill ι hw hν hνa hζn d hmon hdeg Hmon Hp hβp hz hpc A.left hζ hra hma
  · exact sheet_of_bill ι hw hν hνa hζn d hmon hdeg Hmon Hq hβq hz hqc A.right
      (hζ.trans (congrArg Units.val A.gen)) hrb hmb
  · exact small_of_bill ι hw hν hνa d (fun a => (hmon a).mul (p.aground.pow _)) Hmon Hp hβp
      hdeg hz A.left hra hma
  · exact small_of_bill ι hw hν hνa d (fun a => (hmon a).mul (q.aground.pow _)) Hmon Hq hβq
      hdeg hz A.right hrb hmb

end Tame

/-! ### The evaluated middle root -/

section Middle

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {W : Type}
  [NormedField W] [CompleteSpace W] {σ : K →+* W} {z : L → W} (e : L → ℕ+) (t : L)

omit [CharZero K] [CompleteSpace W] in
/-- The arc parameter `t` evaluates to `z_t ^ e_t`. -/
theorem eval_tVar : eval σ z (tVar (K := K) e t) = z t ^ (e t : ℕ) := by
  rw [tVar, eval_single, map_one, one_mul, mon, Finset.prod_eq_single t]
  · rw [tExp, Pi.single_eq_same, zpow_natCast]
  · intro j _ hj
    rw [tExp, Pi.single_eq_of_ne hj, zpow_zero]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

omit [CharZero K] in
/-- **At `t = θ` the middle value is `1`**: `1 + θ - t` evaluates to `1` when
`z_t ^ e_t = σ θ`. -/
theorem eval_wMid {θ : K} (hzt : z t ^ (e t : ℕ) = σ θ) : eval σ z (wMid (K := K) e t θ) = 1 := by
  have ht : Absolute σ z (tVar (K := K) e t) :=
    absolute_single 1 fun j _ => Pi.le_def.mp (tExp_pos e t).le j
  rw [wMid, sub_eq_add_neg, eval_add (absolute_C _) ht.neg, eval_neg, eval_C, eval_tVar, hzt,
    map_add, map_one, add_neg_cancel_right]

/-- **The evaluated middle root is an `N`-th root of unity** at `t = θ`. -/
theorem eval_midCentre_pow {N : ℕ} [NeZero N] {θ ρ : K} (hρ : ρ ≠ 0) (hN : ρ ^ N = 1 + θ)
    (habs : Absolute σ z ((midCentre e t N θ ρ hρ).root : Puiseux L K))
    (hzt : z t ^ (e t : ℕ) = σ θ) :
    eval σ z ((midCentre e t N θ ρ hρ).root : Puiseux L K) ^ N = 1 := by
  rw [← eval_pow' habs, ← Units.val_pow_eq_pow_val, midCentre_pow e t hρ hN, eval_wMid e t hzt]

omit [DecidableEq L] [CharZero K] [CompleteSpace W] in
/-- The root of `oneCentre` evaluates to `1`. -/
theorem eval_oneCentre_root : eval σ z ((oneCentre (L := L) (K := K)).root : Puiseux L K) = 1 := by
  simp [oneCentre]

end Middle

/-! ### The shared middle endpoint -/

section Routes

variable {S : Polylogarithm.Shape} {n : ℕ} {x : S.Q → ℂˣ}

/-- The endpoint `a` with its moving root replaced by an `n`-th root of unity `u`: the values
become `Function.update x i 1`; the generator and the other roots are those of `a`. -/
def rerooted (a : Endpoint n x) (i : S.Q) (u : ℂˣ) (hu : u ^ n = 1) :
    Endpoint n (Function.update x i 1) where
  ζ := a.ζ
  primitive := a.primitive
  r := Function.update a.r i u
  power j := by
    by_cases hj : j = i
    · subst hj
      simp [hu]
    · simp [Function.update_of_ne hj, a.power j]

variable (a : Endpoint n x) (i : S.Q) (u : ℂˣ) (hu : u ^ n = 1)

/-- The route of the first step, from `a` to the middle endpoint with moving root `u`. -/
def middleRoute : Route n i x (Function.update x i 1) :=
  Route.arrange a (rerooted a i u hu) fun _ hj => (Function.update_of_ne hj _ _).symm

/-- The route of the second step, from the middle endpoint to the final one with moving root
`1`. It starts where `middleRoute` ends. -/
def finalRoute : Route n i (Function.update x i 1) (Function.update x i 1) :=
  Route.arrange (middleRoute a i u hu).right (rerooted a i 1 (one_pow n)) fun _ _ => rfl

theorem rerooted_r_self : (rerooted a i u hu).r i = u := by
  simp [rerooted]

@[simp]
theorem middleRoute_left : (middleRoute a i u hu).left = a :=
  rfl

/-- The two routes meet at the middle endpoint. -/
theorem middleRoute_right_eq : (middleRoute a i u hu).right = (finalRoute a i u hu).left :=
  rfl

theorem middleRoute_right_ζ : (middleRoute a i u hu).right.ζ = a.ζ :=
  rfl

theorem middleRoute_right_r_self : (middleRoute a i u hu).right.r i = u := by
  simp [middleRoute, Route.arrange, rerooted]

theorem middleRoute_right_r_ne {j : S.Q} (hj : j ≠ i) :
    (middleRoute a i u hu).right.r j = a.r j := by
  simp [middleRoute, Route.arrange, hj]

theorem finalRoute_right_r_self : (finalRoute a i u hu).right.r i = 1 := by
  simp [finalRoute, Route.arrange, rerooted]

/-- The marked monomials see the same roots at `a` and at the middle endpoint. -/
theorem update_middleRoute_right :
    Function.update (fun j => ((middleRoute a i u hu).right.r j : ℂ)) i 1 =
      Function.update (fun j => (a.r j : ℂ)) i 1 := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Function.update_of_ne hj, middleRoute_right_r_ne a i u hu hj]

theorem update_self_one : ((Function.update x i 1) i : ℂ) = 1 := by
  simp

end Routes

/-! ### Collected at the receiver -/

section Receiver

open LocalWeights LocalWeights.UltrametricAbsoluteValue LocalTaylor

variable [HasFullValueGroup] {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K]
  {e : Option L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : Option L → ℝ}
  {z : L → completedAt v} (ι : completedAt v →+* ℂ)
  {S : Polylogarithm.Shape} {k : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : Matrix.GeneralLinearGroup S.Wire (ZMod (2 ^ k)) →* Perm Λ)

open scoped Classical in
/-- **The two final arc steps at the receiver, from the costs.** Let `a` be the endpoint at the
end of the `J` steps (values `x`, `x_i = 2`), `p` a centre whose evaluated root is `a.r i`, and
`midCentre e₀ t N θ ρ` the middle centre at `t = θ` (`ρ ^ N = 1 + θ`, `z_t ^ e₀_t = σ θ`). With
the routes `A = middleRoute a i u` and `B = finalRoute a i u` through the evaluated middle root
`u`, the value of the composite `arcPairUnit` of `p → midCentre` (code `c`, cutoff `D`) and
`midCentre → oneCentre` (code `c'`, cutoff `E`) and the value of its inverse, in the order of
the tapped presentation, are collected over the returns of the first code. -/
theorem collected_arcPair_of_bill (hw : wild v (2 ^ k) = 0) (hν : ∀ x, ν (ι x) = ‖x‖)
    (odd : ν (2 : ℂ) = 1) {c c' : S.Code} {i : S.Q}
    {x : S.Q → ℂˣ} (a : Endpoint (2 ^ k) x) (two : (x i : ℂ) = 2) (D E : ℕ) {ζ : K}
    (hζn : IsPrimitiveRoot ζ (2 ^ k)) (d : ℕ)
    {mon₁ : S.active c i → Puiseux L K} {deg₁ : S.active c i → ℕ} {β₁ : S.active c i → ℝ}
    {mon₂ : S.active c' i → Puiseux L K} {deg₂ : S.active c' i → ℕ} {β₂ : S.active c' i → ℝ}
    {p : ArcCentre L K} {e₀ : L → ℕ+} {t : L} {θ ρ : K} (hρ : ρ ≠ 0) (hN : ρ ^ (2 ^ k) = 1 + θ)
    (hzt : z t ^ (e₀ t : ℕ) = σ θ) {bp bp' bm bm' bq bq' : ℝ}
    (hmon₁ : ∀ e, Based (mon₁ e)) (hdeg₁ : ∀ e, deg₁ e = e.val i)
    (hmon₂ : ∀ e, Based (mon₂ e)) (hdeg₂ : ∀ e, deg₂ e = e.val i)
    (Hmon₁ : ∀ a, Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 (β₁ a) (mon₁ a))
    (Hmon₂ : ∀ a, Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 (β₂ a) (mon₂ a))
    (Hp : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bp (p.root : Puiseux L K))
    (Hp' : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bp'
      ((p.root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (Hm : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bm
      ((midCentre e₀ t (2 ^ k) θ ρ hρ).root : Puiseux L K))
    (Hm' : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bm'
      (((midCentre e₀ t (2 ^ k) θ ρ hρ).root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (Hq : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bq
      ((oneCentre (L := L) (K := K)).root : Puiseux L K))
    (Hq' : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bq'
      (((oneCentre (L := L) (K := K)).root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (hβ₁p : ∀ a, β₁ a + deg₁ a * (bp + infinity v / (2 ^ k : ℕ)) ≤ rootCost v (2 ^ k) d)
    (hβ₁m : ∀ a, β₁ a + deg₁ a * (bm + infinity v / (2 ^ k : ℕ)) ≤ rootCost v (2 ^ k) d)
    (hβ₂m : ∀ a, β₂ a + deg₂ a * (bm + infinity v / (2 ^ k : ℕ)) ≤ rootCost v (2 ^ k) d)
    (hβ₂q : ∀ a, β₂ a + deg₂ a * (bq + infinity v / (2 ^ k : ℕ)) ≤ rootCost v (2 ^ k) d)
    (hy0 : 10 * wild v (2 ^ k) ≤ h none / (e none : ℕ))
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j)
    (hζ : ι (σ ζ) = a.ζ) (hra : ι (eval σ z p.root) = a.r i)
    (hma₁ : ∀ e, ι (eval σ z (mon₁ e)) =
      monoEval e.val (Function.update (fun j => (a.r j : ℂ)) i 1))
    (hma₂ : ∀ e, ι (eval σ z (mon₂ e)) =
      monoEval e.val (Function.update (fun j => (a.r j : ℂ)) i 1)) :
    Collected (IntegralFrames.action pc c i)
        (((evalM σ z (arcPairUnit D E hζn (sheetAction_add pc c i) (sheetAction_add pc c' i)
            (translationAction_add pc i) mon₁ deg₁ mon₂ deg₂ p (midCentre e₀ t (2 ^ k) θ ρ hρ)
            oneCentre :
              Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K))).map ι).reindex
            (pairOrder Λ D E) (pairOrder Λ D E)) ∧
      Collected (IntegralFrames.action pc c i)
        (((evalM σ z (↑(arcPairUnit D E hζn (sheetAction_add pc c i) (sheetAction_add pc c' i)
            (translationAction_add pc i) mon₁ deg₁ mon₂ deg₂ p (midCentre e₀ t (2 ^ k) θ ρ hρ)
            oneCentre)⁻¹ :
              Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K))).map ι).reindex
            (pairOrder Λ D E) (pairOrder Λ D E)) := by
  set m := midCentre e₀ t (2 ^ k) θ ρ hρ
  have habs : Absolute σ z (m.root : Puiseux L K) := absoluteM_of_lt Hm hz () ()
  have hpow := eval_midCentre_pow (N := 2 ^ k) e₀ t hρ hN habs hzt
  have hu0 : ι (eval σ z (m.root : Puiseux L K)) ≠ 0 := by
    intro h0
    have h1 := congrArg ι hpow
    rw [map_pow, h0, map_one, zero_pow (NeZero.ne _)] at h1
    exact zero_ne_one h1
  set u : ℂˣ := Units.mk0 _ hu0
  have hu : u ^ (2 ^ k) = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hpow, map_one, Units.val_one]
  have hrm : ι (eval σ z (m.root : Puiseux L K)) = (middleRoute a i u hu).right.r i := by
    rw [middleRoute_right_r_self]
    rfl
  obtain ⟨h₁, hx, hy⟩ := ArcStepAligned.of_bill ι hw hν ultrametric (middleRoute a i u hu) hζn d
    hmon₁ hdeg₁ Hmon₁ Hp Hp' Hm Hm' hβ₁p hβ₁m hy0 hz hζ hra hrm hma₁
  obtain ⟨h₂, hy', -⟩ := ArcStepAligned.of_bill ι hw hν ultrametric (finalRoute a i u hu) hζn d
    hmon₂ hdeg₂ Hmon₂ Hm Hm' Hq Hq' hβ₂m hβ₂q hy0 hz hζ hrm
    (by rw [eval_oneCentre_root, map_one, finalRoute_right_r_self, Units.val_one])
    (fun e => (hma₂ e).trans (congrArg _ (update_middleRoute_right a i u hu).symm))
  exact collected_evaluated_arcPairUnit ι pc D E (middleRoute_right_eq a i u hu) hζn h₁ h₂ odd
    hx hy hy' two (update_self_one i)

end Receiver

end

end SectionConjecture.LogBound.ArcGates
