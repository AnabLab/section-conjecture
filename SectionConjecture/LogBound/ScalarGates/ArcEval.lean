import SectionConjecture.LogBound.ScalarGates.ArcForm
import SectionConjecture.LogBound.ArcGates.Terminal
import SectionConjecture.LogBound.ScalarGates.RelativeRun

/-!
# The evaluated ramp gates

By `ArcForm.lean` the ramp gate between split endpoints is the arc gate at the monomial
centres `γ = X_a^{k/e_a}`. Here the evaluation hypotheses of the arc gates (`ArcGates`) are
checked for these centres.

* `arcRootsConverge_ramp`: at a tame place, strictly inside the polydisc of the slopes and
  with `z_a ≠ 0`, the roots of the frame at `γ` converge. Unlike an `ArcCentre`, `γ⁻¹` has a
  pole in `a`; its `y`-slices are monomials, so they converge wherever `z_a ≠ 0`.
* `shapeGate_basic_of_bill`: at a tame place the evaluated gate of a shape between ramp
  endpoints is `Route.basic`, rescaled on its fresh modes by the moving coordinate at the two
  vertices (helper-3's `arcGate_basic_of_units` through `shapeGate_eq_arc`).
* `eq_relPort_of_basic`: such a gate is the relative port `relPort A A.left A.right` of
  `RelativeRun.lean`, so the evaluated gates `J_e` compose as `Run.pushRel` on both lists
  (`Ordered.relIdentity`), with the bounds of `RelativeBounds.lean`.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open ArcGates
open HahnSeries (C)

/-! ### Convergence of the frame roots -/

section Converge

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {e : Option L → ℕ+}
  {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : Option L → ℝ}
  {z : L → completedAt v} {N : ℕ} [NeZero N] {A : Type} {ζ : K} {mon : A → Puiseux L K}
  {deg : A → ℕ} {β : A → ℝ} {bc : ℝ}

omit [DecidableEq L] in
/-- `(1+y)^{-1/N}` converges in `y` at every point strictly inside the polydisc. -/
theorem yRoot_inv_mem_yAbsRing (hy : 10 * wild v N ≤ h none / (e none : ℕ))
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j) :
    (↑(yRoot (L := L) (K := K) N)⁻¹ : Puiseux (Option L) K) ∈ yAbsRing σ z := by
  have H1 : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 0
      (((1 : (Puiseux L K)ˣ)⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) := by
    simpa using (bill_one : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 0
      (1 : Puiseux L K))
  have H := mem_yAbsRing_of_bill (bill_zAt_inv_pow hy H1 1) hz
  have e1 : zAt N (1 : (Puiseux L K)ˣ) = yRoot N := by simp [zAt]
  rwa [pow_one, e1] at H

/-- **The roots of the ramp frame converge at a tame place**, under the per-place costs of the
marked roots, strictly inside the polydisc of the slopes and off `z_a = 0`. -/
theorem arcRootsConverge_ramp (hw : wild v N = 0) (hζ : IsPrimitiveRoot ζ N) (d : ℕ)
    {a : L} {k : ℤ} (hk : (N : ℤ) * k = e (some a)) (hmon : ∀ b, Aground (mon b))
    (hdeg : ∀ b, 0 < deg b)
    (Hmon : ∀ b, Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 (β b) (mon b))
    (Hc : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bc
      ((rampRoot a k : (Puiseux L K)ˣ) : Puiseux L K))
    (hβ : ∀ b, β b + deg b * (bc + infinity v / N) ≤ rootCost v N d)
    (hy : 10 * wild v N ≤ h none / (e none : ℕ))
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j) (hza : z a ≠ 0) :
    ArcRootsConverge σ z N ζ (rampRoot a k) mon deg := by
  have hv := ne_none_of_wild_eq_zero hw
  have hroot : rootCost v N d = -10 * wild v N := by
    simp [rootCost, hv, hw]
  have HB : ∀ s : A × ZMod N, Bill e v σ h 0 (-10 * wild v N)
      (C (-(ζ ^ (-s.2).val)) * arcRoot N (rampRoot a k) mon deg s.1) := by
    intro s
    have H1 : Bill e v σ h 0 0 (C (-(ζ ^ (-s.2).val)) : Puiseux (Option L) K) := by
      refine bill_C ?_
      have h1 : ‖σ ζ‖ = 1 := (isOfFinOrder_iff_pow_eq_one.2
        ⟨N, Nat.pos_of_ne_zero (NeZero.ne N), by rw [← map_pow, hζ.pow_eq_one, map_one]⟩).norm_eq_one
      rw [map_neg, norm_neg, map_pow, norm_pow, h1, one_pow, exp_zero]
    have H := H1.mul (bill_arcRoot d Hmon Hc hβ hy s.1)
    rwa [zero_add, zero_add, hroot] at H
  have hB : ∀ s : A × ZMod N, Based (C (-(ζ ^ (-s.2).val)) * arcRoot N (rampRoot a k) mon deg s.1) :=
    fun s => (based_arcRoot_ramp (e := fun j => e (some j)) hk hmon hdeg s.1).mul_left
      (aground_C _)
  exact
    { root := mem_yAbsRing_of_bill (by simpa using bill_zAt_pow hy Hc 1) hz
      root_inv := by
        rw [zAt_inv_val]
        refine Subring.mul_mem _ (lift_mem_yAbsRing σ z ?_) (yRoot_inv_mem_yAbsRing hy hz)
        rw [rampRoot, monomial_inv]
        refine absolute_single 1 fun j hj => ?_
        by_cases hja : j = a
        · exact absurd (hja ▸ hj) hza
        · simp [Pi.single_eq_of_ne hja]
      sheet := fun s => mem_yAbsRing_of_bill ((HB s).radical (hB s)) hz
      sheet_inv := fun s => mem_yAbsRing_of_bill ((HB s).radical_inv (hB s)) hz
      marked := fun b => absoluteM_of_lt (Hmon b) hz () () }

end Converge

/-! ### The evaluated gate of a shape -/

section Basic

open Polylogarithm FourierFrames TorusActions TorusCovariance
open OAI.NumberTheory.Transcendence.PolyAction (monoEval)
open Equiv (Perm)
open scoped Kronecker

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {e : Option L → ℕ+}
  {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : Option L → ℝ}
  {z : L → completedAt v} (ι : completedAt v →+* ℂ) {ν : AbsoluteValue ℂ ℝ}
  {S : Shape} {n : ℕ} [NeZero n] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : GL S.Wire (ZMod n) →* Perm Λ) {c : S.Code} {i : S.Q} {y y' : S.Q → ℂˣ}

/-- **At a tame place the evaluated gate of a shape is the step `Route.basic`**, rescaled on
its fresh modes by the moving coordinate at the two vertices. The gate runs from the ramp
endpoint `X_var` to `X_var'` with moving roots `X^{k/e}` (`n k = e`) and the same stationary
roots `r_j`, free of both endpoint variables. The convergence, the principal branches and the
small arguments come from the per-place costs of the marked roots, strictly inside the
polydisc of the slopes and off the endpoint variables' zeros. The remaining hypotheses align
the data: the generator, the moving roots and the stationary parts of the marked roots. -/
theorem shapeGate_basic_of_bill (hw : wild v n = 0) (hν : ∀ x, ν (ι x) = ‖x‖)
    (hνa : IsNonarchimedean ν) (D : ℕ) (A : Route n i y y') {ζ : K} (hζn : IsPrimitiveRoot ζ n)
    (d : ℕ) {var var' : L} {k k' : ℤ} (hk : (n : ℤ) * k = e (some var))
    (hk' : (n : ℤ) * k' = e (some var')) {r r' : S.Q → Puiseux L K}
    (hri : r i = ((rampRoot var k : (Puiseux L K)ˣ) : Puiseux L K))
    (hri' : r' i = ((rampRoot var' k' : (Puiseux L K)ˣ) : Puiseux L K))
    (hr : ∀ j, j ≠ i → r' j = r j) (hfree : ∀ j, j ≠ i → r j ∈ freeOf var)
    (hfree' : ∀ j, j ≠ i → r j ∈ freeOf var') (hag : ∀ j, j ≠ i → Aground (r j))
    {β : S.active c i → ℝ} {bp bq : ℝ}
    (Hmon : ∀ a, Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 (β a)
      (stationaryPart r a))
    (Hp : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bp
      ((rampRoot var k : (Puiseux L K)ˣ) : Puiseux L K))
    (Hq : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 bq
      ((rampRoot var' k' : (Puiseux L K)ˣ) : Puiseux L K))
    (hβp : ∀ a, β a + (a.val i : ℕ) * (bp + infinity v / n) ≤ rootCost v n d)
    (hβq : ∀ a, β a + (a.val i : ℕ) * (bq + infinity v / n) ≤ rootCost v n d)
    (hy0 : 10 * wild v n ≤ h none / (e none : ℕ))
    (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j)
    (hzp : z var ≠ 0) (hzq : z var' ≠ 0) (hζ : ι (σ ζ) = A.left.ζ)
    (hra : ι (eval σ z ((rampRoot var k : (Puiseux L K)ˣ) : Puiseux L K)) = A.left.r i)
    (hrb : ι (eval σ z ((rampRoot var' k' : (Puiseux L K)ˣ) : Puiseux L K)) = A.right.r i)
    (hma : ∀ a : S.active c i, ι (eval σ z (stationaryPart r a)) =
      monoEval a.val (Function.update (fun j => (A.left.r j : ℂ)) i 1)) :
    ((evalM σ z (shapeGate pc (fun j => e (some j)) D ζ
        (shapeEndpoint (c := c) (i := i) var k r)
        (shapeEndpoint (c := c) (i := i) var' k' r'))).map ι).reindex
        (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) *
        (modeScale D (y i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) =
      (modeScale D (y' i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) *
        (Route.basic pc ν c D A : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) := by
  have hN : ν (n : ℂ) = 1 := by rw [← map_natCast ι, hν, norm_natCast_of_wild (σ := σ) hw]
  have hmon := aground_stationaryPart (c := c) hag
  have hdeg : ∀ a : S.active c i, 0 < a.val i := fun a => active_pos a
  have hpc := arcRootsConverge_ramp hw hζn d hk hmon hdeg Hmon Hp hβp hy0 hz hzp
  have hqc := arcRootsConverge_ramp hw hζn d hk' hmon hdeg Hmon Hq hβq hy0 hz hzq
  have hB0p := based_rampMarked (e := fun j => e (some j)) hk hmon hdeg
  have hB0q := based_rampMarked (e := fun j => e (some j)) hk' hmon hdeg
  have hmb : ∀ a : S.active c i, ι (eval σ z (stationaryPart r a)) =
      monoEval a.val (Function.update (fun j => (A.right.r j : ℂ)) i 1) :=
    fun a => (hma a).trans (congrArg _ (update_left_eq_right A))
  rw [shapeGate_eq_arc pc (fun j => e (some j)) D ζ hk hk' hri hri' hr hfree hfree' hag]
  refine arcGate_basic_of_units ι pc ν c D A
    (based_arcRoot_ramp (e := fun j => e (some j)) hk hmon hdeg)
    (based_arcRoot_ramp (e := fun j => e (some j)) hk' hmon hdeg) hpc hqc (fun _ => rfl)
    (Or.inr ⟨hνa, hN⟩)
    (small_of_bill ι hw hν hνa d hB0p Hmon Hp hβp (fun _ => rfl) hz A.left hra hma)
    (small_of_bill ι hw hν hνa d hB0q Hmon Hq hβq (fun _ => rfl) hz A.right hrb hmb) hζ hra hrb
    hma (fun s => ?_) (fun s => ?_)
  · rw [eval_sheetRoot_eq_branchRoot ι hw hν hνa hζn hB0p (bill_sheetBase hw d Hmon Hp hβp) hz s,
      map_eval_sheetArg (r := fun j => (A.left.r j : ℂ)) ι hpc.absolute_root hpc.marked
        (fun _ => rfl) hra hma s, hζ]
    rfl
  · rw [eval_sheetRoot_eq_branchRoot ι hw hν hνa hζn hB0q (bill_sheetBase hw d Hmon Hq hβq) hz s,
      map_eval_sheetArg (r := fun j => (A.right.r j : ℂ)) ι hqc.absolute_root hqc.marked
        (fun _ => rfl) hrb hmb s, hζ, A.gen]
    rfl

omit [Fintype L] [DecidableEq L] [Field K] [CharZero K] in
/-- A matrix rescaled into `Route.basic` is the relative port with the route's own
markings. -/
theorem eq_relPort_of_basic {D : ℕ} (A : Route n i y y') {M : Matrix (Fin D × Λ) (Fin D × Λ) ℂ}
    (hM : M * (modeScale D (y i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) =
      (modeScale D (y' i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) *
        (Route.basic pc ν c D A : Matrix (Fin D × Λ) (Fin D × Λ) ℂ)) :
    M = (A.relPort pc ν c D A.left A.right : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) := by
  rw [Route.relPort_self, Units.val_mul, Units.val_mul]
  change M = (modeScale D (y' i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) *
    (Route.basic pc ν c D A : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) *
      ((scaleModes D (y i))⁻¹ : GL (Fin D × Λ) ℂ).val
  rw [← hM, Matrix.mul_assoc,
    show (modeScale D (y i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) *
      ((scaleModes D (y i))⁻¹ : GL (Fin D × Λ) ℂ).val = 1 from (scaleModes D (y i)).val_inv,
    Matrix.mul_one]

end Basic

end

end SectionConjecture.LogBound.ScalarGates
