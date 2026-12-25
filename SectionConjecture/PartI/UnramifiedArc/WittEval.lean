import SectionConjecture.PartI.FirstJets
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Evaluation at a truncated Witt jet

Draft §2, proof of Lemma 2.5 (`intnorms.tex`, lines 365–416).
-/

noncomputable section

namespace SectionConjecture.LocalCover
open scoped Polynomial

variable (p : ℕ) [Fact p.Prime]

local notation "F̄" => AlgebraicClosure (ZMod p)

private theorem eval₂_trunc_coe_of_pow_eq_zero
    {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : S)
    {N : ℕ} (hx : x ^ N = 0) (f : R[X]) :
    (PowerSeries.trunc N (f : PowerSeries R)).eval₂ φ x = f.eval₂ φ x := by
  have hd : (Polynomial.X : R[X]) ^ N ∣ f - PowerSeries.trunc N (f : PowerSeries R) := by
    refine Polynomial.X_pow_dvd_iff.mpr fun i hi => ?_
    simp [PowerSeries.coeff_trunc, hi]
  obtain ⟨g, hg⟩ := hd
  have he := congrArg (Polynomial.eval₂RingHom φ x) hg
  rw [map_sub, map_mul, map_pow] at he
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, hx, zero_mul] at he
  exact (sub_eq_zero.mp he).symm

private def eval₂Trunc
    {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : S)
    (N : ℕ) (hx : x ^ N = 0) : PowerSeries R →+* S where
  toFun f := (PowerSeries.trunc N f).eval₂ φ x
  map_zero' := by rw [map_zero, Polynomial.eval₂_zero]
  map_one' := by
    simpa only [Polynomial.coe_one, Polynomial.eval₂_one] using
      eval₂_trunc_coe_of_pow_eq_zero φ x hx (1 : R[X])
  map_add' f g := by rw [map_add, Polynomial.eval₂_add]
  map_mul' f g := by
    rw [← PowerSeries.trunc_trunc_mul_trunc f g, ← Polynomial.coe_mul,
      eval₂_trunc_coe_of_pow_eq_zero φ x hx, Polynomial.eval₂_mul]

/-- The residue of the polynomial variable in the truncated polynomial ring. -/
def truncPolyX (N : ℕ) : truncPoly p N :=
  Ideal.Quotient.mk _ Polynomial.X

/-- The truncation exponent kills the corresponding power of the polynomial variable. -/
theorem truncPolyX_pow (N : ℕ) : (truncPolyX p N) ^ N = 0 := by
  rw [truncPolyX, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem jetEval_X_pow (N : ℕ) :
    truncatedTeichmuller p (truncPoly p N) (truncPolyX p N) ^ N = 0 := by
  rw [← map_pow, truncPolyX_pow, truncatedTeichmuller]
  change WittVector.truncate 2 (WittVector.teichmuller p (0 : truncPoly p N)) = 0
  rw [WittVector.teichmuller_zero, map_zero]

variable {R : Type} [CommRing R]

/-- Assign the variable to the Teichmüller lift of the truncated polynomial variable.
This gives the length-two Witt-valued series evaluation used in §2, `intnorms.tex` l.384–399. -/
def jetEval (θ : R →+* WittVector p F̄) (N : ℕ) :
    PowerSeries R →+* TruncatedWittVector p 2 (truncPoly p N) :=
  eval₂Trunc (jetBase p θ N) _ N (jetEval_X_pow p N)

/-- On constants, Witt-valued series evaluation agrees with the jet base map. -/
@[simp] theorem jetEval_C (θ : R →+* WittVector p F̄) (N : ℕ) (r : R) :
    jetEval p θ N (PowerSeries.C r) = jetBase p θ N r := by
  change (PowerSeries.trunc N (PowerSeries.C r)).eval₂ (jetBase p θ N) _ = _
  simpa only [Polynomial.coe_C, Polynomial.eval₂_C] using
    eval₂_trunc_coe_of_pow_eq_zero (jetBase p θ N) _ (jetEval_X_pow p N) (Polynomial.C r)

/-- Witt-valued series evaluation sends the variable to its Teichmüller lift. -/
@[simp] theorem jetEval_X (θ : R →+* WittVector p F̄) (N : ℕ) :
    jetEval p θ N PowerSeries.X = truncatedTeichmuller p (truncPoly p N) (truncPolyX p N) := by
  change (PowerSeries.trunc N (PowerSeries.X : PowerSeries R)).eval₂ (jetBase p θ N) _ = _
  simpa only [Polynomial.coe_X, Polynomial.eval₂_X] using
    eval₂_trunc_coe_of_pow_eq_zero (jetBase p θ N) _ (jetEval_X_pow p N) (Polynomial.X : R[X])

/-- Witt-valued series evaluation kills a series whose coefficients below the truncation
exponent are all divisible by `p ^ 2` (§2, `intnorms.tex` l.391–394). -/
theorem jetEval_eq_zero_of_coeff_dvd (θ : R →+* WittVector p F̄) (N : ℕ)
    (f : PowerSeries R) (h : ∀ i < N, (p : R) ^ 2 ∣ PowerSeries.coeff i f) :
    jetEval p θ N f = 0 := by
  have hp : (p : truncPoly p N) = 0 := by
    rw [← map_natCast (algebraMap F̄ (truncPoly p N)), CharP.cast_eq_zero F̄ p, map_zero]
  have hw : (p : TruncatedWittVector p 2 (truncPoly p N)) ^ 2 = 0 := by
    rw [pow_two]
    apply wittZero_mul_eq_zero p hp <;> simpa only [map_natCast] using hp
  change (PowerSeries.trunc N f).eval₂ (jetBase p θ N)
    (truncatedTeichmuller p (truncPoly p N) (truncPolyX p N)) = 0
  rw [PowerSeries.eval₂_trunc_eq_sum_range]
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨a, ha⟩ := h i (Finset.mem_range.mp hi)
  rw [ha, map_mul, map_pow, map_natCast, hw, zero_mul, zero_mul]

/-- The first coordinate of the Witt jet is ordinary evaluation of the truncated series
after reducing its coefficients (§2, `intnorms.tex` l.384–399). -/
theorem wittZero_jetEval (θ : R →+* WittVector p F̄) (N : ℕ)
    (f : PowerSeries R) :
    wittZero p (truncPoly p N) (jetEval p θ N f) =
      (PowerSeries.trunc N f).eval₂
        ((algebraMap F̄ (truncPoly p N)).comp (WittVector.constantCoeff.comp θ))
        (truncPolyX p N) := by
  change wittZero p (truncPoly p N) ((PowerSeries.trunc N f).eval₂ (jetBase p θ N)
    (truncatedTeichmuller p (truncPoly p N) (truncPolyX p N))) = _
  rw [Polynomial.hom_eval₂, wittZero_apply, truncatedTeichmuller_coeff_zero]
  congr 1
  ext1 a
  simp only [RingHom.comp_apply, wittZero_apply, jetBase, WittVector.coeff_truncate,
    WittVector.map_coeff, WittVector.constantCoeff_apply]
  rfl

/-- The first coordinate of the Witt jet vanishes exactly when all coefficients below the
truncation exponent vanish after reduction. -/
theorem truncPoly_jetEval_eq_zero_iff (θ : R →+* WittVector p F̄) (N : ℕ)
    (f : PowerSeries R) :
    wittZero p (truncPoly p N) (jetEval p θ N f) = 0 ↔
      ∀ i < N, WittVector.constantCoeff (θ (PowerSeries.coeff i f)) = 0 := by
  rw [wittZero_jetEval]
  let ρ : R →+* F̄ := WittVector.constantCoeff.comp θ
  let q := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : F̄[X]) ^ N})
  change (PowerSeries.trunc N f).eval₂ (q.comp (Polynomial.C.comp ρ)) (q Polynomial.X) = 0 ↔ _
  rw [← Polynomial.hom_eval₂, ← Polynomial.eval₂_map, Polynomial.eval₂_C_X,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  simp +contextual [Polynomial.coeff_map, PowerSeries.coeff_trunc, ρ]

/-- Witt-valued series evaluations are compatible with decreasing the truncation exponent. -/
theorem truncPolyMap_jetEval (θ : R →+* WittVector p F̄) {m N : ℕ} (h : m ≤ N)
    (f : PowerSeries R) :
    truncatedWittMap p (truncPolyMap p h) (jetEval p θ N f) = jetEval p θ m f := by
  have hbase :
      (truncatedWittMap p (truncPolyMap p h)).comp (jetBase p θ N) = jetBase p θ m := by
    ext1 a
    simp only [RingHom.comp_apply, jetBase, truncatedWittMap_truncate]
    congr 1
  have hX : truncPolyMap p h (truncPolyX p N) = truncPolyX p m := by
    rw [truncPolyMap, truncPolyX, Ideal.Quotient.factor_mk]
    rfl
  change truncatedWittMap p (truncPolyMap p h) ((PowerSeries.trunc N f).eval₂ (jetBase p θ N)
    (truncatedTeichmuller p (truncPoly p N) (truncPolyX p N))) =
    (PowerSeries.trunc m f).eval₂ (jetBase p θ m)
      (truncatedTeichmuller p (truncPoly p m) (truncPolyX p m))
  rw [Polynomial.hom_eval₂, hbase, truncatedWittMap_teichmuller, hX,
    ← eval₂_trunc_coe_of_pow_eq_zero _ _ (jetEval_X_pow p m) (PowerSeries.trunc N f),
    PowerSeries.trunc_trunc_of_le f h]

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory
open scoped Polynomial

variable (p : ℕ) [Fact p.Prime]

local notation "F̄" => AlgebraicClosure (ZMod p)

/-- If a positive-length reduced Witt jet is constant, its point is obtained by taking the
constant coefficient of the original series-valued point and reducing its coefficients. -/
theorem specialize_jetEval_constant {R : Type} [CommRing R] (θ : R →+* WittVector p F̄)
    {N : ℕ} (hN : 0 < N) {Y : Scheme.{0}}
    (P : Spec (.of (PowerSeries R)) ⟶ Y) (s : Spec (.of F̄) ⟶ Y) :
    let e := (wittZero p (truncPoly p N)).comp (jetEval p θ N)
    Spec.map (CommRingCat.ofHom e) ≫ P =
      Spec.map (CommRingCat.ofHom (algebraMap F̄ (truncPoly p N))) ≫ s →
    (Spec.map (CommRingCat.ofHom ((WittVector.constantCoeff.comp θ).comp
      PowerSeries.constantCoeff)) ≫ P = s) ∧
    (Spec.map (CommRingCat.ofHom e) ≫ P = Spec.map (CommRingCat.ofHom e) ≫
      Spec.map (CommRingCat.ofHom (PowerSeries.C.comp PowerSeries.constantCoeff :
        PowerSeries R →+* PowerSeries R)) ≫ P) := by
  intro e h
  let ρ := WittVector.constantCoeff.comp θ
  let a := algebraMap F̄ (truncPoly p N)
  let c : PowerSeries R →+* PowerSeries R := PowerSeries.C.comp PowerSeries.constantCoeff
  let ev : truncPoly p N →ₐ[F̄] F̄ :=
    Ideal.Quotient.liftₐ _ (Polynomial.aeval (0 : F̄)) (by
      intro f hf
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hf
      simp [zero_pow hN.ne'])
  have ha : ev.toRingHom.comp a = RingHom.id F̄ := RingHom.ext fun x => ev.commutes x
  have hX : ev.toRingHom (truncPolyX p N) = 0 := by
    change Polynomial.aeval (0 : F̄) Polynomial.X = 0
    exact Polynomial.aeval_X _
  have he : ev.toRingHom.comp e = ρ.comp PowerSeries.constantCoeff := by
    ext1 f
    change ev.toRingHom (wittZero p (truncPoly p N) (jetEval p θ N f)) =
      ρ (PowerSeries.constantCoeff f)
    rw [wittZero_jetEval, Polynomial.hom_eval₂, hX, Polynomial.eval₂_at_zero,
      PowerSeries.coeff_trunc, ite_eq_left hN, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact ev.commutes _
  have hc : e.comp c = a.comp (ρ.comp PowerSeries.constantCoeff) := by
    ext1 f
    change wittZero p (truncPoly p N) (jetEval p θ N (PowerSeries.C (PowerSeries.constantCoeff f))) =
      a (ρ (PowerSeries.constantCoeff f))
    simp only [jetEval_C, wittZero_apply, jetBase, RingHom.comp_apply, WittVector.coeff_truncate,
      WittVector.map_coeff, WittVector.constantCoeff_apply, a, ρ]
    rfl
  change Spec.map (CommRingCat.ofHom e) ≫ P = Spec.map (CommRingCat.ofHom a) ≫ s at h
  have hs : Spec.map (CommRingCat.ofHom (ρ.comp PowerSeries.constantCoeff)) ≫ P = s := by
    have := congrArg (fun x => Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ x) h
    simpa only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, he, ha,
      CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] using this
  refine ⟨hs, ?_⟩
  change Spec.map (CommRingCat.ofHom e) ≫ P = Spec.map (CommRingCat.ofHom e) ≫
    Spec.map (CommRingCat.ofHom c) ≫ P
  calc
    _ = Spec.map (CommRingCat.ofHom a) ≫ s := h
    _ = Spec.map (CommRingCat.ofHom (a.comp (ρ.comp PowerSeries.constantCoeff))) ≫ P := by
      rw [CommRingCat.ofHom_comp (ρ.comp PowerSeries.constantCoeff) a, Spec.map_comp,
        Category.assoc, hs]
    _ = _ := by
      rw [← hc, CommRingCat.ofHom_comp c e, Spec.map_comp, Category.assoc]

end SectionConjecture.LocalCover
