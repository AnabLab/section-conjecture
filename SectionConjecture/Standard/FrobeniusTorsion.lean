import SectionConjecture.Standard.FrobeniusCounts
import SectionConjecture.Standard.IntegralRoots
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Criterion
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.Lattice
import TauCeti.Algebra.Module.Torsion.TateModule
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.CharP.CharAndCard

/-!
# Rational torsion and point counts of an abelian variety over a finite field

The trace argument in draft §5, `splitglobal.tex` l.29–40. We obtain integrality by
identifying resultants with degrees of isogenies. At the auxiliary prime, the Tate lattice
identifies the reduction of the trace with the trace on rational torsion.
-/

open AlgebraicGeometry CategoryTheory Polynomial
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Deep
open OAI.NumberTheory.Transcendence.Modularity.TateModule (torsion torMap)
open OAI.AlgebraicGeometry.FunctionFieldBSD
open scoped TensorProduct

namespace SectionConjecture.Standard

noncomputable section

-- Specialization of the private `FFPoly.det_aux` in `FrobeniusPolynomials/Criterion.lean`.
private lemma det_aeval_intPolynomial {A R V : Type*} [Ring A] [Field R]
    [AddCommGroup V] [Module R V] [Module.Finite R V] (ρ : A →+* Module.End R V)
    (x : A) (f : ℤ[X]) :
    LinearMap.det (ρ (aeval x f)) = (ρ x).charpoly.resultant (FFPoly.test R f) := by
  let L := AlgebraicClosure R
  let bc : Module.End R V →+* Module.End L (L ⊗[R] V) :=
    { (LinearMap.baseChangeHom R L V V).toAddMonoidHom with
      map_one' := LinearMap.baseChange_one _ _
      map_mul' := fun _ _ => LinearMap.baseChange_mul _ _ }
  have h : (ρ (aeval x f)).baseChange L = aeval ((ρ x).baseChange L) (FFPoly.test L f) :=
    map_aeval_eq_aeval_map (ψ := bc.comp ρ) (Subsingleton.elim _ _) f x
  let i := algebraMap R L
  apply i.injective
  rw [← LinearMap.det_baseChange, h, FFPoly.map_res i i.injective, FFPoly.map_test,
    ← LinearMap.charpoly_baseChange, FFPoly.Spectral.det_aeval,
    resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
    (LinearMap.charpoly_monic _).leadingCoeff, one_pow, one_mul]

/-- The resultant against any integer polynomial is the degree of the corresponding
endomorphism in arithmetic Frobenius, or zero. This supplies the arithmetic Frobenius
integrality argument of draft §5 (`splitglobal.tex`, lines 32–39). -/
theorem arith_resultant_nat {k : Type} [Field k] [Finite k] {G : AGp (Sp k)}
    (hG : G.AbVar) (f : ℤ[X]) :
    ∃ n : ℕ, (FFPoly.arithPoly G).resultant (f.map (algebraMap ℤ ℚ)) = (n : ℚ) := by
  change ∃ n : ℕ, (FFPoly.arithPoly G).resultant (FFPoly.test ℚ f) = (n : ℚ)
  let r : FFPoly.Result G := FFPoly.Available.functionBSD.result hG.toGood
  let : FFPoly.Determinant := FFPoly.Determinant.functionBSD
  let : AGp.IsogenyTheory := AGp.IsogenyTheory.functionBSD
  obtain ⟨l, _, hl⟩ := FFPoly.exists_ell k
  obtain ⟨p, m, _, size⟩ := FFPoly.exists_size k
  let i := algebraMap k (AlgebraicClosure k)
  obtain ⟨σ, hσ⟩ := FFPoly.exists_arith i
  let pt : G.End →+* AddMonoid.End (G.pt (Sp.pt i)) :=
    ⟨⟨⟨fun u => u.pt _, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  let M := (Tate.mapEnd l).comp pt
  let F := size.frob G
  let w := aeval F f
  let : Module.Finite ℚ_[l] (Tate.V (G.pt (Sp.pt i)) l) := r.finiteV i l hl
  have hF : F.pt (Sp.pt i) = G.map σ (FFPoly.fixes_arith i σ hσ) :=
    AddMonoidHom.ext (size.frob_pt hσ)
  let j := algebraMap ℚ ℚ_[l]
  have hchar : (FFPoly.arithPoly G).map j = (M F).charpoly := by
    change _ = (Tate.map l (F.pt (Sp.pt i))).charpoly
    rw [hF]
    exact r.arith i l hl σ hσ _
  have hdet : j ((FFPoly.arithPoly G).resultant (FFPoly.test ℚ f)) = LinearMap.det (M w) := by
    rw [FFPoly.map_res j j.injective, hchar, FFPoly.map_test]
    exact (det_aeval_intPolynomial M F f).symm
  by_cases hn : (FFPoly.arithPoly G).resultant (FFPoly.test ℚ f) = 0
  · exact ⟨0, by simpa using hn⟩
  have hgeom := FFPoly.Determinant.geometry hl hG i hG.toGood.rdim_eq w
  have hs := hgeom.2.1 (hdet ▸ (map_ne_zero_iff j j.injective).mpr hn)
  have hisog := AGp.IsogenyTheory.of_surjective hG hG w hs le_rfl
  have := hisog.finite
  have := hisog.flat
  refine ⟨w.degree, j.injective ?_⟩
  rw [hdet, map_natCast]
  exact hgeom.2.2 (AGp.IsogenyTheory.finrank hG hisog)

end

/-- If all geometric `l`-torsion is rational, the trace of arithmetic Frobenius
is `2*d` modulo `l` (draft §5, `splitglobal.tex`, lines 32–35). -/
theorem arithTrace_modEq_of_card_torsion {k : Type} [Field k] [Finite k]
    {G : AGp (Sp k)} (hG : G.AbVar) {d : ℕ} (hd : ∀ x, G.alg.π.rdim x = d)
    {l : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0)
    (ht : Nat.card (TauCeti.TateModuleLevel l G.ratPt 1) = l ^ (2*d))
    (a : ℤ) (ha : (a : ℚ) = -(FFPoly.arithPoly G).nextCoeff) :
    a ≡ (2*d : ℕ) [ZMOD l] := by
  classical
  let i := algebraMap k (AlgebraicClosure k)
  let s := Sp.pt i
  let P := G.pt s
  let r : FFPoly.Result G := FFPoly.Available.functionBSD.result hG.toGood
  let A := Tate.tower P l
  let : FFPoly.Determinant := FFPoly.Determinant.functionBSD
  have hdim : Module.finrank ℚ_[l] A.Rat = 2*d :=
    (FFPoly.Determinant.geometry hl hG i hd (𝟙 G)).1
  have hfinite := r.torsion_finite i l hl
  have lat : A.IsLattice :=
    ⟨Tate.finiteT P l hfinite, Tate.freeT P l hfinite, Tate.strict P l,
      Tate.proj_surjective P l (FFPoly.surj_smul hG.toGood s hl)⟩
  let : Module.Finite ℚ_[l] A.Rat := lat.finite_rat
  let : Module.Finite ℤ_[l] A.Lim := lat.finite
  let : Module.Free ℤ_[l] A.Lim := lat.free
  have hdimZ : Module.finrank ℤ_[l] A.Lim = 2*d :=
    (Module.finrank_baseChange (R := ℚ_[l]) (S := ℤ_[l]) (M' := A.Lim)).symm.trans hdim
  let b := Module.Free.chooseBasis ℤ_[l] A.Lim
  have hcard : Nat.card (A 1) = l ^ (2*d) := by
    rw [Nat.card_congr (lat.coord b 1).toEquiv, Nat.card_fun, Nat.card_zmod, pow_one,
      ← Module.finrank_eq_nat_card_basis b, hdimZ]
  let e : TauCeti.TateModuleLevel l G.ratPt 1 ≃ torsion G.ratPt (l^1) :=
    Equiv.subtypeEquivRight fun _ => AddSubgroup.torsionBy.nsmul_iff
  let j := torMap (l^1) (G.ratMap s)
  have hj : Function.Injective j :=
    fun x y h => Subtype.ext (G.ratMap_injective s (congrArg Subtype.val h))
  have hs : Function.Surjective j := by
    let : Finite (A 1) := Nat.finite_of_card_ne_zero (by
      rw [hcard]
      exact pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
    refine ((Nat.bijective_iff_injective_and_card j).mpr ⟨hj, ?_⟩).surjective
    change Nat.card (torsion G.ratPt (l^1)) = Nat.card (A 1)
    rw [hcard, ← Nat.card_congr e, ht]
  obtain ⟨σ, hσ⟩ := FFPoly.exists_arith i
  let hf : s.map σ = s := FFPoly.fixes_arith i σ hσ
  let f := G.map σ hf
  let F := Tate.towerMap l f
  let I := Tate.towerMap l (AddMonoidHom.id P)
  have hlevel : F.f 1 = I.f 1 := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := hs x
    apply Subtype.ext
    rw [Tate.towerMap_f_val, Tate.towerMap_f_val]
    exact G.map_ratMap σ hf y.val
  have hred := congrArg (OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.ztr (l^1)) hlevel
  rw [lat.ztr_eq F, lat.ztr_eq I] at hred
  have hchar := r.arith i l hl σ hσ hf
  have haQ : (a : ℚ_[l]) = LinearMap.trace ℚ_[l] _ F.rat := by
    change (a : ℚ_[l]) = LinearMap.trace ℚ_[l] _ (Tate.map l f)
    simpa only [map_intCast, map_neg, ← nextCoeff_map_eq, hchar,
      ← FFPoly.Spectral.trace_eq] using congrArg (algebraMap ℚ ℚ_[l]) ha
  have haZ : (a : ℤ_[l]) = LinearMap.trace ℤ_[l] _ F.lim := by
    apply (show Function.Injective (algebraMap ℤ_[l] ℚ_[l]) from Subtype.val_injective)
    rw [map_intCast]
    exact haQ.trans (lat.trace_rat F)
  have hId : LinearMap.trace ℤ_[l] _ I.lim = (2*d : ℕ) := by
    change LinearMap.trace ℤ_[l] _ (LinearMap.id : Module.End ℤ_[l] A.Lim) = _
    rw [LinearMap.trace_id, hdimZ]
  rw [← haZ, hId, map_intCast, map_natCast] at hred
  have hmod : a ≡ (2*d : ℕ) [ZMOD (l^1 : ℕ)] :=
    (ZMod.intCast_eq_intCast_iff a (2*d : ℕ) (l^1)).mp
      (by simpa only [Int.cast_natCast] using hred)
  exact (congrArg (fun n : ℕ => a ≡ (2*d : ℕ) [ZMOD (n : ℤ)]) (pow_one l)).mp hmod

/-- Arithmetic Frobenius has algebraic-integer roots. -/
theorem isIntegral_arithmetic_root {k : Type} [Field k] [Finite k] {G : AGp (Sp k)}
    (hG : G.AbVar) : ∀ z ∈ (FFPoly.arithPoly G).aroots ℂ, IsIntegral ℤ z := by
  have hm := arithmetic_monic (FFPoly.Available.functionBSD.result hG.toGood)
  exact isIntegral_aroots_of_norm_le hm
    (norm_aroots_le_of_resultant_nat hm (arith_resultant_nat hG))

/-- Full rational `l`-torsion makes the point count divisible by `p` over a finite extension
under the size and coprimality hypotheses of draft §5, `splitglobal.tex` l.32–40. -/
theorem exists_dvd_card_of_card_torsion {k : Type} [Field k] [Finite k] {G : AGp (Sp k)}
    (hG : G.AbVar) {d : ℕ} (hd : ∀ x, G.alg.π.rdim x = d)
    {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (hk : Nat.card k = p)
    (hlp : l ≠ p) (hl : ¬ l ∣ 2 * d) (hp : 4 * d ^ 2 < p)
    (ht : Nat.card (TauCeti.TateModuleLevel l G.ratPt 1) = l ^ (2 * d)) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (i : k →+* L),
      Nat.card (G.pt (Sp.pt i)) ≠ 0 ∧ p ∣ Nat.card (G.pt (Sp.pt i)) := by
  let r : FFPoly.Result G := FFPoly.Available.functionBSD.result hG.toGood
  let := Fintype.ofFinite k
  have : CharP k p := charP_of_card_eq_prime (by rwa [← Nat.card_eq_fintype_card])
  have hl' : (l : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    rw [Nat.prime_dvd_prime_iff_eq Fact.out Fact.out]
    exact Ne.symm hlp
  have hi := isIntegral_arithmetic_root hG
  have ha := IsIntegral.multiset_sum hi
  rw [arithmetic_sum r, isIntegral_algebraMap_iff] at ha
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ha
  have hsum : ((FFPoly.arithPoly G).aroots ℂ).sum = (a : ℂ) := by
    rw [arithmetic_sum r, ← ha]
    simp
  have hcard : ((FFPoly.arithPoly G).aroots ℂ).card = 2 * d := by
    rw [arithmetic_aroots r, Multiset.card_map, FFPoly.card_roots, r.natDegree hG hd]
  have hbound : ∀ z ∈ (FFPoly.arithPoly G).aroots ℂ, ‖z‖ ^ 2 ≤ (p : ℝ) :=
    fun z hz ↦ le_of_eq (by rw [norm_sq_arithmetic_root r hG z hz, hk])
  have hcong := arithTrace_modEq_of_card_torsion hG hd hl' ht a ha
  have hn := not_dvd_trace_of_weil_bound hl hp hcard hbound hsum hcong
  obtain ⟨n, hn, hdiv⟩ := exists_dvd_of_sum_not_dvd hi hsum hn
  have : NeZero n := ⟨hn.ne'⟩
  let L := FiniteField.Extension k p n
  let i := algebraMap k L
  have := G.alg.finite_pt (Sp.pt i)
  have : Finite (G.pt (Sp.pt i)) := Finite.of_equiv _ (G.rawEquiv _).symm
  exact ⟨L, inferInstance, inferInstance, i, Nat.card_pos.ne',
    hdiv _ (prod_one_sub_arithmetic_pow r hG hd i n (FiniteField.natCard_extension k p n))⟩

end SectionConjecture.Standard
