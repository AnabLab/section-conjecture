module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Isogeny
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Kummer
import OAI.AlgebraicGeometry.FunctionFieldBSD.Assembly.BirchSwinnertonDyer
import all OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Degree
import all OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.SmallFactor
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.DetNorm

/-!
# The determinant of an isogeny on the rational Tate module

Let `G` be an abelian variety over an algebraically closed field `k` of any characteristic and
let `ℓ` be a prime invertible in `k`.

* `TateDegree.card_torsion`: `G(k)` has `(ℓ ^ n) ^ (2 dim G)` points killed by `ℓ ^ n`.
* `TateDegree.finrank_rationalTate`: `V_ℓ G` has dimension `2 dim G`.
* `TateDegree.kummer_bijective`: the Kummer map from the dual of `V_ℓ G` to `H¹_ét(G, ℚ_ℓ)` is
  bijective.
* `TateDegree.det_rationalTate_of_isogeny`: the determinant of an isogeny on `V_ℓ G` is its
  degree.

The proof of the last statement follows `FFPoly.geometry` in openai/math
(`FunctionFieldBSD/FrobeniusPolynomials/Degree.lean`), which treats varieties over a finite field.
There the finite field is used only for the bijectivity of the Kummer map. Here that is a
dimension count: multiplication by `ℓ` has degree `ℓ ^ (2 dim G)`, since it acts on `H¹` as `ℓ`,
and its kernel has that many points.
-/

namespace SectionConjecture.Standard.TateDegree

open CategoryTheory AlgebraicGeometry Module OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
open OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
open Et

variable {k : Type} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
  {G : AGp (Sp k)}

/-- The determinant of an isogeny on `H¹_ét(G, ℚ_ℓ)` is its degree. -/
private theorem det_pullQ (hl : (ℓ : k) ≠ 0) (a : G.AbVar) (f : G ⟶ G) (hf : AGp.Isogeny f) :
    LinearMap.det (pullQ ℓ 1 f.alg.hom) = (f.degree : ℚ_[ℓ]) := by
  have := EtaleOrientation.functionBSD
  have := CycleThm.functionBSD.{1}
  have := EtLineLocalSurj.functionBSD
  have := EtLocalBC.functionBSD.{0}
  have := Finiteness.functionBSD
  have := Mu.Weil.functionBSD
  have := AGp.IsogenyTheory.functionBSD
  have := hf.finite
  have := hf.flat
  exact (FFPoly.Geometric.result hl a f.alg).2 (AGp.IsogenyTheory.finrank a hf)

/-- `H¹_ét(G, ℚ_ℓ)` has dimension `2 dim G`. -/
private theorem finrank_cohomQ (hl : (ℓ : k) ≠ 0) (a : G.AbVar) {d : ℕ}
    (hd : ∀ x, G.alg.π.rdim x = d) : finrank ℚ_[ℓ] (cohomQ G.alg.X ℓ 1) = 2 * d := by
  have := EtaleOrientation.functionBSD
  have := CycleThm.functionBSD.{1}
  exact FFPoly.rank hl a (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨a.smooth, hd⟩)

/-- Pull-back along multiplication by `n` is multiplication by `n` on `H¹_ét(G, ℚ_ℓ)`. -/
private theorem pullQ_natCast (hl : (ℓ : k) ≠ 0) (a : G.AbVar) (n : ℕ) :
    pullQ ℓ 1 (n : G.End).alg.hom = (n : ℚ_[ℓ]) • LinearMap.id := by
  have := EtaleOrientation.functionBSD
  have := CycleThm.functionBSD.{1}
  obtain ⟨z⟩ := EtBasis.nonempty hl
  have h := ((GoodReduction.PositiveTheory.of_strong (etaleQ.strong z)).coh a).add a
  let P : (G ⟶ G) →+ Module.End ℚ_[ℓ] (cohomQ G.alg.X ℓ 1) :=
    AddMonoidHom.mk' (fun f => pullQ ℓ 1 f.alg.hom) h
  have h1 : P (𝟙 G) = LinearMap.id := by
    change pullQ ℓ 1 (𝟙 G : G ⟶ G).alg.hom = _
    rw [AGp.id_alg, SFT.id_hom, pullQ, pullTower_id]
    simp
  change P (n : G.End) = _
  rw [AGp.end_natCast, map_nsmul, h1, Nat.cast_smul_eq_nsmul]

/-- If multiplication by `n` is an isogeny, then its degree is `n ^ (2 dim G)`. The prime `ℓ`
provides the cohomology. -/
private theorem degree_natCast (hl : (ℓ : k) ≠ 0) (a : G.AbVar) {d : ℕ}
    (hd : ∀ x, G.alg.π.rdim x = d) (n : ℕ) (h : AGp.Isogeny (n : G.End)) :
    AGp.Hom.degree (n : G.End) = n ^ (2 * d) := by
  have e := det_pullQ hl a (n : G.End) h
  rw [pullQ_natCast hl a, LinearMap.det_smul, finrank_cohomQ hl a hd, LinearMap.det_id,
    mul_one] at e
  exact_mod_cast e.symm

/-- An abelian variety of dimension `d` over an algebraically closed field in which `ℓ` is
invertible has `(ℓ ^ n) ^ (2 d)` points killed by `ℓ ^ n`. Milne, *Abelian Varieties* (in
*Arithmetic Geometry*), Theorem 8.2 and Remark 8.4. -/
public theorem card_torsion (hl : (ℓ : k) ≠ 0) (a : G.AbVar) {d : ℕ}
    (hd : ∀ x, G.alg.π.rdim x = d) (n : ℕ) :
    Nat.card {x : G.ratPt // ℓ ^ n • x = 0} = (ℓ ^ n) ^ (2 * d) := by
  obtain ⟨hfin, het, hs⟩ := a.toGood.division (n := ℓ ^ n)
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ hl)
  have hi : AGp.Isogeny ((ℓ ^ n : ℕ) : G.End) := ⟨hfin, inferInstance, hs⟩
  rw [← degree_natCast hl a hd _ hi, ← FFPoly.card (Sp.pt (.id k)) hi het, AGp.natCast_pt]
  rfl

/-- The rational Tate module of an abelian variety has dimension at least `2 dim G`. -/
private theorem le_finrank (hl : (ℓ : k) ≠ 0) (a : G.AbVar) {d : ℕ}
    (hd : ∀ x, G.alg.π.rdim x = d) : 2 * d ≤ finrank ℚ_[ℓ] (Tate.V G.ratPt ℓ) := by
  let s := Sp.pt (RingHom.id k)
  let m : G.ratPt →+ G.ratPt := ℓ • AddMonoidHom.id _
  have hc : Nat.card m.ker = ℓ ^ (2 * d) := by
    have h := card_torsion hl a hd 1
    rw [pow_one] at h
    exact h
  have hℓ : ℓ.Prime := Fact.out
  have : Finite m.ker := Nat.finite_of_card_ne_zero (hc.trans_ne (pow_ne_zero _ hℓ.ne_zero))
  have h := Tate.norm_det_le (ℓ := ℓ) m m.ker.subtype Subtype.val_injective (fun b => b.2)
    (FFPoly.surj_smul a.toGood s hl) (FFPoly.finite_torsion a.toGood s hl)
  rw [map_nsmul, Tate.map_id, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], LinearMap.det_smul,
    LinearMap.det_id, mul_one, hc, Nat.cast_pow, norm_pow, norm_pow,
    pow_le_pow_iff_right_of_lt_one₀ (norm_pos_iff.mpr (by exact_mod_cast hℓ.ne_zero))
      Padic.norm_p_lt_one] at h
  exact h

/-- The rational Tate module and `H¹_ét(G, ℚ_ℓ)` have the same dimension. -/
private theorem finrank_eq (hl : (ℓ : k) ≠ 0) (a : G.AbVar) :
    finrank ℚ_[ℓ] (Tate.V G.ratPt ℓ) = finrank ℚ_[ℓ] (cohomQ G.alg.X ℓ 1) := by
  have := Finiteness.functionBSD
  have := a.smooth
  have := (Finiteness.smooth G.alg.π hl).finiteQ
  obtain ⟨d, hd⟩ := FFPoly.exists_dim a.toGood
  apply le_antisymm
  · rw [← Subspace.dual_finrank_eq]
    exact LinearMap.finrank_le_finrank_of_injective (FFPoly.Kummer.rational_inj hl a.toGood)
  · rw [finrank_cohomQ hl a hd]
    exact le_finrank hl a hd

/-- The rational `ℓ`-adic Tate module of an abelian variety of dimension `d` over an
algebraically closed field in which `ℓ` is invertible has dimension `2 d`. Milne, *Abelian
Varieties* (in *Arithmetic Geometry*), Remark 8.4. -/
public theorem finrank_rationalTate (hl : (ℓ : k) ≠ 0) (a : G.AbVar) {d : ℕ}
    (hd : ∀ x, G.alg.π.rdim x = d) : finrank ℚ_[ℓ] (Tate.V G.ratPt ℓ) = 2 * d :=
  (finrank_eq hl a).trans (finrank_cohomQ hl a hd)

/-- For an abelian variety over an algebraically closed field in which `ℓ` is invertible, the
Kummer map from the dual of the rational Tate module to `H¹_ét(G, ℚ_ℓ)` is bijective. -/
public theorem kummer_bijective (hl : (ℓ : k) ≠ 0) (a : G.AbVar) :
    Function.Bijective (FFPoly.Kummer.rational hl a.toGood) := by
  have := Finiteness.functionBSD
  have := a.smooth
  have := (Finiteness.smooth G.alg.π hl).finiteQ
  have := Tate.finiteV _ _ (FFPoly.finite_torsion a.toGood (Sp.pt (.id k)) hl)
  have hi := FFPoly.Kummer.rational_inj hl a.toGood
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq.trans (finrank_eq hl a))).mp hi⟩

/-- The determinant of an isogeny of an abelian variety over an algebraically closed field on the
rational `ℓ`-adic Tate module is its degree, for `ℓ` invertible in the field. -/
public theorem det_rationalTate_of_isogeny (hl : (ℓ : k) ≠ 0) (a : G.AbVar) (f : G ⟶ G)
    (hf : AGp.Isogeny f) :
    LinearMap.det (Tate.map ℓ (f.pt (Sp.pt (.id k)))) = (f.degree : ℚ_[ℓ]) := by
  have := Finiteness.functionBSD
  have := a.smooth
  have := (Finiteness.smooth G.alg.π hl).finiteQ
  have := Tate.finiteV _ _ (FFPoly.finite_torsion a.toGood (Sp.pt (.id k)) hl)
  have cp := FFPoly.dual_transfer (kummer_bijective hl a)
    (FFPoly.Kummer.rational_pull hl a.toGood a.toGood f)
  rw [← det_pullQ hl a f hf, LinearMap.det_eq_sign_charpoly_coeff,
    LinearMap.det_eq_sign_charpoly_coeff, cp, finrank_eq hl a]

end SectionConjecture.Standard.TateDegree
