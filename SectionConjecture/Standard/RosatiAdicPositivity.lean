import Mathlib.Algebra.Module.Rat
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.TensorProduct.Finite
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Quasi
import TauCeti.Algebra.Module.Torsion.TateModule
import SectionConjecture.Standard.TateCohomology
import SectionConjecture.Standard.Rosati.EulerPowers
import SectionConjecture.Standard.Rosati.PullbackSection
import SectionConjecture.Standard.Rosati.TwistPositivity
import SectionConjecture.Standard.TateDegree
import SectionConjecture.Foundations.PositiveInvolution
import SectionConjecture.Standard.EndFinite.Main
import SectionConjecture.Standard.PolarizationSquare
import SectionConjecture.Standard.PolarizationTranslation
import SectionConjecture.LogBound.Projection.Recovery

/-!
# The `ℓ`-adic trace on `End⁰(G)` and positivity of the Rosati involution

For an abelian variety `G` over an algebraically closed field `k`, `End(G)` is
`LogBound.Projection.ring G k`, the represented endomorphisms of `G(k)`. It acts on the Tate
module `T_ℓ G = lim G(k)[ℓⁿ]` (`endTateRep`), and `adicTrace G ℓ` is the trace of this action
extended `ℚ`-linearly to `End⁰(G) = ℚ ⊗ End(G)`, that is, the trace on `V_ℓ G = ℚ_ℓ ⊗ T_ℓ G`.
This is the trace for which the books state positivity of the Rosati involution.

* `module_finite_ring`: `End(G)` is a finitely generated abelian group.
* `Rosati.pointMap_bijective` identifies `End(G)` with endomorphisms of the group scheme.
* `Rosati.exists_adjoint` constructs a common positive integral multiple of the Rosati adjoint.
* `exists_rosati_adicTrace_pos`: positivity of the Rosati involution for the `ℓ`-adic trace.
-/

open SAV TauCeti
open scoped TensorProduct

namespace SectionConjecture.Standard

noncomputable section

variable {k : Type} [Field k]

/-- The `ℓ`-adic representation `f ↦ T_ℓ f` of `End(G)` on the Tate module
`T_ℓ G = lim G(k)[ℓⁿ]`. -/
def endTateRep (G : AbVar k) (ℓ : ℕ) [Fact ℓ.Prime] :
    LogBound.Projection.ring G k →+* Module.End ℤ_[ℓ] (TateModule ℓ (G.Point k)) where
  toFun f := TateModule.mapLinearMap f.val
  map_one' := LinearMap.ext fun _ => TateModule.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => TateModule.ext fun _ => rfl
  map_zero' := LinearMap.ext fun _ => TateModule.ext fun _ => rfl
  map_add' _ _ := LinearMap.ext fun _ => TateModule.ext fun _ => rfl

/-- The trace on `V_ℓ G` of an element of `End⁰(G) = ℚ ⊗ End(G)`: the `ℚ`-linear extension of
`f ↦ Tr (T_ℓ f)`, with values in `ℚ_ℓ`. -/
def adicTrace (G : AbVar k) (ℓ : ℕ) [Fact ℓ.Prime] :
    ℚ ⊗[ℤ] LogBound.Projection.ring G k →ₗ[ℚ] ℚ_[ℓ] :=
  (TensorProduct.lift (LinearMap.mk₂ ℤ
    (fun (q : ℚ) f => (q : ℚ_[ℓ]) * ((LinearMap.trace ℤ_[ℓ] _ (endTateRep G ℓ f) : ℤ_[ℓ]) : ℚ_[ℓ]))
    (fun _ _ _ => by rw [Rat.cast_add, add_mul])
    (fun _ _ _ => by simp only [zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast, mul_assoc])
    (fun _ _ _ => by rw [map_add, map_add, PadicInt.coe_add, mul_add])
    (fun _ _ _ => by
      rw [map_zsmul, map_zsmul]
      simp only [zsmul_eq_mul, PadicInt.coe_mul, PadicInt.coe_intCast]
      ring))).toAddMonoidHom.toRatLinearMap

theorem adicTrace_tmul (G : AbVar k) (ℓ : ℕ) [Fact ℓ.Prime] (q : ℚ)
    (f : LogBound.Projection.ring G k) :
    adicTrace G ℓ (q ⊗ₜ f) =
      (q : ℚ_[ℓ]) * ((LinearMap.trace ℤ_[ℓ] _ (endTateRep G ℓ f) : ℤ_[ℓ]) : ℚ_[ℓ]) :=
  rfl

/-- The `ℓ`-adic trace is a trace form: `Tr (x y) = Tr (y x)`. -/
theorem adicTrace_mul_comm (G : AbVar k) (ℓ : ℕ) [Fact ℓ.Prime]
    (x y : ℚ ⊗[ℤ] LogBound.Projection.ring G k) :
    adicTrace G ℓ (x * y) = adicTrace G ℓ (y * x) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [add_mul, mul_add, map_add, map_add, hx, hx']
  | tmul q f =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => rw [add_mul, mul_add, map_add, map_add, hy, hy']
    | tmul r g =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        adicTrace_tmul, adicTrace_tmul, (endTateRep G ℓ).map_mul f g, (endTateRep G ℓ).map_mul g f,
        LinearMap.trace_mul_comm, mul_comm q]

/-- **Standard result.** The endomorphism group of an abelian variety is a free `ℤ`-module of
finite rank, at most `4 g²` for `g = dim G`. Milne, *Abelian Varieties*, Chapter I, Theorem
10.15; Edixhoven–van der Geer–Moonen, *Abelian Varieties*, Corollary (12.11); Mumford, *Abelian
Varieties*, §19, Theorem 3. Here `End(G)` is `LogBound.Projection.ring G k`, the represented
endomorphisms of the geometric points: since `k` is algebraically closed and `G` is reduced, a
morphism `G → G` is determined by its action on `G(k)`, and one that fixes `0` is a
homomorphism (Mumford, §4, Corollary 1), so this group is `End(G)`.

The proof is in `Standard/EndFinite/`: `End(G) / ℓ` acts faithfully on the finite group
`G(k)[ℓ]` for `ℓ` invertible in `k`, and degrees of line bundles on curves in `G` give
homomorphisms `End(G) → ℤ` that separate points. The bound `4 g²` is not proved. -/
theorem module_finite_ring [IsAlgClosed k] (G : AbVar k) :
    Module.Finite ℤ (LogBound.Projection.ring G k) :=
  EndFinite.finite_ring G

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open LogBound.Vertical

namespace Rosati

/-- The action on points of the endomorphism ring of the group scheme. -/
def pointMap (G : AbVar k) : (model G).End →+* LogBound.Projection.ring G k where
  toFun f := ⟨(points G k).symm.toAddMonoidHom.comp
      ((f.pt (base k k)).comp (points G k).toAddMonoidHom), f.asOver, fun x => by
    apply ((model G).evalOver (base k k)).injective
    exact ((points G k).apply_symm_apply (f.pt _ (points G k x))).trans
      (AGp.evalOver_asOver (s := base k k) f (Additive.toMul x)).symm⟩
  map_zero' := by ext x; exact (points G k).symm.map_zero
  map_add' f g := by ext x; exact (points G k).symm.map_add _ _
  map_one' := by ext x; exact (points G k).symm_apply_apply x
  map_mul' f g := by
    ext x
    change (points G k).symm (f.pt _ (g.pt _ _)) =
      (points G k).symm (f.pt _ (points G k ((points G k).symm (g.pt _ _))))
    rw [AddEquiv.apply_symm_apply]

variable [IsAlgClosed k]

/-- Geometric points detect morphisms out of a reduced scheme. Rigidity ensures that each
represented endomorphism of the points comes from a group homomorphism. -/
theorem pointMap_bijective (G : AbVar k) : Function.Bijective (pointMap G) := by
  constructor
  · intro f g h
    have := (model_abVar G).smooth
    have : IsReduced (model G).alg.X := Smooth.isReduced (model G).alg.π
    apply AGp.alg_injective
    apply SFT.Hom.ext_geom (base k k)
    intro p
    simp only [AGp.alg_pt]
    congr 1
    obtain ⟨x, hx⟩ := (points G k).surjective (((model G).rawEquiv _).symm p)
    rw [← hx]
    exact (points G k).symm.injective (congrArg (fun q => q.val x) h)
  · intro f
    obtain ⟨u, hu⟩ := (show AV.Represented f.val from f.property)
    have := IsogenyFactor.isMonHom_of_points hu
    obtain ⟨F, hF⟩ := IsogenyFactor.exists_agpHom u
    refine ⟨F, Subtype.ext (AddMonoidHom.ext fun x => ?_)⟩
    exact (points G k).symm_apply_eq.mpr (IsogenyFactor.pt_points hu hF x)

omit [IsAlgClosed k] in
/-- Compose the dual of `f` with `l` and a quasi-inverse `v` of `l`. -/
private theorem exists_scaled {A D : AGp (Sp k)} {P : AGp.Bi A D} (hP : AGp.IsDual A D P)
    {l : A ⟶ D} {v : D ⟶ A} {m : ℕ} (hv : v ≫ l = m • 𝟙 D) (f : A.End) :
    ∃ g : A.End, ∀ {X : Scheme} {s : X ⟶ Sp k} (x y : Sec A s),
      P.eval x (Sec.map l (Sec.map g y)) = m • P.eval (Sec.map f x) (Sec.map l y) := by
  obtain ⟨a, ha, -⟩ := hP.adjoint hP f
  refine ⟨l ≫ a ≫ v, fun x y => ?_⟩
  have h := congrArg (fun T => AGp.Bi.eval T x (Sec.map l y)) ha
  simp only [AGp.Bi.eval_pull, Sec.map_id] at h
  rw [← Sec.map_comp, Category.assoc, Category.assoc, hv, Sec.map_comp, Sec.map_comp,
    Sec.map_nsmulHom, Sec.map_id, hP.bi.nsmul_right, h]

omit [IsAlgClosed k] in
/-- The universal property of the dual determines `l ∘ f`. Composing with `v` and cancelling
the faithfully flat multiplication map gives uniqueness of `f`. -/
private theorem uniq_scaled {A D : AGp (Sp k)} {P : AGp.Bi A D} (hP : AGp.IsDual A D P)
    {l : A ⟶ D} {v : D ⟶ A} {m : ℕ} (hm : 0 < m) (hl : l ≫ v = m • 𝟙 A) {f g : A.End}
    (h : ∀ {X : Scheme} {s : X ⟶ Sp k} (x y : Sec A s),
      P.eval x (Sec.map l (Sec.map f y)) = P.eval x (Sec.map l (Sec.map g y))) :
    f = g := by
  obtain ⟨_, _, _⟩ := AGp.DualTheory.mul hP.left m hm.ne'
  have := (m • 𝟙 A).epi_of_fpqc
  rw [← cancel_epi (m • 𝟙 A), Preadditive.nsmul_comp, Preadditive.nsmul_comp,
    Category.id_comp, Category.id_comp]
  have he : P.pull (𝟙 _) (f ≫ l) = P.pull (𝟙 _) (g ≫ l) := by
    apply AGp.Bi.ext
    intro X s x y
    rw [AGp.Bi.eval_pull, AGp.Bi.eval_pull, Sec.map_id, Sec.map_comp, Sec.map_comp, h]
  have e := (hP.universal hP.left _ (hP.bi.pull (𝟙 _) (g ≫ l))).unique he rfl
  simpa only [Category.assoc, hl, Preadditive.comp_nsmul, Category.comp_id] using
    congrArg (· ≫ v) e

omit [IsAlgClosed k] in
/-- Given a polarization `l`, choose `m > 0` such that `a(f) = m f†` is integral for all
endomorphisms `f`. The adjunction on sections and symmetry of the polarization pairing give
the two laws of the involution with denominators cleared. -/
theorem exists_adjoint {A D : AGp (Sp k)} {P : AGp.Bi A D} (hP : AGp.IsDual A D P)
    {l : A ⟶ D} {L : A.alg.X.Pic} (hl : AGp.PolarEquation P L l) (hi : AGp.Isogeny l) :
    ∃ (m : ℕ) (a : A.End →+ A.End), 0 < m ∧ (∀ f g, m • a (f * g) = a g * a f) ∧
      (∀ f, a (a f) = m • (m • f)) ∧
      ∀ f, ∀ {X : Scheme} {s : X ⟶ Sp k} (x y : Sec A s),
        P.eval x (Sec.map l (Sec.map (a f) y)) = m • P.eval (Sec.map f x) (Sec.map l y) := by
  obtain ⟨m, v, hm, hv, hv'⟩ := AGp.IsogenyTheory.quasiInv hi
  choose a ha using exists_scaled hP hv'
  have hadd (f g : A.End) : a (f + g) = a f + a g := by
    apply uniq_scaled hP (Nat.pos_of_ne_zero hm) hv
    intro X s x y
    rw [ha, Sec.map_addHom, hP.bi.add_left, smul_add, Sec.map_addHom, map_add,
      hP.bi.add_right, ha, ha]
  refine ⟨m, AddMonoidHom.mk' a hadd, Nat.pos_of_ne_zero hm, ?_, ?_, ha⟩
  · intro f g
    change m • a (f * g) = a g * a f
    apply uniq_scaled hP (Nat.pos_of_ne_zero hm) hv
    intro X s x y
    rw [Sec.map_nsmulHom, map_nsmul, hP.bi.nsmul_right, ha, AGp.end_mul, AGp.end_mul,
      Sec.map_comp, Sec.map_comp, ha, ha]
  · intro f
    change a (a f) = m • (m • f)
    have symm {X : Scheme} {s : X ⟶ Sp k} (x y : Sec A s) :
        P.eval x (Sec.map l y) = P.eval y (Sec.map l x) := by
      rw [hl, hl, add_comm, sub_right_comm]
    apply uniq_scaled hP (Nat.pos_of_ne_zero hm) hv
    intro X s x y
    rw [ha, symm (Sec.map (a f) x), ha, symm (Sec.map f y), Sec.map_nsmulHom,
      Sec.map_nsmulHom, map_nsmul, map_nsmul, hP.bi.nsmul_right, hP.bi.nsmul_right]

omit [IsAlgClosed k] in
private theorem isogeny_polarization {A D : AGp (Sp k)} {P : AGp.Bi A D}
    (hP : AGp.IsDual A D P) {L : A.alg.X.Line} (hL : L.IsAmple)
    {l : A ⟶ D} (hl : AGp.PolarEquation P (A.alg.X.pic L) l) :
    AGp.Isogeny l :=
  AGp.IsogenyTheory.of_finite hP.left hP.right l
    (hl.finite hP.bi hP.left hL) (AGp.DualTheory.dim hP).le

/-- **Standard result.** The degree of the polarization of an ample line bundle `L` is
`χ(L)²`. Milne, *Abelian Varieties* (in *Arithmetic Geometry*, revised notes), Theorem 13.3(a).
Ampleness makes `l` an isogeny. Its degree is the finite flat rank at the origin, including
the inseparable part.

Following van der Geer–Moonen, *Abelian Varieties*, Chapter IX, proof of Theorem (9.11),
equations (8)–(12), `degree_of_polar_isogeny` computes the Euler characteristic of
`(1 × l)^*P ⊗ p₂^*L` on `A × A` twice. Poincaré cohomology gives `(-1)^dim A * deg(l)`.
By `PolarEquation` the same bundle is the external product of `L` and `L⁻¹` for the
projections `(x, y) ↦ x + y` and `(x, y) ↦ x`. Künneth gives the product of the two Euler characteristics.
Apply this calculation to every positive tensor power. The product of the two twist
polynomials is a nonzero monomial, so the Euler characteristics of the bundle and
its inverse have equal absolute value. This yields the square formula.

The absolute formula uses `h_poincare_isogeny`. The relative formula
`scaled_degree_of_polar_isogeny` suffices for the Rosati argument for §2,
`lemma:real-calculus`, of *The Abelian Zilber–Pink Conjecture* (24 September 2026). -/
theorem degree_polarization {A D : AGp (Sp k)} {P : AGp.Bi A D} (hP : AGp.IsDual A D P)
    (L : A.alg.X.Line) (hL : L.IsAmple) (l : A ⟶ D) (hl : AGp.PolarEquation P (A.alg.X.pic L) l) :
    (l.degree : ℤ) = (L.euler A.alg.π) ^ 2 := by
  exact degree_of_polar_isogeny hP L (isogeny_polarization hP hL hl) hl

/-- The torsion levels of `G(k)` have the cardinalities of those of a free module of finite
rank, in any characteristic different from `ℓ`. -/
private theorem exists_card_level (G : AbVar k) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    ∃ r, ∀ n, Nat.card (TateModuleLevel ℓ (G.Point k) n) = (ℓ ^ n) ^ r := by
  have a := model_abVar G
  obtain ⟨d, hd⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.exists_dim a.toGood
  refine ⟨2 * d, fun n => ?_⟩
  rw [← TateDegree.card_torsion hℓ a hd n]
  refine Nat.card_congr ((points G k).toEquiv.subtypeEquiv fun x => ?_)
  refine AddSubgroup.torsionBy.nsmul_iff.trans ?_
  rw [← (points G k).map_eq_zero_iff, map_nsmul]
  rfl

/-- **Standard result.** The determinant of an isogeny on the Tate module equals its degree.
Milne, *Abelian Varieties* (in *Arithmetic Geometry*, revised notes), Proposition 12.9, or
Milne, *Abelian Varieties* (course notes), Chapter I, Proposition 10.20. The equality over
`ℚ_ℓ` descends to `ℤ_ℓ` by injectivity.

The main step is `TateDegree.det_rationalTate_of_isogeny`. In openai/math the determinant of an
isogeny on `H¹_ét(G, ℚ_ℓ)` is computed as its degree over any algebraically closed field. The
Kummer map from the dual of `V_ℓ G` to `H¹_ét(G, ℚ_ℓ)` is injective and equivariant, and it is
bijective because both sides have dimension `2 dim G`. -/
theorem det_endTateRep_of_isogeny (G : AbVar k) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) (f : (model G).End) (hf : AGp.Isogeny f) :
    LinearMap.det (endTateRep G ℓ (pointMap G f)) = (f.degree : ℤ_[ℓ]) := by
  obtain ⟨r, hr⟩ := exists_card_level G ℓ hℓ
  have := TateModule.finite_of_natCard hr
  have := TateModule.free_of_natCard hr
  let e := points G k
  let φ := f.pt (base k k)
  let E := LinearEquiv.ofBijective _
    (OAI.AlgebraicGeometry.FunctionFieldBSD.Tate.map_bijective ℓ (f := e.toAddMonoidHom)
      e.bijective)
  let U := (tateModuleRatEquiv (G.Point k) ℓ).trans E
  have h : U.conj ((endTateRep G ℓ (pointMap G f)).baseChange ℚ_[ℓ]) =
      OAI.AlgebraicGeometry.FunctionFieldBSD.Tate.map ℓ φ := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := U.surjective y
    rw [LinearEquiv.conj_apply_apply, U.symm_apply_apply]
    refine (congrArg E (LinearMap.congr_fun
      (tateModuleRatEquiv_map ℓ (pointMap G f).val) x)).trans ?_
    exact OAI.AlgebraicGeometry.FunctionFieldBSD.Tate.map_comm ℓ
      (fun x => e.apply_symm_apply (φ (e x))) _
  have hd : ((LinearMap.det (endTateRep G ℓ (pointMap G f)) : ℤ_[ℓ]) : ℚ_[ℓ]) = f.degree :=
    (((endTateRep G ℓ (pointMap G f)).det_baseChange (A := ℚ_[ℓ])).symm.trans
      (LinearMap.det_conj _ U).symm).trans ((congrArg LinearMap.det h).trans
        (TateDegree.det_rationalTate_of_isogeny hℓ (model_abVar G) f hf))
  exact Subtype.ext (hd.trans (PadicInt.coe_natCast _).symm)

/-- **Standard result.** For ample `L, H` and a nonzero endomorphism `f`, the Euler
characteristic of `L ⊗ (f^*H)^n` is a rational polynomial with positive constant and linear
terms. Milne, *Abelian Varieties* (in *Arithmetic Geometry*, revised notes), Theorem 13.3(b)
and the positivity argument in Theorem 17.3.

Finite differences give polynomiality. The relative degree formula and positivity
for high powers give the scaling law for ample bundles. A section of a power of `H`
cuts a nonempty divisor on pullback by `f`. Comparing ample twists on this divisor
bounds the slopes of the polynomial at every natural number by multiples of its slope
at zero. If the latter vanished, the polynomial would be constant, contradicting
positivity on the divisor. -/
theorem exists_euler_polynomial {A : AGp (Sp k)} (hA : A.AbVar)
    (L H : A.alg.X.Line) (hL : L.IsAmple) (hH : H.IsAmple)
    (f : A.End) (hf : f ≠ 0) :
    ∃ P : Polynomial ℚ, 0 < P.coeff 0 ∧ 0 < P.coeff 1 ∧
      ∀ n : ℕ, P.eval (n : ℚ) = ((L * (f.alg.hom.lineMap H) ^ n).euler A.alg.π : ℚ) := by
  have := hA.proper
  have := hA.toGood.geomIntegral
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.alg.π
  obtain ⟨d, hd⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.exists_dim hA.toGood
  obtain ⟨r, s, hr, hs, hne, hn⟩ := exists_pullback_section hA H hH f hf
  exact exists_positive_twist_polynomial A.alg.π L (f.alg.hom.lineMap H) d hL
    (ample_mul_pullback_pow L H hL hH f)
    (euler_powers_of_scaled_degree hA hd (fun {D P} hP =>
      ⟨|P.euler (A.prod D).alg.π|, fun M hM _ hl =>
        scaled_degree_of_polar_isogeny hP M (isogeny_polarization hP hM hl) hl⟩))
    r s hr hs hne hn

/-- For `g = m f†`, the polarization of `L ⊗ (f^*(L^m))^n` equals `l ∘ (1 + n g f)`. -/
private theorem degree_one_add_adjoint_mul {A D : AGp (Sp k)} {P : AGp.Bi A D}
    (hP : AGp.IsDual A D P) {L : A.alg.X.Line} (hL : L.IsAmple)
    {l : A ⟶ D} (hl : AGp.PolarEquation P (A.alg.X.pic L) l)
    (f g : A.End) (m : ℕ)
    (hg : ∀ {X : Scheme} {s : X ⟶ Sp k} (x y : Sec A s),
      P.eval x (Sec.map l (Sec.map g y)) = m • P.eval (Sec.map f x) (Sec.map l y))
    (n : ℕ) :
    AGp.Isogeny (1 + n • (g * f)) ∧ ((1 + n • (g * f) : A.End).degree : ℤ) *
      (L.euler A.alg.π) ^ 2 = ((L * (f.alg.hom.lineMap (L ^ m)) ^ n).euler A.alg.π) ^ 2 := by
  let b := 1 + n • (g * f)
  let M := L * (f.alg.hom.lineMap (L ^ m)) ^ n
  have ha : M.IsAmple := by
    obtain ⟨r, hr, h⟩ := hL.exists_globallyGenerated
    unfold M
    rw [← LineBundle.isAmple_pow_iff hr, mul_pow, pow_right_comm, ← map_pow, pow_right_comm]
    exact (hL.pow hr).mul_globallyGenerated (((h.pow m).pull f.alg.hom).pow _)
  have hb : AGp.PolarEquation P (A.alg.X.pic M) (b ≫ l) := by
    intro X s x y
    unfold M b
    rw [Sec.map_comp, Sec.map_addHom, AGp.end_one, Sec.map_id, Sec.map_nsmulHom, AGp.end_mul,
      Sec.map_comp, map_add, map_nsmul, hP.bi.add_right, hP.bi.nsmul_right, hg, hl, hl,
      ← map_add (Sec.map f) x y, Sec.map_hom f (x + y)]
    simp only [Sec.map_hom, Scheme.pic_mul, Scheme.pic_pow, ← Scheme.Hom.picMap_pic,
      map_add, map_nsmul, Scheme.Hom.picMap_picMap, smul_sub]
    abel
  have hj := isogeny_polarization hP ha hb
  have : IsFinite (b.alg.hom ≫ l.alg.hom) := by
    rw [← SFT.comp_hom, ← AGp.comp_alg]
    exact hj.finite
  have hi := AGp.IsogenyTheory.of_finite hP.left hP.left b (IsFinite.of_comp _ l.alg.hom) le_rfl
  refine ⟨hi, ?_⟩
  -- Use the same Poincaré factor on both sides, without dividing by it.
  have hiL := isogeny_polarization hP hL hl
  have he := scaled_degree_of_polar_isogeny hP M hj hb
  rw [AGp.IsogenyTheory.degree_comp hP.left hP.left hP.right hi hiL,
    Nat.cast_mul, mul_assoc, scaled_degree_of_polar_isogeny hP L hiL hl] at he
  exact he

end Rosati

open Polynomial

/-- The coefficient of `X` in `det(1 + X A)` is the trace of `A`. This also holds with
Mathlib's conventions for a module without a finite basis, where the determinant and trace
are constant one and zero respectively. -/
private theorem exists_det_polynomial {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]
    (A : Module.End R T) :
    ∃ D : R[X], D.coeff 1 = LinearMap.trace R T A ∧
      ∀ n : ℕ, D.eval (n : R) = LinearMap.det (1 + n • A) := by
  classical
  by_cases h : ∃ s : Finset T, Nonempty (Module.Basis s R T)
  · obtain ⟨s, ⟨b⟩⟩ := h
    let M := LinearMap.toMatrix b b A
    refine ⟨(1 + (X : R[X]) • M.map C).det, ?_, fun n => ?_⟩
    · rw [Matrix.coeff_det_one_add_X_smul_one, LinearMap.trace_eq_matrix_trace R b]
    · rw [← LinearMap.det_toMatrix b, map_add, map_nsmul, LinearMap.toMatrix_one]
      simp [M, eval_det]
      rw [(Nat.cast_commute n _).eq]
  · exact ⟨1, by simp [LinearMap.trace, h, coeff_one], fun _ => by simp [LinearMap.coe_det, h]⟩

/-- Compare linear terms of `det(1 + X A) P(0)² = P(X)²` after extending scalars to `ℚ_ℓ`. -/
private theorem trace_pos_of_det_square {ℓ : ℕ} [Fact ℓ.Prime] {T : Type*}
    [AddCommGroup T] [Module ℤ_[ℓ] T] (A : Module.End ℤ_[ℓ] T)
    (P : ℚ[X]) (h₀ : 0 < P.coeff 0) (h₁ : 0 < P.coeff 1)
    (h : ∀ n : ℕ, ((LinearMap.det (1 + n • A) : ℤ_[ℓ]) : ℚ_[ℓ]) * (P.coeff 0 : ℚ_[ℓ]) ^ 2 =
      ((P.eval (n : ℚ) : ℚ) : ℚ_[ℓ]) ^ 2) :
    ∃ q : ℚ, 0 < q ∧ ((LinearMap.trace ℤ_[ℓ] T A : ℤ_[ℓ]) : ℚ_[ℓ]) = q := by
  obtain ⟨D, hD, heval⟩ := exists_det_polynomial A
  have hpoly : D.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) * C ((P.coeff 0 : ℚ_[ℓ]) ^ 2) =
      (P.map (algebraMap ℚ ℚ_[ℓ])) ^ 2 := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ_[ℓ]))).mono ?_
    rintro _ ⟨n, rfl⟩
    have hmap {R : Type} [CommRing R] (f : R →+* ℚ_[ℓ]) (Q : R[X]) :
        (Q.map f).eval (n : ℚ_[ℓ]) = f (Q.eval (n : R)) := by
      simpa only [map_natCast] using eval_map_apply (p := Q) f (n : R)
    simp only [Set.mem_ofPred_eq, eval_mul, eval_C, eval_pow, hmap, heval]
    exact h n
  have he := congrArg (fun Q : ℚ_[ℓ][X] => Q.coeff 1) hpoly
  have coeff_sq (Q : ℚ_[ℓ][X]) : (Q ^ 2).coeff 1 = 2 * Q.coeff 0 * Q.coeff 1 := by
    rw [pow_two, mul_coeff_one]
    ring
  simp only [coeff_mul_C, coeff_sq, coeff_map, hD, PadicInt.algebraMap_apply,
    show ∀ x : ℚ, algebraMap ℚ ℚ_[ℓ] x = x from fun _ => rfl] at he
  refine ⟨2 * P.coeff 1 / P.coeff 0, by positivity, ?_⟩
  have hz : (P.coeff 0 : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast h₀.ne'
  rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, eq_div_iff hz]
  apply mul_right_cancel₀ hz
  rw [mul_assoc, ← pow_two, he]
  ring

private theorem exists_integral_multiple {M : Type*} [AddCommGroup M] (x : ℚ ⊗[ℤ] M) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : M, (1 : ℚ) ⊗ₜ[ℤ] a = n • x := by
  induction x using TensorProduct.inductionOn with
  | tmul q a =>
    refine ⟨q.den, q.den_pos, q.num • a, ?_⟩
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', nsmul_eq_mul, Rat.den_mul_eq_num,
      zsmul_eq_mul, mul_one]
  | add x y hx hy =>
    obtain ⟨n, hn, a, ha⟩ := hx
    obtain ⟨m, hm, b, hb⟩ := hy
    refine ⟨n * m, Nat.mul_pos hn hm, m • a + n • b, ?_⟩
    rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      ha, hb, ← mul_smul, ← mul_smul, smul_add, mul_comm m n]

private theorem positive_rat_of_nsmul {ℓ : ℕ} [Fact ℓ.Prime] {z : ℚ_[ℓ]} {m : ℕ}
    (hm : 0 < m) (h : ∃ q : ℚ, 0 < q ∧ m • z = q) :
    ∃ q : ℚ, 0 < q ∧ z = q := by
  obtain ⟨q, hq, eq⟩ := h
  refine ⟨q / m, by positivity, ?_⟩
  have hz : (m : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Rat.cast_div, Rat.cast_natCast, eq_div_iff hz, mul_comm, ← nsmul_eq_mul, eq]

/-- Transport the integral map across the endomorphism ring isomorphism and divide
by its common denominator after extending scalars to `ℚ`. -/
private theorem rational_adjoint {R S : Type*} [Ring R] [Ring S]
    (e : R →+* S) (he : Function.Bijective e)
    {m : ℕ} (hm : 0 < m) (a : R →+ R)
    (hmul : ∀ f g, m • a (f * g) = a g * a f) (hinv : ∀ f, a (a f) = m • (m • f)) :
    ∃ σ : ℚ ⊗[ℤ] S →ₗ[ℚ] ℚ ⊗[ℤ] S,
      (∀ x y, σ (x * y) = σ y * σ x) ∧ (∀ x, σ (σ x) = x) ∧
      ∀ f, m • σ ((1 : ℚ) ⊗ₜ e f) = (1 : ℚ) ⊗ₜ e (a f) := by
  let E := RingEquiv.ofBijective e he
  let b := e.toAddMonoidHom.comp (a.comp E.symm.toAddMonoidHom)
  let B := b.toIntLinearMap.baseChange ℚ
  have hb (q : ℚ) (x : R) : B (q ⊗ₜ e x) = q ⊗ₜ e (a x) := by
    change q ⊗ₜ[ℤ] e (a (E.symm (E x))) = _
    rw [E.symm_apply_apply]
  have hB (x y : ℚ ⊗[ℤ] S) : m • B (x * y) = B y * B x := by
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => rw [add_mul, map_add, map_add, smul_add, hx, hx', mul_add]
    | tmul q f =>
      obtain ⟨f, rfl⟩ := he.surjective f
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => rw [mul_add, map_add, map_add, smul_add, hy, hy', add_mul]
      | tmul r g =>
        obtain ⟨g, rfl⟩ := he.surjective g
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, hb, hb, hb,
          Algebra.TensorProduct.tmul_mul_tmul, ← TensorProduct.tmul_smul, ← map_nsmul,
          hmul, map_mul, mul_comm q]
  have hi (x : ℚ ⊗[ℤ] S) : B (B x) = m • m • x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, smul_add, smul_add, hx, hy]
    | tmul q f =>
      obtain ⟨f, rfl⟩ := he.surjective f
      rw [hb, hb, hinv, map_nsmul, map_nsmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  let σ := (m : ℚ)⁻¹ • B
  have hσ (x) : m • σ x = B x := by
    unfold σ
    rw [← Nat.cast_smul_eq_nsmul ℚ, LinearMap.smul_apply,
      smul_inv_smul₀ (by exact_mod_cast hm.ne')]
  have : IsAddTorsionFree (ℚ ⊗[ℤ] S) := .of_module_rat _
  have cancel {x y : ℚ ⊗[ℤ] S} (h : m • m • x = m • m • y) : x = y :=
    smul_right_injective _ hm.ne' (smul_right_injective _ hm.ne' h)
  refine ⟨σ, fun x y => cancel ?_, fun x => cancel ?_, fun f => (hσ _).trans (hb _ f)⟩
  · rw [hσ, hB, ← smul_mul_assoc, ← mul_smul_comm, hσ, hσ]
  · rw [hσ, ← map_nsmul, hσ, hi]

open Rosati

/-- **Standard result.** Positivity of the Rosati involution, for the `ℓ`-adic trace. Let `G`
be an abelian variety over an algebraically closed field `k` and `ℓ` a prime different from the
characteristic of `k`. Then `End⁰(G) = ℚ ⊗ End(G)` has a `ℚ`-linear anti-automorphism `σ` of
order two (the Rosati involution `f† = λ⁻¹ ∘ f^∨ ∘ λ` of a polarization `λ`) such that for
`x ≠ 0` the trace of `x σ(x)` on `V_ℓ G` is a positive rational number. Milne, *Abelian
Varieties*, Chapter I, §14 and Theorem 14.3; Edixhoven–van der Geer–Moonen, *Abelian
Varieties*, (12.23) and Theorem 12.26 (ii); Mumford, *Abelian Varieties*, §20 and §21,
Theorem 1. The books state positivity for the trace of the characteristic polynomial of
`x σ(x)`; that polynomial is the characteristic polynomial of `x σ(x)` on `V_ℓ G` (Milne,
Proposition 10.20; Edixhoven–van der Geer–Moonen, Theorem (12.18); Mumford, §19, Theorem 4),
so the two traces agree. Here `adicTrace G ℓ` is that trace on `V_ℓ G`, the `ℚ`-linear extension
of `f ↦ Tr (T_ℓ f)`, where `T_ℓ G = lim G(k)[ℓⁿ]` is free of rank `2 dim G` over `ℤ_ℓ` (Milne,
Proposition 10.5).

The proof takes an integral multiple `a(f) = m f†` common to all endomorphisms.
For nonzero integral `f`, put `P(n) = χ(L ⊗ (f^*(L^m))^n)`. Multiplicativity of degree gives
`det(1 + n T_ℓ(a(f) f)) P(0)² = P(n)²`. Comparing linear terms recovers the positive rational
trace `2 P'(0) / P(0)` of `a(f) f`. Cyclicity of trace and clearing denominators give the result. -/
theorem exists_rosati_adicTrace_pos [IsAlgClosed k] (G : AbVar k) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) :
    ∃ σ : ℚ ⊗[ℤ] LogBound.Projection.ring G k →ₗ[ℚ] ℚ ⊗[ℤ] LogBound.Projection.ring G k,
      (∀ x y, σ (x * y) = σ y * σ x) ∧ (∀ x, σ (σ x) = x) ∧
      ∀ x, x ≠ 0 → ∃ q : ℚ, 0 < q ∧ adicTrace G ℓ (x * σ x) = q := by
  have hA := model_abVar G
  obtain ⟨L, hL⟩ := hA.ample_exists
  obtain ⟨D, P, l, hP, -, hl⟩ := Theta.exists_polar hA ((model G).alg.X.pic L)
  obtain ⟨m, a, hm, hmul, hinv, hadj⟩ := exists_adjoint hP hl (isogeny_polarization hP hL hl)
  have he := pointMap_bijective G
  obtain ⟨σ, hσmul, hσinv, hσ⟩ :=
    rational_adjoint (pointMap G) he hm a hmul hinv
  refine ⟨σ, hσmul, hσinv, fun x hx => ?_⟩
  obtain ⟨r, hr, z, hz⟩ := exists_integral_multiple x
  obtain ⟨f, rfl⟩ := he.surjective z
  have hf : f ≠ 0 := by
    intro h
    have : IsAddTorsionFree (ℚ ⊗[ℤ] LogBound.Projection.ring G k) := .of_module_rat _
    apply hx
    apply smul_right_injective _ hr.ne'
    change r • x = r • (0 : ℚ ⊗[ℤ] LogBound.Projection.ring G k)
    rw [← hz, h, map_zero, TensorProduct.tmul_zero, smul_zero]
  apply positive_rat_of_nsmul (Nat.mul_pos hr hr)
  rw [← map_nsmul, mul_smul, ← smul_mul_assoc, ← mul_smul_comm, ← map_nsmul, ← hz,
    adicTrace_mul_comm]
  apply positive_rat_of_nsmul hm
  rw [← map_nsmul, ← smul_mul_assoc, hσ, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    ← map_mul, adicTrace_tmul, Rat.cast_one, one_mul]
  obtain ⟨Q, h₀, h₁, heval⟩ := exists_euler_polynomial hA L (L ^ m) hL (hL.pow hm) f hf
  have hQ : Q.coeff 0 = (L.euler (model G).alg.π : ℚ) := by
    simpa [coeff_zero_eq_eval_zero] using heval 0
  apply trace_pos_of_det_square _ Q h₀ h₁
  intro n
  obtain ⟨hi, hd⟩ := degree_one_add_adjoint_mul hP hL hl f (a f) m (hadj f) n
  have hdet := det_endTateRep_of_isogeny G ℓ hℓ _ hi
  rw [map_add, map_one, map_nsmul, map_add, map_one, map_nsmul] at hdet
  rw [hdet, hQ, heval]
  simpa using congrArg (fun z : ℤ => (z : ℚ_[ℓ])) hd

end

end SectionConjecture.Standard
