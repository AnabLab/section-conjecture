import OAI.NumberTheory.ShaAV.Pow.Points

/-!
# Torsion prime to the characteristic

OpenAI/math proves that multiplication by `n > 0` on an abelian variety is étale in
characteristic zero (`SAV.AbVar.times_etale`), and deduces finiteness of the `n`-torsion of
field-valued points (`SAV.PowAPI.finite`). Characteristic zero is used there only to invert `n`
in the base field. We repeat the argument under the hypothesis `(n : k) ≠ 0`, so that it covers
torsion prime to the characteristic.
-/

open CategoryTheory AlgebraicGeometry SAV SAV.Infinitesimal SAV.Infinitesimal.Join

namespace SectionConjecture.Standard.TorsionFiniteEtale

noncomputable section

variable {k : Type} [Field k]
variable {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

section Average

variable (φ : R →ₐ[k] S) {ι : Type} [Fintype ι] (hι : (Fintype.card ι : k) ≠ 0)
include hι

omit [CommRing S] [Algebra k S] in
private lemma cancel {M : Type} [AddCommMonoid M] [Module k M] (x : M) :
    (Fintype.card ι : k)⁻¹ • ∑ _i : ι, x = x := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, inv_mul_cancel₀ hι, one_smul]

lemma mean_diag (x : R) : mean φ (diag φ ι x) = x :=
  cancel hι x

lemma map_mean (i : ι) (x : Joined φ ι) : φ (mean φ x) = φ (pr φ i x) := by
  rw [mean, map_smul, map_sum,
    Finset.sum_congr rfl (fun j _ => agree φ x j i), cancel hι]

variable (h₂ : RingHom.ker φ ^ 2 = ⊥)
include h₂

omit hι in
private lemma mul_eq_zero_of_ker {x y : R} (hx : φ x = 0) (hy : φ y = 0) : x * y = 0 := by
  change x * y ∈ (⊥ : Ideal R)
  rw [← h₂, sq]
  exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr hx) (RingHom.mem_ker.mpr hy)

lemma mean_mul (x y : Joined φ ι) :
    mean φ (x * y) = mean φ x * mean φ y := by
  have line (i) : pr φ i (x * y) =
      pr φ i x * mean φ y + mean φ x * pr φ i y - mean φ x * mean φ y := by
    have h := mul_eq_zero_of_ker φ h₂ (x := pr φ i x - mean φ x) (y := pr φ i y - mean φ y)
      (by rw [map_sub, map_mean φ hι i, sub_self])
      (by rw [map_sub, map_mean φ hι i, sub_self])
    rw [map_mul]
    linear_combination h
  rw [mean, Finset.sum_congr rfl (fun i _ => line i), Finset.sum_sub_distrib,
    smul_sub, cancel hι, Finset.sum_add_distrib, smul_add,
    ← Finset.sum_mul, ← Finset.mul_sum, ← smul_mul_assoc, ← mul_smul_comm]
  change mean φ x * mean φ y + mean φ x * mean φ y - _ = _
  abel

/-- The arithmetic mean as a ring map out of the fibre product, when `#ι` is invertible. -/
def av : Joined φ ι →ₐ[k] R where
  toFun := mean φ
  map_zero' := mean_diag φ hι 0
  map_one' := mean_diag φ hι 1
  map_add' x y := by simp only [mean, map_add, Finset.sum_add_distrib, smul_add]
  map_mul' := mean_mul φ hι h₂
  commutes' x := mean_diag φ hι (algebraMap _ _ x)

lemma av_perm (e : Equiv.Perm ι) : (av φ hι h₂).comp (perm φ e) = av φ hι h₂ := by
  apply AlgHom.ext
  intro x
  exact congrArg ((Fintype.card ι : k)⁻¹ • ·) (Equiv.sum_comp e fun i => pr φ i x)

end Average

variable (A : AbVar k)

/-- On the kernel of reduction modulo a square-zero ideal, multiplication by an integer `n`
that is invertible in `k` is both surjective and injective. -/
lemma divide_kernel (φ : R →ₐ[k] S) (hs : Function.Surjective φ)
    (h₂ : RingHom.ker φ ^ 2 = ⊥) {n : ℕ} (hn : (n : k) ≠ 0)
    (x : A.Point R) (hx : A.map φ x = 0) :
    (∃ y, A.map φ y = 0 ∧ n • y = x) ∧ (n • x = 0 → x = 0) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn Nat.cast_zero)
  have hι : (Fintype.card (Fin n) : k) ≠ 0 := by rwa [Fintype.card_fin]
  let j : Fin n := ⟨0, hn0⟩
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨q, hq, -⟩ := kernel_glue A φ hs h₂
    (fun i : Fin n => if i = j then x else 0) (by intro i; split <;> simp [hx])
  let q' (i : Fin n) := A.map (perm φ (Equiv.swap i j)) q
  have hq' (i l) : A.map (pr φ l) (q' i) = if l = i then x else 0 := by
    simp only [show l = i ↔ Equiv.swap i j l = j by simpa using
      ((Equiv.swap i j).injective.eq_iff (a := l) (b := i)).symm]
    rw [← hq]
    dsimp only [q']
    rw [← A.map_comp]
    have : (pr φ l).comp (perm φ (Equiv.swap i j)) = pr φ (Equiv.swap i j l) :=
      AlgHom.ext (fun _ => rfl)
    rw [this]
  have hsum : ∑ i, q' i = A.map (diag φ (Fin n)) x := by
    apply (kernel_glue A φ hs h₂ (fun _ : Fin n => x) (fun _ => hx)).unique
    · intro l; simp [map_sum, hq']
    · intro l
      have : (pr φ l).comp (diag φ (Fin n)) = AlgHom.id k R := AlgHom.ext (fun _ => rfl)
      rw [← A.map_comp, this, A.map_id]
  have hav : n • A.map (av φ hι h₂) q = x := by
    have e (i) : A.map (av φ hι h₂) (q' i) = A.map (av φ hι h₂) q := by
      rw [show q' i = A.map (perm φ (Equiv.swap i j)) q by rfl, ← A.map_comp, av_perm]
    have h := congrArg (A.map (av φ hι h₂)) hsum
    have : (av φ hι h₂).comp (diag φ (Fin n)) = AlgHom.id k R :=
      AlgHom.ext (fun _ => mean_diag φ hι _)
    rwa [map_sum, Finset.sum_congr rfl (fun i _ => e i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← A.map_comp, this, A.map_id] at h
  constructor
  · refine ⟨_, ?_, hav⟩
    have : φ.comp (av φ hι h₂) = φ.comp (pr φ j) :=
      AlgHom.ext (map_mean φ hι j)
    rw [← A.map_comp, this, A.map_comp, hq]
    simp [hx]
  · intro tors
    have : n • q = 0 := by
      apply (kernel_glue A φ hs h₂ (fun _ : Fin n => 0) (fun _ => map_zero _)).unique
      · intro i; rw [map_nsmul, hq]; split <;> simp [tors]
      · exact fun _ => map_zero _
    rw [← hav, ← map_nsmul, this, map_zero]

private lemma unique_lift {n : ℕ} (hn : (n : k) ≠ 0) (φ : R →ₐ[k] S)
    (hs : Function.Surjective φ) (h₂ : RingHom.ker φ ^ 2 = ⊥) (u q : A.Point R)
    (hu : A.map φ q = n • A.map φ u) :
    ∃! v : A.Point R, n • v = q ∧ A.map φ v = A.map φ u := by
  have h : A.map φ (q - n • u) = 0 := by rw [map_sub, map_nsmul, hu, sub_self]
  obtain ⟨x, hx, nx⟩ := (divide_kernel A φ hs h₂ hn _ h).1
  have nsum : n • (x + u) = q := by rw [smul_add, nx, sub_add_cancel]
  have msum : A.map φ (x + u) = A.map φ u := by rw [map_add, hx, zero_add]
  refine ⟨x + u, ⟨nsum, msum⟩, ?_⟩
  rintro v ⟨nv, mv⟩
  have h' : A.map φ (v - (x + u)) = 0 := by rw [map_sub, mv, msum, sub_self]
  exact sub_eq_zero.mp ((divide_kernel A φ hs h₂ hn _ h').2
    (by rw [smul_sub, nv, nsum, sub_self]))

private lemma unique_geom_lift {n : ℕ} (hn : (n : k) ≠ 0) (φ : R →ₐ[k] S)
    (hs : Function.Surjective φ) (h₂ : RingHom.ker φ ^ 2 = ⊥) (u q : A.Point R)
    (hu : Join.ιφ φ ≫ underlying A q =
      (Join.ιφ φ ≫ underlying A u) ≫ (A.times n).left) :
    ∃! v : Spec (.of R) ⟶ A.sch.left, v ≫ (A.times n).left = underlying A q ∧
      Join.ιφ φ ≫ v = Join.ιφ φ ≫ underlying A u := by
  have hm : A.map φ q = n • A.map φ u := by
    apply underlying_inj A
    rw [AbVar.underlying_nsmul]
    exact hu
  obtain ⟨v, ⟨nv, mv⟩, uniq⟩ := unique_lift A hn φ hs h₂ u q hm
  refine ⟨underlying A v, ⟨by rw [← AbVar.underlying_nsmul, nv],
    congrArg (underlying A) mv⟩, ?_⟩
  rintro z ⟨nz, mz⟩
  have hz : z ≫ A.sch.hom = (spec k R).hom := by
    rw [← (A.times n).w, ← Category.assoc, nz]
    exact (Additive.toMul q).w
  let x : A.Point R := Additive.ofMul (Over.homMk z hz)
  have hx : n • x = q := by
    apply underlying_inj A
    rw [AbVar.underlying_nsmul]
    exact nz
  exact congrArg (underlying A) (uniq x ⟨hx, underlying_inj A mz⟩)

/-- Multiplication by an integer invertible in `k` is étale. -/
theorem times_etale {n : ℕ} (hn : (n : k) ≠ 0) : Etale (A.times n).left := by
  have : GrpObj (Over.mk A.sch.hom) := A.group
  have : Smooth A.sch.hom := smooth_of_grpObj _
  have := LocallyOfFiniteType.isLocallyNoetherian A.sch.hom
  have := A.times_proper n
  apply etale_of_lift
  intro R I h₂ P Q hs U hU hP
  obtain ⟨L, hL, hLP⟩ := smooth_lift A.sch.hom I h₂ P (Q ≫ A.sch.hom)
    (by rw [← Category.assoc, ← hs, Category.assoc, (A.times n).w]) hU hP
  obtain ⟨a, ha⟩ := Spec.map_surjective (Q ≫ A.sch.hom)
  let := a.hom.toAlgebra
  let q : A.Point R := Additive.ofMul (Over.homMk Q ha.symm)
  let u : A.Point R := Additive.ofMul (Over.homMk L (hL.trans ha.symm))
  subst P
  apply unique_geom_lift A hn (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective _ u q
    hs.symm
  change RingHom.ker (Ideal.Quotient.mk I) ^ 2 = ⊥
  rw [Ideal.mk_ker, h₂]

/-- The `n`-torsion of `A(K)` is finite when `n` is invertible in `k`. -/
theorem finite_nsmul_eq_zero (K : Type) [Field K] [Algebra k K] {n : ℕ} (hn : (n : k) ≠ 0) :
    Finite {x : A.Point K // n • x = 0} := by
  have := times_etale A hn
  have := A.times_proper n
  have := Pow.finite_lifts (A.times n).left (underlying A (0 : A.Point K))
  refine Finite.of_injective
    (β := {x : Spec (.of K) ⟶ A.sch.left // x ≫ (A.times n).left = underlying A 0})
    (fun x => ⟨underlying A x.val, ?_⟩) ?_
  · rw [← AbVar.underlying_nsmul]
    exact congrArg (underlying A) x.property
  · exact fun _ _ e => Subtype.ext (underlying_inj A (congrArg Subtype.val e))

end

end SectionConjecture.Standard.TorsionFiniteEtale
