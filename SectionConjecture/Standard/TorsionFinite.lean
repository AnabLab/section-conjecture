import SectionConjecture.AbelianVarieties.Points
import SectionConjecture.AbelianVarieties.Cube.BaseChange
import SectionConjecture.Standard.TorsionFiniteEtale
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.GeometricCubeIs
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.RelativeFinitenessIs

/-!
# Finiteness of the torsion of an abelian variety

Multiplication by a positive integer on an abelian variety is an isogeny, so its kernel has
finitely many points over every field. It is used in §2 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026, `02-sequences.tex`, lines 290–294): multiplication by a
positive integer does not change the dimension of a closed subset.

Torsion of an order invertible in the base field is finite because multiplication is étale
(`TorsionFiniteEtale.finite_nsmul_eq_zero`). An induction on `n` reduces the general case to
prime orders, which leaves the `p`-torsion in characteristic `p`. There multiplication is finite
by openai/math's theorem of the cube (`CubicalMultiplication.isFinite`), and a finite morphism
has finitely many field-valued points over each field-valued point.
-/

open CategoryTheory Limits AlgebraicGeometry SAV
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture.Standard

/-- If every prime torsion level of an abelian group is finite, so is every positive one. -/
theorem finite_nsmul_eq_zero_of_prime {G : Type*} [AddCommGroup G]
    (h : ∀ q : ℕ, q.Prime → Finite {x : G // q • x = 0}) {n : ℕ} (hn : 0 < n) :
    Finite {x : G // n • x = 0} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 1 with rfl | h1
    · refine Finite.of_injective (fun _ => ()) fun x y _ => Subtype.ext ?_
      have hx := x.2
      have hy := y.2
      rw [one_nsmul] at hx hy
      rw [hx, hy]
    have hq : n.minFac.Prime := Nat.minFac_prime h1
    obtain ⟨m, hnm⟩ := Nat.minFac_dvd n
    have hm : 0 < m := Nat.pos_of_mul_pos_left (hnm ▸ hn)
    have := ih m (hnm ▸ lt_mul_left hm hq.one_lt) hm
    have := h _ hq
    let s : G → G := fun y => Classical.epsilon fun z => n.minFac • z = y
    have hs (x : G) : n.minFac • s (n.minFac • x) = n.minFac • x :=
      Classical.epsilon_spec (p := fun z => n.minFac • z = n.minFac • x) ⟨x, rfl⟩
    refine Finite.of_injective
      (β := {y : G // m • y = 0} × {z : G // n.minFac • z = 0})
      (fun x => (⟨n.minFac • x.1, ?_⟩, ⟨x.1 - s (n.minFac • x.1), ?_⟩)) ?_
    · rw [smul_smul, mul_comm, ← hnm, x.2]
    · rw [smul_sub, hs, sub_self]
    · intro x y e
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
      obtain ⟨e₁, e₂⟩ := e
      rw [e₁] at e₂
      exact Subtype.ext (sub_left_injective e₂)

universe u

/-- A section of a morphism to the spectrum of a field is determined by its image point. -/
theorem section_ext_of_apply_eq {F : Type u} [Field F] {Z : Scheme.{u}} (h : Z ⟶ Spec (.of F))
    {s t : Spec (.of F) ⟶ Z} (hs : s ≫ h = 𝟙 _) (ht : t ≫ h = 𝟙 _)
    (e : s (IsLocalRing.closedPoint F) = t (IsLocalRing.closedPoint F)) : s = t := by
  obtain ⟨⟨z, a⟩, rfl⟩ := (Z.SpecToEquivOfField F).symm.surjective s
  obtain ⟨⟨z', b⟩, rfl⟩ := (Z.SpecToEquivOfField F).symm.surjective t
  obtain rfl : z = z' := by
    simp only [Scheme.SpecToEquivOfField_symm_apply] at e
    exact (Z.fromSpecResidueField_apply z _).symm.trans
      (e.trans (Z.fromSpecResidueField_apply z' _))
  obtain ⟨c, hc⟩ := Spec.map_surjective (Z.fromSpecResidueField z ≫ h)
  simp only [Scheme.SpecToEquivOfField_symm_apply, Category.assoc, ← hc, ← Spec.map_comp,
    ← Spec.map_id] at hs ht
  have ha := Spec.map_injective hs
  have hb := Spec.map_injective ht
  have ha' (y : F) : a.hom (c.hom y) = y := congrArg (fun φ => φ.hom y) ha
  have hb' (y : F) : b.hom (c.hom y) = y := congrArg (fun φ => φ.hom y) hb
  have key (x : Z.residueField z) : c.hom (a.hom x) = x := a.hom.injective (ha' (a.hom x))
  congr 2
  ext x
  rw [← key x, ha', hb']

/-- A locally quasi-finite, quasi-compact morphism has finitely many lifts of each
field-valued point. -/
theorem finite_lifts_of_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] [QuasiCompact f] {F : Type u} [Field F] (y : Spec (.of F) ⟶ Y) :
    Finite {x : Spec (.of F) ⟶ X // x ≫ f = y} := by
  have := ((pullback.snd f y).finite_preimage_singleton (IsLocalRing.closedPoint F)).to_subtype
  let lift (x : {x : Spec (.of F) ⟶ X // x ≫ f = y}) : Spec (.of F) ⟶ pullback f y :=
    pullback.lift x.val (𝟙 _) (by rw [x.property, Category.id_comp])
  refine Finite.of_injective (β := pullback.snd f y ⁻¹' {IsLocalRing.closedPoint F})
    (fun x => ⟨lift x (IsLocalRing.closedPoint F), Subsingleton.elim _ _⟩) ?_
  intro x x' e
  have h := section_ext_of_apply_eq (pullback.snd f y) (pullback.lift_snd _ _ _)
    (pullback.lift_snd _ _ _) (congrArg Subtype.val e)
  have h' := congr($(h) ≫ pullback.fst f y)
  rw [pullback.lift_fst, pullback.lift_fst] at h'
  exact Subtype.ext h'

open OAI.AlgebraicGeometry.Quotients.FiniteDescent in
/-- Multiplication by a positive integer on an abelian variety is finite, also when the
integer is divisible by the characteristic (openai/math's theorem of the cube over an algebraic
closure, descended by properness). -/
theorem isFinite_times {k : Type} [Field k] (A : AbVar k) {n : ℕ} (hn : 0 < n) :
    IsFinite (A.times n).left := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  have := A.times_proper n
  let C := (Over.pullback a).obj A.sch
  have : Smooth C.hom := inferInstanceAs (Smooth (pullback.snd A.sch.hom a))
  have : IsProper C.hom := inferInstanceAs (IsProper (pullback.snd A.sch.hom a))
  have : GeometricallyConnected C.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd A.sch.hom a))
  have hpow : (Over.pullback a).map (A.times n) = (𝟙 C) ^ n :=
    (((Over.pullback a).homMonoidHom (X := A.sch) (M := A.sch)).map_pow (𝟙 A.sch) n).trans
      (congrArg (fun f => f ^ n) ((Over.pullback a).map_id A.sch))
  have : IsFinite ((Over.pullback a).map (A.times n)).left := by
    rw [hpow]
    exact CubicalMultiplicationIs.Construction.CubicalMultiplication.isFinite C
      (GeometricCubeIs.Construction.GeometricCubeIdentity.isCubical C) n hn
  exact RelativeFinitenessIs.Construction.RelativeFiniteness.finite_of_surjective_baseChange a
    (A.times n)

/-- **Standard result.** D. Mumford, *Abelian Varieties*, §4, Application 2; J. S. Milne,
*Abelian Varieties* (2008), Theorem 7.2: `n_A` is an isogeny for every `n > 0`. In the case
`n = p` in characteristic `p`, the `p`-torsion of `A(K)` is finite for every field extension `K`
of `k`: `p_A` is finite (`isFinite_times`), so the origin has finitely many `K`-valued
preimages (`finite_lifts_of_locallyQuasiFinite`). -/
theorem finite_nsmul_char_eq_zero {k : Type} [Field k] (A : AbVar k) (K : Type) [Field K]
    [Algebra k K] (p : ℕ) [CharP k p] (hp : p.Prime) :
    Finite {x : A.Point K // p • x = 0} := by
  have := isFinite_times A hp.pos
  have := finite_lifts_of_locallyQuasiFinite (A.times p).left
    (Infinitesimal.underlying A (0 : A.Point K))
  refine Finite.of_injective
    (β := {x : Spec (.of K) ⟶ A.sch.left //
      x ≫ (A.times p).left = Infinitesimal.underlying A 0})
    (fun x => ⟨Infinitesimal.underlying A x.val, ?_⟩) ?_
  · rw [← AbVar.underlying_nsmul]
    exact congrArg (Infinitesimal.underlying A) x.property
  · exact fun _ _ e => Subtype.ext (Infinitesimal.underlying_inj A (congrArg Subtype.val e))

/-- **Standard result.** D. Mumford, *Abelian Varieties*, §4, Application 2 (`n_A` is an
isogeny of degree `n ^ (2g)`); J. S. Milne, *Abelian Varieties* (2008), Theorem 7.2.
For `n > 0`, multiplication by `n` on an abelian variety `A` over `k` is an isogeny, so it
has finite kernel. Hence the `n`-torsion of `A(K)` is finite for every field extension `K` of
`k`: it embeds in the `n`-torsion of `A` over an algebraic closure of `K`, which has at most
`n ^ (2 dim A)` points.

Prime orders suffice (`finite_nsmul_eq_zero_of_prime`). A prime invertible in `k` is handled
by `TorsionFiniteEtale.finite_nsmul_eq_zero`, the characteristic by
`finite_nsmul_char_eq_zero`. -/
theorem finite_nsmul_eq_zero {k : Type} [Field k] (A : AbVar k) (K : Type) [Field K]
    [Algebra k K] {n : ℕ} (hn : 0 < n) : Finite {x : A.Point K // n • x = 0} := by
  refine finite_nsmul_eq_zero_of_prime (fun q hq => ?_) hn
  by_cases hqk : (q : k) = 0
  · have : CharP k q := (CharP.charP_iff_prime_eq_zero hq).mpr hqk
    exact finite_nsmul_char_eq_zero A K q hq
  · exact TorsionFiniteEtale.finite_nsmul_eq_zero A K hqk

end SectionConjecture.Standard
