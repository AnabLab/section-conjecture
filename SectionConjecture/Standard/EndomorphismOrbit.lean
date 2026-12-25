import SectionConjecture.Standard.Endomorphisms
import OAI.NumberTheory.Transcendence.Geo.Spread.Along

/-!
# Fields of definition for geometric endomorphisms

For Proposition 11.1 (`eq:matrix`), a geometric endomorphism over an
arbitrary algebraically closed extension is defined over a finite
extension of the number field. First descend to the relative algebraic
closure using faithfulness on the Tate module. Then spread the morphism
out over the directed system of finite extensions.
-/

open CategoryTheory AlgebraicGeometry SAV
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothGeometricIntegrality.Construction
open scoped MonObj
open TauCeti
open SectionConjecture

namespace SectionConjecture.Standard.EndomorphismOrbit

noncomputable section

variable {k K : Type} [Field k] [Field K] {G : AGp (Sp K)}

/-- An endomorphism of an abelian variety over an algebraically closed field
of characteristic zero is determined by its values on torsion points. -/
theorem ext_torsion [CharZero K] [IsAlgClosed K] (hG : G.AbVar) {f g : G ⟶ G}
    (h : ∀ (n : ℕ), 0 < n → ∀ x : G.ratPt, n • x = 0 →
      f.pt (Sp.pt (.id K)) x = g.pt (Sp.pt (.id K)) x) : f = g := by
  have := hG.proper
  have := hG.smooth
  have := hG.geo
  have hi := proper_smooth_geometricallyIntegral_of_geometricallyConnected G.alg.π
  let A : AbVar K := { sch := G.over, proper := hG.proper, integral := hi, group := G.overGrp }
  let s := Sp.pt (.id K)
  let e : A.Point K ≃+ G.ratPt := {
    toEquiv := Additive.toMul.trans (G.evalOver s)
    map_add' := fun x y ↦ G.evalOver_mul _ _ }
  let u := e.symm.toAddMonoidHom.comp (((f.pt s) - (g.pt s)).comp e.toAddMonoidHom)
  have hu (x : A.Point K) : e (u x) = f.pt s (e x) - g.pt s (e x) :=
    e.apply_symm_apply _
  have hr : AV.Represented u := by
    refine ⟨f.asOver * g.asOver⁻¹, fun x ↦ ?_⟩
    apply (G.evalOver s).injective
    rw [MonObj.comp_mul, GrpObj.comp_inv]
    erw [AGp.evalOver_mul, AGp.evalOver_inv,
      AGp.evalOver_asOver, AGp.evalOver_asOver, ← sub_eq_add_neg]
    exact hu x
  have := finite_endomorphisms A K
  have ht : TateModule.mapLinearMap (p := 2) u = 0 := by
    apply LinearMap.ext
    intro t
    apply TateModule.ext
    intro n
    apply Subtype.ext
    let x := TateModule.proj n t
    change u x.val = 0
    apply e.injective
    rw [hu, map_zero, sub_eq_zero]
    apply h (2 ^ n) (by positivity)
    rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.property, map_zero]
  have hz := eq_zero_of_tate u hr ht
  apply AGp.Hom.ext_at_geom s
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [← sub_eq_zero, ← hu, hz]
  exact e.map_zero

/-- Descend a geometric endomorphism through an extension of algebraically
closed fields, without requiring an embedding of the larger field in ℂ. -/
theorem descend [CharZero k] [IsAlgClosed k] [CharZero K] [IsAlgClosed K]
    {H : AGp (Sp k)} {u : Sp K ⟶ Sp k} (a : AGp.Cart u G H) (hG : G.AbVar)
    (f : G ⟶ G) : ∃ g, a.Comm a f g := by
  apply a.exists_comm_galois a
  intro σ e
  rw [AGp.Cart.comm_iff_liftMap]
  apply ext_torsion hG
  intro n hn x hx
  have hy : n • f.pt (Sp.pt (.id K)) x = 0 := by rw [← map_nsmul, hx, map_zero]
  simpa only [a.liftRat_torsion σ e n hn hx, a.liftRat_torsion σ e n hn hy] using
    (a.twist σ e).liftMap_pt_liftRat (a.twist σ e) f x

open Spread

variable {F : Type} [Field F] {H : AGp (Sp F)}

/-- Spread a morphism over an algebraic extension down to a finite intermediate
field, keeping the maps to the original variety. -/
private theorem finite_stage [Algebra F k] [Algebra.IsAlgebraic F k]
    (X : SFT (Sp F)) (f : X.baseChange (Sp.map (algebraMap F k)) ⟶
      X.baseChange (Sp.map (algebraMap F k))) :
    ∃ (E : IntermediateField F k), FiniteDimensional F E ∧
      ∃ (Y : SFT (Sp E)) (b : SFT.Cart (Sp.map (algebraMap F E)) Y X)
        (c : SFT.Cart (Sp.map E.val.toRingHom) (X.baseChange (Sp.map (algebraMap F k))) Y)
        (g : Y ⟶ Y),
        c.hom ≫ b.hom = (X.cart (Sp.map (algebraMap F k))).hom ∧ c.Comm c f g := by
  let S := (RingTower.alg F k).spec
  let u (i : Scope (∅ : Finset k)) := algBase F k i.idx
  have hb : FixedBase S u := fun _ _ _ ↦ algBase_natural ..
  let U := hb.unif (fun i ↦ X.cart (u i)) (sft_fp X)
  obtain ⟨d, hd, g, hg⟩ := (U.spread_hom U f).exists
  let i : Scope (∅ : Finset k) := .of d hd
  refine ⟨_, RingTower.finite_alg F k d, _, X.cart (u i),
    U.cart (i := i) le_top, g.val ⊥, ?_, ?_⟩
  · exact hb.unif_comp (fun j ↦ X.cart (u j)) (sft_fp X) (i := i) le_top
  · exact hg.comm (le_top (a := (⊥ : Scope d)))

variable [Algebra F K]

/-- A finite field of definition, together with the Cartesian arrows to
the initial model. We only need the underlying morphism at the finite stage. -/
private theorem finite_model [CharZero F] [IsAlgClosed K] (hH : H.AbVar)
    (a : AGp.Cart (Sp.map (algebraMap F K)) G H) (f : G ⟶ G) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E)
      (j : E →ₐ[F] K) (Y : SFT (Sp E)) (b : SFT.Cart (Sp.map (algebraMap F E)) Y H.alg)
      (c : SFT.Cart (Sp.map j.toRingHom) G.alg Y) (g : Y ⟶ Y),
      c.hom ≫ b.hom = a.alg.hom ∧ c.Comm c f.alg g := by
  let L := algebraicClosure F K
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have he : Sp.map L.val.toRingHom ≫ Sp.map (algebraMap F L) = Sp.map (algebraMap F K) := by
    rw [← Sp.map_comp]
    rfl
  obtain ⟨p, hp⟩ := a.exists_factor (H.cart _) he
  obtain ⟨f₀, hf₀⟩ := descend p (hH.of_cart a) f
  obtain ⟨E, hE, Y, b, d, g, hd, hg⟩ := finite_stage (k := ↥L) H.alg f₀.alg
  let j := L.val.comp E.val
  have e : Sp.map L.val.toRingHom ≫ Sp.map E.val.toRingHom = Sp.map j.toRingHom :=
    (Sp.map_comp ..).symm
  refine ⟨E, inferInstance, inferInstance, hE, j, Y, b, (p.alg.comp d).cast e, g, ?_, ?_⟩
  · rw [SFT.Cart.cast_hom, SFT.Cart.comp_hom, Category.assoc, hd]
    exact congrArg (fun q ↦ q.alg.hom) hp
  · exact (hf₀.alg.trans hg).cast e

variable (a : AGp.Cart (Sp.map (algebraMap F K)) G H)
  (t : ∀ σ : Gal(K/F), AGp.Cart (Sp.map σ.toRingHom) G G)
  (ht : ∀ σ, (t σ).alg.hom ≫ a.alg.hom = a.alg.hom)

/-- The conjugate of an endomorphism by the semilinear Cartesian arrow of `σ`. -/
abbrev conjugate (σ : Gal(K/F)) (f : G.End) : G.End :=
  (t σ).liftMap (t σ) f

include ht in
/-- A geometric endomorphism has only finitely many Galois conjugates, since it is defined over
a finite extension of the base field. -/
theorem finite_orbit [CharZero F] [IsAlgClosed K] (hH : H.AbVar) (f : G.End) :
    (Set.range fun σ ↦ conjugate t σ f).Finite := by
  obtain ⟨E, _, _, _, j, Y, b, c, g, hb, hg⟩ := finite_model hH a f
  let r (σ : Gal(K/F)) := σ.toAlgHom.comp j
  have hf : Function.FactorsThrough (fun σ ↦ conjugate t σ f) r := by
    intro σ τ h
    have e : Sp.map σ.toRingHom ≫ Sp.map j.toRingHom =
        Sp.map τ.toRingHom ≫ Sp.map j.toRingHom := by
      rw [← Sp.map_comp, ← Sp.map_comp]
      exact congrArg Sp.map (congrArg AlgHom.toRingHom h)
    have he : (t σ).alg.hom ≫ c.hom = (t τ).alg.hom ≫ c.hom := by
      apply b.pb.hom_ext
      · rw [Category.assoc, Category.assoc, hb, ht, ht]
      · rw [Category.assoc, Category.assoc, c.over, ← Category.assoc, ← Category.assoc,
          SFT.Cart.over, SFT.Cart.over, Category.assoc, Category.assoc, e]
    apply AGp.alg_injective
    apply ((t σ).alg.comp c).hom_ext
    have hσ := ((t σ).comm_liftMap (t σ) f).alg.trans hg
    have hτ := ((t τ).comm_liftMap (t τ) f).alg.trans hg
    rw [hσ.eq, SFT.Cart.comp_hom, he]
    exact hτ.eq.symm
  exact (Set.finite_range (Function.extend r (fun σ ↦ conjugate t σ f) (fun _ ↦ f))).subset
    (Set.range_subset_iff.mpr fun σ ↦ ⟨r σ, hf.extend_apply _ σ⟩)

include ht in
private theorem conjugate_one (f : G.End) : conjugate t 1 f = f := by
  have h : (t 1).alg.hom = 𝟙 _ := by
    apply a.alg.pb.hom_ext
    · rw [ht, Category.id_comp]
    · rw [SFT.Cart.over, Category.id_comp]
      change _ ≫ Sp.map (RingHom.id K) = _
      rw [Sp.map_id, Category.comp_id]
  apply AGp.alg_injective
  have hh := ((t 1).comm_liftMap (t 1) f).alg.eq
  rw [h, Category.comp_id, Category.id_comp] at hh
  exact SFT.Hom.ext hh

include ht in
private theorem conjugate_mul (σ τ : Gal(K/F)) (f : G.End) :
    conjugate t σ (conjugate t τ f) = conjugate t (σ * τ) f := by
  have h : (t σ).alg.hom ≫ (t τ).alg.hom = (t (σ * τ)).alg.hom := by
    apply a.alg.pb.hom_ext
    · rw [Category.assoc, ht, ht, ht]
    · rw [Category.assoc, SFT.Cart.over, ← Category.assoc, SFT.Cart.over, SFT.Cart.over,
        Category.assoc, ← Sp.map_comp]
      rfl
  have hh := (((t σ).comm_liftMap (t σ) (conjugate t τ f)).trans
    ((t τ).comm_liftMap (t τ) f)).alg.eq
  rw [AGp.Cart.comp_alg, SFT.Cart.comp_hom, h] at hh
  have he : (t (σ * τ)).Comm (t (σ * τ)) (conjugate t σ (conjugate t τ f)) f := hh
  exact he.liftMap_eq.symm

include ht in
/-- In the span of the actions of the geometric endomorphisms, every vector
already belongs to the span of a finite family permuted by Galois. This is
the finite-orbit step of the commutant assertion in (11.4), `eq:matrix`. -/
theorem finite_family [CharZero F] [IsAlgClosed K] (hH : H.AbVar)
    {R V : Type} [Field R] [AddCommGroup V] [Module R V]
    (v : G.End → V) {x : V} (hx : x ∈ Submodule.span R (Set.range v)) :
    ∃ (m : ℕ) (f : Fin m → G.End),
      (∀ σ : Gal(K/F), ∃ p : Equiv.Perm (Fin m), ∀ i, (t σ).Comm (t σ) (f (p i)) (f i)) ∧
      x ∈ Submodule.span R (Set.range fun i ↦ v (f i)) := by
  classical
  obtain ⟨s, hs, hx⟩ := Submodule.mem_span_finite_of_mem_span hx
  choose r hr using fun y : ↥s ↦ hs y.property
  let S := ⋃ y : ↥s, Set.range fun σ ↦ conjugate t σ (r y)
  have hS : S.Finite := Set.finite_iUnion fun y ↦ finite_orbit a t ht hH (r y)
  let := hS.fintype
  let e := (Fintype.equivFin ↥S).symm
  let f (i : Fin (Fintype.card ↥S)) := (e i).val
  refine ⟨_, f, fun σ ↦ ?_, Submodule.span_mono ?_ hx⟩
  · have hm : Set.MapsTo (conjugate t σ) S S := by
      intro z hz
      obtain ⟨y, τ, rfl⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion.mpr ⟨y, σ * τ, (conjugate_mul a t ht σ τ _).symm⟩
    let d : S → S := fun z ↦ ⟨_, hm z.property⟩
    have hi : Function.Injective d := fun _ _ h ↦
      Subtype.ext ((t σ).liftMap_injective_field (t σ) (congrArg Subtype.val h))
    let p : Equiv.Perm ↥S := Equiv.ofBijective d ⟨hi, Finite.surjective_of_injective hi⟩
    refine ⟨(e.trans p).trans e.symm, fun i ↦ ?_⟩
    rw [AGp.Cart.comm_iff_liftMap]
    simp only [f, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  · intro y hy
    let z : S := ⟨r ⟨y, hy⟩, Set.mem_iUnion.mpr ⟨⟨y, hy⟩, 1, conjugate_one a t ht _⟩⟩
    refine ⟨e.symm z, ?_⟩
    simp only [f, Equiv.apply_symm_apply]
    exact hr ⟨y, hy⟩

end
end SectionConjecture.Standard.EndomorphismOrbit
