import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoordsExp

/-!
# A ring of polynomially bounded functions

A family of points on an affine scheme with polynomially bounded readings defines a point
over the ring of bounded-growth functions. Equalities of points on separated schemes over
this ring can be checked at every evaluation, since their supports are Zariski dense.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

namespace SectionConjecture.LogBound.AbelianPanel.Budget

variable {X : Type} (g : Growth X)

/-- Functions of polynomial growth in the given budget. -/
def ring : Subalgebra ℂ (X → ℂ) where
  carrier := {f | g.Bound f}
  algebraMap_mem' c := Growth.const c
  add_mem' ha hb := Growth.Bound.add ha hb
  mul_mem' ha hb := Growth.Bound.mul ha hb

/-- Evaluation of a function at one parameter. -/
def eval (x : X) : ring g →+* ℂ :=
  (Pi.evalRingHom _ x).comp (ring g).val.toRingHom

lemma bound (a : ring g) : g.Bound (fun x => eval g x a) := a.property

lemma ext {a b : ring g} (h : ∀ x, eval g x a = eval g x b) : a = b :=
  Subtype.ext (funext h)

variable {A : Type} [CommRing A]

/-- Read a point of an affine scheme in the ring of bounded-growth functions. -/
def lift (f : X → A →+* ℂ) (h : ∀ a, g.Bound (fun x => f x a)) : A →+* ring g :=
  (RingHom.pi f).codRestrict (ring g) h

@[simp] lemma eval_lift (f : X → A →+* ℂ) (h : ∀ a, g.Bound (fun x => f x a)) (x : X) :
    (eval g x).comp (lift g f h) = f x := rfl

@[simp] lemma eval_const (x : X) :
    (eval g x).comp (algebraMap ℂ (ring g)) = RingHom.id ℂ := rfl

/-- The evaluation primes are dense. As for OAI's holomorphic families, their vanishing
ideal is zero since vanishing at every parameter means vanishing as a function. -/
lemma dense : DenseRange (fun x => (Sp.pt (eval g x)).support) := by
  rw [DenseRange, dense_iff_closure_eq]
  let t : Set (PrimeSpectrum (ring g)) := Set.range fun x => (Sp.pt (eval g x)).support
  have h : PrimeSpectrum.vanishingIdeal t = ⊥ := by
    apply bot_unique
    intro a ha
    apply Ideal.mem_bot.mpr
    apply ext
    intro x
    rw [map_zero]
    have hx : eval g x a ∈ IsLocalRing.maximalIdeal ℂ :=
      (PrimeSpectrum.mem_vanishingIdeal ..).mp ha _ ⟨x, rfl⟩
    rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hx
  change closure t = Set.univ
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, h, PrimeSpectrum.zeroLocus_bot]

variable {Y S : Scheme.{0}}

/-- Separated targets detect equalities by pointwise evaluation. -/
lemma ext_hom (s : Y ⟶ S) [IsSeparated s] {u v : Sp (ring g) ⟶ Y} (e : u ≫ s = v ≫ s)
    (h : ∀ x, u.pt (Sp.pt (eval g x)) = v.pt (Sp.pt (eval g x))) : u = v := by
  have : _root_.IsReduced (ring g) := by
    refine ⟨fun a ha => ext g fun x => ?_⟩
    rw [map_zero]
    exact (ha.map (eval g x)).eq_zero
  exact Scheme.Hom.ext_geom_dense s e _ (dense g) h

lemma ext_pt {G : AGp S} {s : S.pt (ring g)} {t : S.pt ℂ} (e : ∀ x, s.map (eval g x) = t)
    {u v : G.pt s} (h : ∀ x, G.map (eval g x) (e x) u = G.map (eval g x) (e x) v) :
    u = v := by
  apply AGp.pt.ext
  apply Scheme.pt.ext
  exact ext_hom g G.alg.π (congrArg Scheme.pt.hom (u.property.trans v.property.symm))
    (fun x => congrArg AGp.pt.val (h x))

/-- The difference of two bounded-growth sections has a bounded-growth logarithm in
the vector fibre. Exactness over the ring of functions produces all fibre coordinates
at once, and exactness of the Lie sequence identifies them with the given logarithm. -/
lemma bound_difference [AGp.ExpTheory] {G : AGp S} (E : G.VecExt)
    {r : S.pt (ring g)} {s : S.pt ℂ} (e : ∀ x, r.map (eval g x) = s)
    (Z T : E.total.pt r) (w : X → E.total.Lie s)
    (hp : ∀ x, E.p.d s (w x) = 0)
    (hw : ∀ x, E.total.exp s (w x) =
      E.total.map (eval g x) (e x) Z - E.total.map (eval g x) (e x) T)
    (φ : Module.Dual ℂ (E.total.Lie s)) : g.Bound (fun x => φ (w x)) := by
  have hz : E.p.pt r (Z - T) = 0 := by
    apply ext_pt g e
    intro x
    rw [map_zero, ← E.p.naturality, map_sub, ← hw, AGp.pt_exp, hp, map_zero]
  obtain ⟨V, hV⟩ := (E.seq.exact r _).mp hz
  choose u hu using fun x => (E.seq.exact_d s _).mp (hp x)
  have hlog (x : X) : E.ker.exp s (u x) = E.ker.map (eval g x) (e x) V := by
    apply E.seq.inj s
    rw [AGp.pt_exp, hu, hw, E.i.naturality, hV, map_sub]
  obtain ⟨ι, _, ⟨c⟩⟩ := E.vector
  have hcoord (i : ι) : g.Bound (fun x => c.lie s (u x) i) := by
    refine (bound g (c.pt r V i)).congr ?_
    intro x
    rw [← c.pt_exp, hlog, c.naturality (eval g x) (e x)]
  classical
  let := Fintype.ofFinite ι
  let ψ := (φ.comp (E.i.d s)).comp (c.lie s).symm.toLinearMap
  refine (Growth.sum (s := Finset.univ) (fun i _ =>
    (hcoord i).mul (Growth.const (ψ (Pi.basisFun ℂ ι i))))).congr ?_
  intro x
  have hx := congrArg ψ ((Pi.basisFun ℂ ι).sum_repr (c.lie s (u x)))
  simpa only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul, ψ, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hu] using hx

end SectionConjecture.LogBound.AbelianPanel.Budget
