import SectionConjecture.LogBound.CurveAnchor.Cut
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Diagram
import OAI.NumberTheory.Transcendence.Deep.Artin.Arch
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Lifting a shortened marked ray through an étale edge square

Let `g` be a square from an upstairs edge `E` to an edge `F` which is étale on the ambient
spaces and preserves the parameter with exponent one. A sufficiently short cut of a marked ray
of `F` lifts to a ray of `E` through a prescribed point over the starting face point, with the
same logarithm. The lift is also recorded as a continuous family of lifts of geometric points.

This is point 2 (C2.16) of the finite comparison in the plan on issue #2721.

An étale morphism is a local homeomorphism on complex points. Its local inverse at the
prescribed point is defined on a neighbourhood of the starting point, which contains the whole
closed segment of every sufficiently short cut.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry Filter
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped unitInterval Topology

namespace EtaleCut

attribute [local instance] etaleAnFacts

/-- Along a ring map which is étale on spectra, every sufficiently short initial segment of a
path of complex points lifts through a prescribed point over its start. -/
theorem eventually_exists_lift {A B : Type} [CommRing A] [CommRing B] (f : B →+* A)
    [Etale (Sp.map f)] {p : I → B →+* ℂ} (hp : Continuous p) (q : A →+* ℂ)
    (hq : q.comp f = p 0) :
    ∀ᶠ r in 𝓝[>] (0 : I), ∃ b : I → A →+* ℂ,
      Continuous b ∧ b 0 = q ∧ ∀ i, (b i).comp f = p (r * i) := by
  have hf := EtaleAnFacts.isLocalHomeomorph_pt (Sp.map f)
  let e := hf.localInverseAt (Sp.pt q)
  have hs : (Sp.map f).pt (Sp.pt q) = pointSeat (p 0) := seat f hq
  have hP : Continuous (fun i => pointSeat (p i)) := pointSeat.continuous.comp hp
  have hU : (fun i => pointSeat (p i)) ⁻¹' e.source ∈ 𝓝 (0 : I) :=
    (e.open_source.preimage hP).mem_nhds (by
      change pointSeat (p 0) ∈ e.source
      rw [← hs]
      exact hf.apply_self_mem_localInverseAt_source)
  obtain ⟨c, hc, hcU⟩ := (nhds_bot_basis (α := I)).mem_iff.mp hU
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc)] with r hr
  have hm (i : I) : pointSeat (p (r * i)) ∈ e.source :=
    hcU (unitInterval.mul_le_left.trans_lt hr)
  have hL : Continuous (fun i : I => e (pointSeat (p (r * i)))) :=
    e.continuousOn.comp_continuous (hP.comp (continuous_const.mul continuous_id)) hm
  refine ⟨fun i => (e (pointSeat (p (r * i)))).toRingHom,
    continuous_points.mpr (Sp.continuous_toRingHom hL), ?_, fun i => ?_⟩
  · change (e (pointSeat (p (r * 0)))).toRingHom = q
    rw [mul_zero, ← hs, hf.localInverseAt_apply_self, Sp.toRingHom_pt]
  · have h : (Sp.map f).pt (e (pointSeat (p (r * i)))) = Sp.pt (p (r * i)) :=
      hf.apply_localInverseAt_of_mem (hm i)
    rw [Sp.map_pt] at h
    simpa only [Sp.toRingHom_pt] using congrArg Scheme.pt.toRingHom h

end EtaleCut

/-- Lift every sufficiently short cut through a specified central point
of an étale strict square. The ambient lift on the closed segment is the
one underlying the lifted tangential ray, including both endpoints. -/
theorem etale_cut {R W : Type} [CommRing R] [CommRing W] {S J : Hall}
    {E : Edge R W} {F : Edge S.A J.A} (g : E.Square F)
    (he : g.e = 1) [Etale (Sp.map g.ambient)]
    {x : R →+* ℂ} {y : S.Pt} (hx : x.comp g.face = y.toRingHom)
    (a : MarkedRay J F y.toRingHom) :
    ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r,
      let d := CurveAnchor.cut (D := S) (x := y) a r hr
      ∃ (b : Ray E.A) (u : W →+* ℂ),
        E.Runs b x u ∧ g.Sends b d.ray ∧
        u.comp g.openMap = J.eval (d.lift 1) ∧ b.z = d.ray.z ∧
        ∃ l : ∀ i, (Arch.toGeomPt (Sp.pt (d.ray.point i))).Lift (Sp.map g.ambient),
          Continuous (fun i => (⟨(l i).hom⟩ : (Sp E.A).pt ℂ)) ∧
          ∀ i, (l i).hom = Sp.map (b.point i) := by
  have h0 : (x.comp E.base).comp g.ambient = a.ray.point 0 := by
    rw [a.runs.start, ← hx, RingHom.comp_assoc, RingHom.comp_assoc, g.onFace]
  filter_upwards [EtaleCut.eventually_exists_lift g.ambient a.runs.cont _ h0] with r h hr
  obtain ⟨p, hp, hp0, hpr⟩ := h
  intro d
  have hd (i : I) : (p i).comp g.ambient = d.ray.point i := hpr i
  have ht (i : I) : p i E.t = d.ray.point i F.t := by
    rw [← hd i, RingHom.comp_apply, g.power, he, pow_one]
  have h1 : IsUnit (p 1 E.t) := by
    rw [ht, d.runs.finish]
    exact F.loc_unit.map (J.eval (d.lift 1))
  have hu := E.unlock_comp (p 1) h1
  refine ⟨⟨p, d.ray.z⟩, E.unlock (p 1) h1, ⟨hp0, hu.symm, hp, ?_, fun i hi => ?_⟩,
    ⟨hd, fun i _ => ?_⟩, F.loc_ext ?_, rfl,
    fun i => (Arch.liftEquiv _ _).symm ⟨Sp.pt (p i), seat g.ambient (hd i)⟩,
    pointSeat.continuous.comp hp, fun i => rfl⟩
  · change ContinuousOn d.ray.z {i | p i E.t ≠ 0}
    simpa only [ht] using d.runs.arg
  · change p i E.t ≠ 0 at hi
    change Puiseux.q (d.ray.z i) = p i E.t
    rw [ht] at hi ⊢
    exact d.runs.exp i hi
  · change d.ray.z i = d.ray.z i * g.e
    rw [he, Nat.cast_one, mul_one]
  · rw [RingHom.comp_assoc, g.onOpen, ← RingHom.comp_assoc, hu, hd, d.runs.finish]

end SectionConjecture.LogBound.PlaneAnchor.Transport
