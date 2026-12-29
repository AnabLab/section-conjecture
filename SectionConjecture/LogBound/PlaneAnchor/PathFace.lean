import SectionConjecture.LogBound.PlaneAnchor.EtaleCut

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry Filter
open OAI.AlgebraicGeometry.ZilberPink Tangent
open OAI.NumberTheory.Transcendence
open scoped Topology unitInterval

/-- A continuous family of complex points of `C`, indexed by the interval, as a ring map into
the continuous functions on the interval. -/
private def pathRingHom {C : Type} [CommRing C] (a : I → C →+* ℂ) (ha : Continuous a) :
    C →+* C(I, ℂ) where
  toFun r := ⟨fun i => a i r, continuous_points.mp ha r⟩
  map_one' := ContinuousMap.ext fun i => map_one (a i)
  map_mul' r r' := ContinuousMap.ext fun i => map_mul (a i) r r'
  map_zero' := ContinuousMap.ext fun i => map_zero (a i)
  map_add' r r' := ContinuousMap.ext fun i => map_add (a i) r r'

/-- Evaluation of continuous functions on the interval at a point. -/
private noncomputable def faceEval (i : I) : C(I, ℂ) →+* ℂ :=
  (ContinuousMap.evalAlgHom ℂ ℂ i).toRingHom

/-- Short base paths in an arbitrary face lift to a common auxiliary face.
The route upstairs projects to the original sail. -/
theorem path_face {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    (k : B →+* R) (g : B →+* A) [Etale (Sp.map g)]
    (x : R →+* ℂ) (u : A →+* ℂ) (hu : u.comp g = x.comp k) :
    ∃ U ∈ 𝓝 x, ∀ y (p : Path x y), Set.range p ⊆ U →
      ∃ (w : R →+* C(I, ℂ)) (v : A →+* C(I, ℂ))
        (s t : C(I, ℂ) →+* ℂ)
        (hs : s.comp w = x) (ht : t.comp w = y) (q : Route s t),
        v.comp g = w.comp k ∧ s.comp v = u ∧ send w hs ht q = sail p := by
  have := PeriodBounds.MarkedSystems.etaleAnFacts
  have hf := EtaleAnFacts.isLocalHomeomorph_pt (Sp.map g)
  let e := hf.localInverseAt (Sp.pt u)
  have hs : (Sp.map g).pt (Sp.pt u) = pointSeat (x.comp k) := seat g hu
  have hP : Continuous (fun z : R →+* ℂ => pointSeat (z.comp k)) :=
    pointSeat.continuous.comp (compC k).continuous
  refine ⟨(fun z : R →+* ℂ => pointSeat (z.comp k)) ⁻¹' e.source,
    (e.open_source.preimage hP).mem_nhds ?_, fun y p hp => ?_⟩
  · change pointSeat (x.comp k) ∈ e.source
    rw [← hs]
    exact hf.apply_self_mem_localInverseAt_source
  have hm (i : I) : pointSeat ((p i).comp k) ∈ e.source := hp ⟨i, rfl⟩
  have hL : Continuous (fun i : I => e (pointSeat ((p i).comp k))) :=
    e.continuousOn.comp_continuous (hP.comp p.continuous) hm
  let l (i : I) : A →+* ℂ := (e (pointSeat ((p i).comp k))).toRingHom
  have hl : Continuous l := continuous_points.mpr (Sp.continuous_toRingHom hL)
  have hl0 : l 0 = u := by
    change (e (pointSeat ((p 0).comp k))).toRingHom = u
    rw [p.source, ← hs, hf.localInverseAt_apply_self, Sp.toRingHom_pt]
  have hlk (i : I) : (l i).comp g = (p i).comp k := by
    have h : (Sp.map g).pt (e (pointSeat ((p i).comp k))) = Sp.pt ((p i).comp k) :=
      hf.apply_localInverseAt_of_mem (hm i)
    rw [Sp.map_pt] at h
    simpa only [Sp.toRingHom_pt] using congrArg Scheme.pt.toRingHom h
  let w := pathRingHom p p.continuous
  let c : Path (faceEval 0) (faceEval 1) :=
    { toFun := faceEval
      continuous_toFun := continuous_points.mpr fun a => a.continuous
      source' := rfl
      target' := rfl }
  have hs' : (faceEval 0).comp w = x := RingHom.ext fun r => congrArg (· r) p.source
  have ht' : (faceEval 1).comp w = y := RingHom.ext fun r => congrArg (· r) p.target
  refine ⟨w, pathRingHom l hl, faceEval 0, faceEval 1, hs', ht', sail c, ?_, ?_, ?_⟩
  · exact RingHom.ext fun b => ContinuousMap.ext fun i => congrArg (· b) (hlk i)
  · exact hl0
  · exact send_sail w hs' ht' c p fun _ => rfl

end SectionConjecture.LogBound.PlaneAnchor.Transport
