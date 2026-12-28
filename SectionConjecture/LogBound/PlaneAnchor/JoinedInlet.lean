import SectionConjecture.LogBound.PlaneAnchor.PencilInlet

/-!
# Smoothing a spread of the joined plane equation

The central coefficients may only be known after an initial restriction.
Choose the smoothing there and clear the additional excluded locus in
the original chart. At a final restriction through the same generic
mark the descended coefficients and labels are pulled along the same pass
as the incidence data.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {H K J : Hall} {δ r : H.A}

/-- Factor at the common generic mark, which need not be the origin of H. -/
private theorem at_mark {q : Pass K H} (hq : q.Inlet δ) {p : Pass J H}
    (hp : p.Inlet r) (hd : δ ∣ r) (e : p.lift J.zero = q.lift K.zero) :
    ∃ u : Pass J K, u.Pointed ∧ q.comp u = p ∧ u.Inlet (q.ψ r) := by
  obtain ⟨f, hf⟩ := hq.factor p.toHom (isUnit_of_dvd_unit (map_dvd p.ψ hd) hp.unit)
  have h : f.Anchored := by
    apply hq.principal.pt_injective
    change (q.toHom.comp f).pt J.a = q.pt K.a
    rw [hf, ← J.loc_zero, ← K.loc_zero, ← p.loc_lift, ← q.loc_lift, e]
  obtain ⟨u, rfl, hu⟩ := h.exists_pointed
  have comp : q.comp u = p := Pass.eq hf J.zero ((congrArg q.lift hu).trans e.symm)
  refine ⟨u, hu, comp, Hom.Inlet.of_comp hq.principal ?_⟩
  change (q.comp u).Inlet r
  rwa [comp]

variable {N ι : Type} [Finite N] [Finite ι] {d : ℕ}

/-- Simultaneous restriction for the descended equation and all its nodes.
The excluded locus `i` for the incidence maps is cleared together with
the pencil test. Neither has to be a unit on the original chart. -/
theorem joined_inlet (q : Pass K H) (hq : q.Inlet δ)
    (A : Plain K.E (Terms d)) (ht : A.poly = test d K.E)
    (z : ι → H.A) (hz : Charted H.E z) (a : Terms d → K.A)
    (x : N → Fin 3 → K.A) (hx : ∀ j, ∃ i, x j i ≠ 0)
    (i : K.A) (ni : i ≠ 0) :
    ∃ (b : Terms d → K.E) (s : H.A), s ≠ 0 ∧
      ∀ (J : Hall) (p : Pass J H) (r : H.A), p.Inlet r → δ ∣ r → s ∣ r →
        p.lift J.zero = q.lift K.zero →
        ∃ u : Pass J K, u.Pointed ∧ q.comp u = p ∧ u.Inlet (q.ψ r) ∧ IsUnit (u.ψ i) ∧
          PencilOn J (p.ψ ∘ z) (u.ψ ∘ a) (u.ψ ∘ algebraMap K.E K.A ∘ b)
            (fun j => u.ψ ∘ x j) := by
  obtain ⟨b, t, ht, work⟩ := pencil_inlet A ht (q.ψ ∘ z)
    (charted_pass q hq.principal.etale hz) a x hx
  let := q.ψ.toAlgebra
  have := hq.away
  obtain ⟨m, s, hs⟩ := IsLocalization.Away.surj δ (t * i)
  change t * i * q.ψ δ ^ m = q.ψ s at hs
  have ns : s ≠ 0 := fun e => (mul_ne_zero (mul_ne_zero ht ni) (pow_ne_zero m hq.unit.ne_zero))
    (hs.trans (by rw [e, map_zero]))
  refine ⟨b, s, ns, ?_⟩
  intro J p r hp hd hsr e
  obtain ⟨u, hu, comp, hi⟩ := at_mark hq hp hd e
  have dv : t * i ∣ q.ψ r := (dvd_of_mul_right_eq _ hs).trans (map_dvd q.ψ hsr)
  refine ⟨u, hu, comp, hi, isUnit_of_dvd_unit
    (map_dvd u.ψ ((dvd_mul_left i t).trans dv)) hi.unit, ?_⟩
  have coord : u.ψ ∘ q.ψ ∘ z = p.ψ ∘ z := by rw [← comp]; rfl
  rw [← coord]
  exact work J u _ hi ((dvd_mul_right t i).trans dv)

/-- Restrict the original chart at its generic mark, simultaneously
keeping the marked incidence data and the smoothing pencil. The pass
to the intermediate chart is pointed, as required by incidence descent. -/
theorem joined_at_generic [GeometricPeriods.Tin]
    (q : Pass K H) (hq : q.Inlet δ) (s : H.Mark) (mark : q.lift K.zero = s)
    (inj : Function.Injective (H.loc s))
    (A : Plain K.E (Terms d)) (ht : A.poly = test d K.E)
    (z : ι → H.A) (hz : Charted H.E z) (a : Terms d → K.A)
    (x : N → Fin 3 → K.A) (hx : ∀ j, ∃ i, x j i ≠ 0)
    (i : K.A) (ni : K.loc K.zero i ≠ 0) :
    ∃ (b : Terms d → K.E) (r : H.A) (J : Hall) (p : Pass J H) (u : Pass J K),
      p.Inlet r ∧ p.lift J.zero = s ∧ u.Pointed ∧ q.comp u = p ∧ IsUnit (u.ψ i) ∧
      PencilOn J (p.ψ ∘ z) (u.ψ ∘ a) (u.ψ ∘ algebraMap K.E K.A ∘ b)
        (fun j => u.ψ ∘ x j) := by
  obtain ⟨b, t, ht, work⟩ := joined_inlet q hq A ht z hz a x hx i
    (fun e => ni (by rw [e, map_zero]))
  obtain ⟨J, p, hp, e⟩ := Pass.inlet_mark s (δ * t)
    ((map_ne_zero_iff _ inj).mpr (mul_ne_zero hq.ne ht))
  obtain ⟨u, hu, comp, -, unit, pencil⟩ :=
    work J p _ hp (dvd_mul_right δ t) (dvd_mul_left t δ) (e.trans mark.symm)
  exact ⟨b, _, J, p, u, hp, e, hu, comp, unit, pencil⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
