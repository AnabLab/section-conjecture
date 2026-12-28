import SectionConjecture.LogBound.GeneratingLine.OrderValues

/-!
# A single request for the whole finite family of ordered lines

Trmark 95–119, 155–186. Each ordering can use its own pointed
étale extension. All the maps on the later spread restrict to
one and the same map from the original base. The base itself
is included even if no line is requested.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {R E K Ω J : Type} [CommRing R] [CommRing E] [Field K] [Field Ω]
    [Algebra R K] [Algebra K Ω] {T : J → Type} [∀ j, CommRing (T j)]
    (i : R →+* E) (z : E →+* Ω) (a : ∀ j, E →+* T j) (x : ∀ j, T j →+* Ω)

/-- Compatibility on the original scalar base and on every
ordered extension at its own prescribed point. -/
structure OrderMaps {B : Type} [CommRing B] (u : R →+* B) (v : B →+* Ω) where
  incl : E →+* B
  etale : incl.Etale
  base : incl.comp i = u
  point : v.comp incl = z
  lift : ∀ j, T j →+* B
  lift_etale : ∀ j, (lift j).Etale
  under : ∀ j, (lift j).comp (a j) = incl
  lift_point : ∀ j, v.comp (lift j) = x j

/-- The request is finite even when the ordered extensions differ. -/
theorem order_family [Finite J] (hi : i.Etale)
    (hz : z.comp i = (algebraMap K Ω).comp (algebraMap R K))
    (ha : ∀ j, (a j).Etale) (hx : ∀ j, (x j).comp (a j) = z) :
    ∃ s : Set Ω, s.Finite ∧ (∀ w ∈ s, IsAlgebraic K w) ∧
      ∀ {B : Type} [CommRing B] (u : R →+* B) (v : B →+* Ω),
        u.Etale → Function.Injective v →
        v.comp u = (algebraMap K Ω).comp (algebraMap R K) → s ⊆ Set.range v →
        Nonempty (OrderMaps i z a x u v) := by
  obtain ⟨s, hs, alg, f⟩ := order_values i z hi hz
  have comp (j : J) : (x j).comp ((a j).comp i) = (algebraMap K Ω).comp (algebraMap R K) :=
    by rw [← RingHom.comp_assoc, hx, hz]
  choose t ht alg' g using fun j => order_values _ _
    (RingHom.Etale.stableUnderComposition _ _ hi (ha j)) (comp j)
  refine ⟨s ∪ ⋃ j, t j, hs.union (Set.finite_iUnion ht), ?_, ?_⟩
  · rintro w (hw | hw)
    · exact alg w hw
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw
    exact alg' j w hj
  intro B _ u v hu hv hvu reg
  obtain ⟨k, hk, kb, kp⟩ := f u v hu hv hvu (fun _ hw => reg (.inl hw))
  choose l hl _ lp using fun j => g j u v hu hv hvu
    (fun _ hw => reg (.inr (Set.mem_iUnion.mpr ⟨j, hw⟩)))
  refine ⟨k, hk, kb, kp, l, hl, fun j => ?_, lp⟩
  exact RingHom.ext fun r => hv (RingHom.congr_fun
    (show v.comp ((l j).comp (a j)) = v.comp k by rw [← RingHom.comp_assoc, lp, hx, kp]) r)

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
