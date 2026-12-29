import SectionConjecture.LogBound.PlaneAnchor.CutProduct
import SectionConjecture.LogBound.PlaneAnchor.RadialCylinder

/-!
# A radial sweep in the original plane coordinates

For trperiod, Lemma `lem:gen`, the radius on each cylinder is allowed
to change with time in its interior. Both rims keep exactly the labels
of the exterior product. The sweep specializes to the prescribed cone.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open Filter Topology
open scoped unitInterval

variable {S G E X O : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    {F : Pencil S G} {A : E → Chart S G} {U K V : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    (P : H.Product π j V O)

/-- Follow one logarithm on the positive ray up to its two central discs.
In particular both endpoints use the same angular parameter as the exterior. -/
theorem radial_window (base : ∀ z, π (j z) = z.val.1) (y : C(I, ↥V)) (e : E)
    (L : I → ℂ) (hc : ContinuousOn L (Set.Ioi (0 : I)))
    (hn : ∀ t, 0 < t → (L t).re < 0)
    (hr : Tendsto (fun t => (L t).re) (𝓝[>] (0 : I)) atBot)
    (hi : ∃ a : ℝ, Tendsto (fun t => (L t).im) (𝓝[>] (0 : I)) (𝓝 a))
    (m : (A e).Cylinder F (y 0).val (u e) (v e) (cone (u e) (v e)))
    (n : ∀ t, 0 < t → (A e).Cylinder F (y t).val (u e) (v e) (neck (u e) (v e) (L t))) :
    ∃ h : C(I × I × Circle, X),
      (∀ t q, π (h (t, q)) = (y t).val) ∧
      (∀ q, h (0, q) = j (Pencil.insert (H.sub (P.sub (y 0).property)) (m.lift q))) ∧
      (∀ q, h (1, q) = j (Pencil.insert (H.sub (P.sub (y 1).property))
        ((n 1 zero_lt_one).lift q))) ∧
      ∀ t z, h (t, 0, z) = P.map (y t, P.label (e, false) z) ∧
        h (t, 1, z) = P.map (y t, P.label (e, true) z) := by
  obtain ⟨w, g, -, ends, full, star, face⟩ := radial_cylinder (u e) (v e) L hc hn hr hi
  let f (q : I × I × Circle) := (A e).xy ((y q.1).val, g q)
  have old (q : I × Circle) : f (0, q) = m.map q := by
    rw [m.apply]
    exact congrArg (fun z => (A e).xy ((y 0).val, z)) (face q.1 q.2)
  have pos (t : I) (ht : 0 < t) (v' : I) (z : Circle) :
      f (t, v', z) = (n t ht).map (w t v', z) := by
    rw [(n t ht).apply]
    exact congrArg (fun z => (A e).xy ((y t).val, z)) (star t ht v' z)
  have mem (q : I × I × Circle) : f q ∈ (A e).patch F (y q.1).val (u e) (v e) := by
    rcases q with ⟨t, a, z⟩
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht | ht
    · subst t
      rw [old]
      exact m.mem _
    · rw [pos t ht]
      exact (n t ht).mem _
  have ball (q : I × I × Circle) : ‖g q‖ ≤ r := by
    have coord : (A e).uv ((y q.1).val, f q) = g q := by
      rcases q with ⟨t, a, z⟩
      rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht | ht
      · subst t
        rw [old]
        exact (m.coord _).trans (face a z).symm
      · rw [pos t ht]
        exact ((n t ht).coord _).trans (star t ht a z).symm
    rw [← coord, Prod.norm_def]
    exact max_le ((mem q).2.2.1.trans (H.below e).le) ((mem q).2.2.2.trans (H.above e).le)
  have hy (t : I) := H.sub (P.sub (y t).property)
  have cy : Continuous (fun q : I × I × Circle => (y q.1).val) :=
    continuous_subtype_val.comp (y.continuous.comp continuous_fst)
  have cf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact ((H.windows.window e _ (hy q.1)).inverse _ (ball q)).continuousAt.comp
      (f := fun s : I × I × Circle => ((y s.1).val, g s)) (cy.prodMk g.continuous).continuousAt
  let b : C(I × I × Circle, F.locus U) :=
    ⟨fun q => ⟨((y q.1).val, f q), hy q.1, (mem q).1⟩, (cy.prodMk cf).subtype_mk _⟩
  have zero (q : I × Circle) : b (0, q) = Pencil.insert (hy 0) (m.lift q) :=
    Subtype.ext (Prod.ext rfl (old q))
  have live (t : I) (ht : 0 < t) (a : I) (z : Circle) :
      b (t, a, z) = Pencil.insert (hy t) ((n t ht).lift (w t a, z)) :=
    Subtype.ext (Prod.ext rfl (pos t ht a z))
  refine ⟨j.comp b, fun t q => base _, fun q => congrArg j (zero q), ?_, ?_⟩
  · rintro ⟨a, z⟩
    exact congrArg j (by rw [live 1 zero_lt_one, full])
  · intro t z
    rw [P.rim, P.rim]
    simp only [ContinuousMap.comp_apply]
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht | ht
    · subst t
      rw [zero, zero]
      exact (H.rim_lift j (P.sub (y 0).property) m z).imp Eq.symm Eq.symm
    · rw [live t ht, live t ht, (ends t).1, (ends t).2.1]
      exact (H.rim_lift j (P.sub (y t).property) (n t ht) z).imp Eq.symm Eq.symm

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
