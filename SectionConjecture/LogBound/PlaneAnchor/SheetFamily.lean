import SectionConjecture.LogBound.PlaneAnchor.SheetMotion
import SectionConjecture.LogBound.PlaneAnchor.PairedReadings

/-!
# One domain for the motion of all readings

Shrink once at the centre, before the logarithmic domain and the initial
mark are chosen. Realizations are needed at every lift, while continuity
of the logarithm of the unit is only a statement on the ordinary base.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.CutReading

open AlgebraicGeometry Filter Topology Chart.Cuts.Product
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {S G E X J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [Finite E]
    {p : S} {g : G} {F : Pencil S G} {A : Option E → Chart S G}
    {u v c : Option E → ℂ} {V : Set (S × G × ℂ)} {r : ℝ}
    {N : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {T : Chart.SeamWindow F A p g}
    (D : CutReading F A p g N T r u v c)
    {H : Hall} {M : SchFT H.A} {π : X → S × G × ℂ}

/-- The smooth family map is independent of the lift. The location
of the corresponding mark can be specified on the logarithmic domain. -/
theorem sheets (hv : V ∈ 𝓝 (p, g, (0 : ℂ)))
    (m : C({x // π x ∈ V ∧ (π x).2.2 ≠ 0}, M.X.pt ℂ)) :
    ∃ U ∈ 𝓝 (p, g, (0 : ℂ)), U ⊆ V ∧
      ∀ (W : Set ((S × G × ℂ) × ℂ)) (loc : ↥W → H.Pt),
        (∀ w : ↥W, w.val.1 ∈ U) → (∀ w : ↥W, Puiseux.q w.val.2 = w.val.1.2.2) →
        (∀ (w : ↥W) q, π q.val = w.val.1 → M.π.pt (m q) = H.seat (loc w)) →
        ∃ Z : Sheets F D.read π V M loc, Z.map = m := by
  have ha : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ e, AnalyticAt ℂ (D.read e).log y :=
    eventually_all.mpr fun e => (D.read e).regular.eventually_analyticAt
  have mem : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), y ∈ V := hv
  obtain ⟨U, hU, hx⟩ := eventually_iff_exists_mem.mp (mem.and (ha.and D.valid))
  refine ⟨U, hU, fun y hy => (hx y hy).1, fun W loc sub time proj => ?_⟩
  refine ⟨⟨fun w => (hx _ (sub w)).1, time,
    fun w => (hx _ (sub w)).2.2.2.2 _ (time w), ?_, m, proj⟩, rfl⟩
  intro e
  exact continuous_iff_continuousAt.mpr fun w =>
    ((hx _ (sub w)).2.1 e).continuousAt.comp
      (f := fun w : ↥W => w.val.1) continuous_subtype_val.fst.continuousAt

end SectionConjecture.LogBound.PlaneAnchor.Node.CutReading
