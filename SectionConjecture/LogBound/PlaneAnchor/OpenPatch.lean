import SectionConjecture.LogBound.PlaneAnchor.CylinderSweep
import SectionConjecture.LogBound.PlaneAnchor.PlacedInputs

/-!
# Inverse germs on a closed window and openness of the strict patch

A neighbourhood condition on the original plane and one on the chart plane
hold simultaneously on a single closed box in every nearby fibre. Retain
the inverse identities as germs, so that the chart condition in the patch
persists when both the parameter and the point on the curve vary.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Filter Topology Metric

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {A : Chart S G} {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} {g : G}
    {U : Set (S × G × ℂ)} {y : S × G × ℂ} {r : ℝ} {u v : ℂ}

/-- Transfer any two neighbourhood properties, one in each coordinate
system, to the same closed window. -/
theorem At.uniform_window (h : A.At F p a g)
    {P Q : (S × G × ℂ) × ℂ × ℂ → Prop}
    (hp : ∀ᶠ t in 𝓝 ((p, g, (0 : ℂ)), a p), P t)
    (hq : ∀ᶠ t in 𝓝 ((p, g, (0 : ℂ)), (0 : ℂ × ℂ)), Q t) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)),
      A.Window F y r ∧ ∀ z : ℂ × ℂ, ‖z‖ ≤ r → P (y, A.xy (y, z)) ∧ Q (y, z) := by
  have he : A.xy ((p, g, 0), 0) = a p := h.face.self_of_nhds.1
  have ht : Tendsto (fun t => (t.1, A.xy t))
      (𝓝 ((p, g, (0 : ℂ)), (0 : ℂ × ℂ))) (𝓝 ((p, g, 0), a p)) := by
    rw [← he]
    exact continuousAt_fst.tendsto.prodMk_nhds h.inverse.continuousAt.tendsto
  obtain ⟨V, hV, B, hB, hw⟩ := mem_nhds_prod_iff.mp
    (h.inverse.eventually_analyticAt.and
      (h.right.and (h.equation.and ((ht.eventually hp).and hq))))
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp hB
  refine ⟨r, hr, ?_⟩
  filter_upwards [hV] with y hy
  have e (z : ℂ × ℂ) (hz : ‖z‖ ≤ r) := hw (a := (y, z)) ⟨hy, hs (mem_closedBall_zero_iff.mpr hz)⟩
  exact ⟨⟨fun z hz => (e z hz).1, fun z hz => (e z hz).2.1,
    fun z hz => (e z hz).2.2.1⟩, fun z hz => (e z hz).2.2.2⟩

/-- The forward chart is analytic at the image of every point in the box.
The inverse and normal-form identities hold on ambient neighbourhoods. -/
def BoxGerms (A : Chart S G) (F : Pencil S G) (y : S × G × ℂ) (r : ℝ) : Prop :=
  ∀ z : ℂ × ℂ, ‖z‖ ≤ r →
    AnalyticAt ℂ A.uv (y, A.xy (y, z)) ∧
    (∀ᶠ t in 𝓝 (y, A.xy (y, z)), A.xy (t.1, A.uv t) = t.2) ∧
    (∀ᶠ t in 𝓝 (y, z), A.uv (t.1, A.xy t) = t.2 ∧
      F.equation (t.1, A.xy t) = t.2.1 * t.2.2 - t.1.2.2 * A.h t.1)

/-- One radius suffices for the usual window and both sets of germs. -/
theorem At.window_germs (h : A.At F p a g) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), A.Window F y r ∧ A.BoxGerms F y r := by
  obtain ⟨r, hr, H⟩ := h.uniform_window
    (h.forward.eventually_analyticAt.and h.left.eventually_nhds)
    (h.right.and h.equation).eventually_nhds
  refine ⟨r, hr, H.mono fun y hy => ⟨hy.1, ?_⟩⟩
  intro z hz
  obtain ⟨⟨ha, hl⟩, he⟩ := hy.2 z hz
  exact ⟨ha, hl, he⟩

/-- At any point of the closed patch the left inverse persists under
small perturbations, including perturbations of the parameter. -/
theorem BoxGerms.at_patch (h : A.BoxGerms F y r) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)
    {x : ℂ × ℂ} (hx : x ∈ A.patch F y u v) :
    AnalyticAt ℂ A.uv (y, x) ∧ (∀ᶠ t in 𝓝 (y, x), A.xy (t.1, A.uv t) = t.2) := by
  obtain ⟨_, he, h₁, h₂⟩ := hx
  obtain ⟨ha, hl, -⟩ := h (A.uv (y, x))
    (by rw [Prod.norm_def]; exact max_le (h₁.trans hu) (h₂.trans hv))
  rw [he] at ha hl
  exact ⟨ha, hl⟩

/-- The union of the strict patches in the total affine family. -/
def strictLocus (A : Chart S G) (F : Pencil S G) (U : Set (S × G × ℂ)) (u v : ℂ) :
    Set (F.locus U) :=
  {t | (⟨t.val.2, t.property.2⟩ : F.fibre t.val.1) ∈ A.strictPatch F t.val.1 u v}

omit [NormedSpace ℂ S] [NormedSpace ℂ G] in
/-- In a fixed fibre the open deletion restricts to the same strict patch. -/
@[simp] theorem insert_mem_strictLocus (hy : y ∈ U) (x : F.fibre y) :
    Pencil.insert (F := F) hy x ∈ A.strictLocus F U u v ↔ x ∈ A.strictPatch F y u v :=
  Iff.rfl

/-- Relative openness holds even if the parameter domain is restricted
to a ray or a circle. Both cut radii may attain the window radius. -/
theorem isOpen_strictLocus (h : ∀ y ∈ U, A.BoxGerms F y r)
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) : IsOpen (A.strictLocus F U u v) := by
  apply isOpen_iff_eventually.mpr
  intro t ht
  change t.val.2 ∈ A.patch F t.val.1 u v ∧ ‖(A.uv t.val).1‖ < ‖u‖ ∧
    ‖(A.uv t.val).2‖ < ‖v‖ at ht
  obtain ⟨ha, hl⟩ := (h t.val.1 t.property.1).at_patch hu hv ht.1
  have h₁ : ∀ᶠ q in 𝓝 t.val, ‖(A.uv q).1‖ < ‖u‖ :=
    ha.continuousAt.fst.norm.eventually (gt_mem_nhds ht.2.1)
  have h₂ : ∀ᶠ q in 𝓝 t.val, ‖(A.uv q).2‖ < ‖v‖ :=
    ha.continuousAt.snd.norm.eventually (gt_mem_nhds ht.2.2)
  have c : Tendsto (fun q : F.locus U => q.val) (𝓝 t) (𝓝 t.val) :=
    continuous_subtype_val.tendsto t
  filter_upwards [c.eventually hl, c.eventually h₁, c.eventually h₂] with q he hq₁ hq₂
  exact ⟨⟨q.property.2, he, hq₁.le, hq₂.le⟩, hq₁, hq₂⟩

/-- Restricting to one fibre gives the strict patch used to cut its exterior. -/
theorem BoxGerms.isOpen_strictPatch (h : A.BoxGerms F y r) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    IsOpen (A.strictPatch F y u v) := by
  have H : ∀ z ∈ ({y} : Set (S × G × ℂ)), A.BoxGerms F z r := by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact h
  exact (isOpen_strictLocus H hu hv).preimage
    (Pencil.insert (F := F) (Set.mem_singleton y)).continuous

/-- Choose the open parameter domain before choosing the two cuts. -/
theorem At.open_window (h : A.At F p a g) :
    ∃ (r : ℝ) (U : Set (S × G × ℂ)), 0 < r ∧ IsOpen U ∧ (p, g, (0 : ℂ)) ∈ U ∧
      (∀ y ∈ U, A.Window F y r ∧ A.BoxGerms F y r) ∧
      ∀ u v : ℂ, ‖u‖ ≤ r → ‖v‖ ≤ r → IsOpen (A.strictLocus F U u v) := by
  obtain ⟨r, hr, H⟩ := h.window_germs
  obtain ⟨V, hV, ho, hp⟩ := _root_.mem_nhds_iff.mp H
  refine ⟨r, V, hr, ho, hp, fun _ hy => hV hy, fun u v hu hv => ?_⟩
  exact isOpen_strictLocus (U := V) (A := A) (F := F) (r := r) (fun _ hy => (hV hy).2) hu hv

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
