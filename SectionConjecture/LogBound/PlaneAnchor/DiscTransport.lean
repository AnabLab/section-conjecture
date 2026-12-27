import SectionConjecture.LogBound.PlaneAnchor.DiscWindow
import SectionConjecture.LogBound.PlaneAnchor.DiscPatch

/-!
# Replacing an arc by a straight chord in a moving plane disc

The image of the coordinate ball in each nearby affine fibre is the
intersection of that fibre with one fixed open subset of the plane.
A compact path and short connectors in the open subset give the patch
comparison used to cancel the connectors at consecutive vertices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc.LocalDisc.Window

open Set Metric Filter Topology
open scoped unitInterval

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {F : B × ℂ × ℂ → ℂ} {p s : B} {z : ℂ × ℂ} {k : ℂ × ℂ →L[ℂ] ℂ}
  {D : LocalDisc F p z k} (W : D.Window)

/-- The disc as a map into the affine fibre itself. -/
def lift (hs : s ∈ W.U) : C(↥(ball (k z) W.r), {x : ℂ × ℂ // F (s,x) = 0}) where
  toFun t := ⟨D.xy (s,t.val), (W.eqn hs t.property).2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (W.regular s hs t.val t.property).disc.continuousAt.comp
      (f := fun u : ↥(ball (k z) W.r) => (s,u.val)) (continuous_const.prodMk continuous_subtype_val).continuousAt

theorem embedding (hs : s ∈ W.U) : IsEmbedding (W.lift hs) := by
  have h : (fun x : {x : ℂ × ℂ // F (s,x) = 0} => k x.val) ∘ W.lift hs = Subtype.val :=
    funext fun t => (W.eqn hs t.property).1
  exact IsEmbedding.of_comp (W.lift hs).continuous (k.continuous.comp continuous_subtype_val)
    (by rw [show (k ∘ Subtype.val) ∘ ⇑(W.lift hs) = Subtype.val from h]; exact IsEmbedding.subtypeVal)

theorem mem_range (hs : s ∈ W.U) (x : {x : ℂ × ℂ // F (s,x) = 0}) :
    x ∈ range (W.lift hs) ↔ x.val ∈ W.domain := by
  constructor
  · rintro ⟨t,rfl⟩
    exact W.maps hs t.property
  · intro h
    exact ⟨⟨k x.val, h.2⟩, Subtype.ext (W.unique s hs x.val h.1 x.property)⟩

/-- A continuous family, for example one supplied by an exterior trivialization,
remains in this disc on a compact parameter interval. -/
theorem retains {X : Type} [TopologicalSpace X] {i : X} {g : X × I → ℂ × ℂ}
    (hg : Continuous g) (h : ∀ t, g (i,t) ∈ W.domain) :
    ∀ᶠ x in 𝓝 i, ∀ t, g (x,t) ∈ W.domain :=
  compact_piece (Q := fun t => t.2 ∈ W.domain) hg
    (fun t => continuousAt_snd.eventually (W.isOpen.eventually_mem (h t)))

/-- If the old and new vertices approach the same point, the entire
connector stays in any prescribed open neighbourhood of that point. -/
theorem connector {X : Type} [TopologicalSpace X] {i : X} {u : X → B} {a b : X → ℂ × ℂ}
    {x : ℂ × ℂ} {V : Set (ℂ × ℂ)} (hx : x ∈ W.domain) (he : F (p,x) = 0)
    (ho : IsOpen V) (hv : x ∈ V) (hu : Tendsto u (𝓝 i) (𝓝 p))
    (ha : Tendsto a (𝓝 i) (𝓝 x)) (hb : Tendsto b (𝓝 i) (𝓝 x)) :
    ∀ᶠ t in 𝓝 i, ∀ v ∈ Icc (0 : ℝ) 1,
      D.xy (u t, k (a t) + (v : ℂ) * (k (b t) - k (a t))) ∈ V := by
  have ht := (W.regular p W.initial (k x) hx.2).disc.continuousAt
  have hm : D.xy (p,k x) ∈ V := by rwa [W.unique p W.initial x hx.1 he]
  exact short_connector_tendsto (P := fun t => D.xy t ∈ V) hu ((k.continuous.tendsto x).comp ha)
    ((k.continuous.tendsto x).comp hb) (ht.eventually (ho.eventually_mem hm))

variable {T : Type} [TopologicalSpace T]

/-- Membership in one coordinate patch supplies the square for the Betti
comparison in an ambient fibre. This applies to the two arcs and the
short connectors at their two vertices. -/
theorem patch (hs : s ∈ W.U) (j : {x : ℂ × ℂ // F (s,x) = 0} → T) (hj : IsEmbedding j)
    {x y x' y' : T} {a : Path x y} {b : Path x' y'} {l : Path x x'} {r : Path y y'}
    (ha : ∀ t, a t ∈ j '' (Subtype.val ⁻¹' W.domain))
    (hb : ∀ t, b t ∈ j '' (Subtype.val ⁻¹' W.domain))
    (hl : ∀ t, l t ∈ j '' (Subtype.val ⁻¹' W.domain))
    (hr : ∀ t, r t ∈ j '' (Subtype.val ⁻¹' W.domain)) :
    Node.Patch a b l r := by
  let f : C(↥(ball (k z) W.r), T) := ⟨j ∘ W.lift hs, hj.continuous.comp (W.lift hs).continuous⟩
  have h : range f = j '' (Subtype.val ⁻¹' W.domain) := by
    change range (j ∘ ⇑(W.lift hs)) = _
    rw [range_comp, show range (W.lift hs) = Subtype.val ⁻¹' W.domain from Set.ext (W.mem_range hs)]
  apply disc_patch f (hj.comp (W.embedding hs)) <;> rwa [h]

end SectionConjecture.LogBound.PlaneAnchor.Arc.LocalDisc.Window
