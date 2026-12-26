import SectionConjecture.LogBound.PlaneAnchor.DiscChord

/-!
# Matching regular discs on two parameter slices

Use one projection for the two germs at a given point of the central
fibre. The projection can vary from point to point. In particular a
subdivision vertex can use its own projection, independently of the
projections used on either adjacent piece.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Set Filter Metric Topology

variable {B J : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {F : B × ℂ × ℂ → ℂ} {p q : B} {z : ℂ × ℂ} {k : ℂ × ℂ →L[ℂ] ℂ}
  {A : J → B × ℂ × ℂ → ℂ} {w : B → ℂ}

/-- The data at one regular point, including a chart small enough to
integrate the whole family. -/
structure Chart (F : B × ℂ × ℂ → ℂ) (A : J → B × ℂ × ℂ → ℂ)
    (w : B → ℂ) (p : B) (z : ℂ × ℂ) (k : ℂ × ℂ →L[ℂ] ℂ) where
  disc : LocalDisc F p z k
  family : disc.Family A w
  window : disc.Window
  small : window.r ≤ family.r

/-- Regularity is a condition on the plane equation before any choice of projection. -/
structure SmoothAt (F : B × ℂ × ℂ → ℂ) (A : J → B × ℂ × ℂ → ℂ)
    (p : B) (z : ℂ × ℂ) : Prop where
  plane : AnalyticAt ℂ F (p,z)
  zero : F (p,z) = 0
  regular : fderiv ℂ F (p,z) (0,0,1) ≠ 0 ∨ fderiv ℂ F (p,z) (0,1,0) ≠ 0
  numerator : ∀ j, AnalyticAt ℂ (A j) (p,z)

/-- A single linear projection for both germs, with independent radii. -/
structure Pair (F : B × ℂ × ℂ → ℂ) (A : J → B × ℂ × ℂ → ℂ)
    (w : B → ℂ) (p q : B) (z : ℂ × ℂ) where
  proj : ℂ × ℂ →L[ℂ] ℂ
  left : Chart F A w p z proj
  right : Chart F A w q z proj

theorem SmoothAt.chart [FiniteDimensional ℂ B] [Finite J] (h : SmoothAt F A p z)
    (w : B → ℂ) (hd : det k F (p,z) ≠ 0) : Nonempty (Chart F A w p z k) := by
  obtain ⟨D⟩ := local_disc h.plane h.zero hd
  obtain ⟨H⟩ := D.family w h.plane hd h.numerator
  obtain ⟨W,hr,_⟩ := D.window h.plane hd H.pos isOpen_univ (mem_univ _)
  exact ⟨D,H,W,hr⟩

theorem SmoothAt.pair [FiniteDimensional ℂ B] [Finite J] (h : SmoothAt F A p z)
    (h' : SmoothAt F A q z) (w : B → ℂ) : Nonempty (Pair F A w p q z) := by
  let y (j : Bool) := if j then p else q
  obtain ⟨k,_,hk⟩ := common_projection (fun j => fderiv ℂ F (y j,z) (0,0,1))
    (fun j => fderiv ℂ F (y j,z) (0,1,0))
    (fun j => by cases j; exact h'.regular; exact h.regular)
  exact ⟨k, Classical.choice (h.chart w (k := k) (hk true)),
    Classical.choice (h'.chart w (k := k) (hk false))⟩

namespace Chart

variable (M : Chart F A w p z k)

/-- Move a vertex by keeping its own linear coordinate fixed. -/
def vertex (s : B) : ℂ × ℂ := M.disc.xy (s,k z)

theorem analytic_vertex : AnalyticAt ℂ M.vertex p :=
  M.disc.analytic.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

theorem vertex_at : M.vertex p = z := M.disc.centre

theorem vertex_on : ∀ᶠ s in 𝓝 p, F (s,M.vertex s) = 0 := by
  filter_upwards [M.window.base.mem_nhds M.window.initial] with s hs
  exact (M.window.eqn hs (mem_ball_self M.window.pos)).2

end Chart

namespace Pair

variable (D : Pair F A w p q z) {X : Type} [TopologicalSpace X] {x : X} {u u' : X → B}

/-- Both analytic sections still agree on the common face. -/
theorem vertex_face (hu : Tendsto u (𝓝 x) (𝓝 p)) (hu' : Tendsto u' (𝓝 x) (𝓝 q))
    (he : ∀ᶠ t in 𝓝 (x,z), F (u t.1,t.2) = F (u' t.1,t.2)) :
    ∀ᶠ t in 𝓝 x, D.left.vertex (u t) = D.right.vertex (u' t) :=
  (tendsto_id.prodMk_nhds (tendsto_const_nhds (x := D.proj z))).eventually
    (D.left.disc.face D.right.disc hu hu' he)

/-- The same reference piece lies in the open domains of both readings. -/
def domain := D.left.window.domain ∩ D.right.window.domain

theorem isOpen : IsOpen D.domain := D.left.window.isOpen.inter D.right.window.isOpen

theorem mem : z ∈ D.domain := ⟨D.left.window.mem,D.right.window.mem⟩

theorem projection {v : ℂ × ℂ} (hv : v ∈ D.domain) :
    D.proj v ∈ ball (D.proj z) (min D.left.family.r D.right.family.r) := by
  rw [mem_ball, lt_min_iff]
  exact ⟨(mem_ball.mp hv.1.2).trans_le D.left.small,
    (mem_ball.mp hv.2.2).trans_le D.right.small⟩

/-- The endpoint terms agree on the whole common face for any two matching
pairs of endpoints, whether continued in this disc or supplied at a seam. -/
theorem endpoints [Finite J] (h : SmoothAt F A p z) (h' : SmoothAt F A q z)
    (hu : Tendsto u (𝓝 x) (𝓝 p)) (hu' : Tendsto u' (𝓝 x) (𝓝 q))
    (he : ∀ᶠ t in 𝓝 (x,z), F (u t.1,t.2) = F (u' t.1,t.2))
    (hA : ∀ j, ∀ᶠ t in 𝓝 (x,z), A j (u t.1,t.2) = A j (u' t.1,t.2))
    {a b a' b' : X → ℂ × ℂ} (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (ha₀ : a x ∈ D.domain) (hb₀ : b x ∈ D.domain)
    (ea : a =ᶠ[𝓝 x] a') (eb : b =ᶠ[𝓝 x] b') :
    ∀ᶠ t in 𝓝 x, ∀ j,
      primitive (D.proj z) (D.left.disc.density (A j)) (u t,D.proj (b t)) -
        primitive (D.proj z) (D.left.disc.density (A j)) (u t,D.proj (a t)) =
      primitive (D.proj z) (D.right.disc.density (A j)) (u' t,D.proj (b' t)) -
        primitive (D.proj z) (D.right.disc.density (A j)) (u' t,D.proj (a' t)) :=
  D.left.family.face D.right.family h.plane h'.plane hu hu' he hA
    (D.proj.continuous.continuousAt.comp ha) (D.proj.continuous.continuousAt.comp hb)
    (D.projection ha₀) (D.projection hb₀) (ea.fun_comp D.proj) (eb.fun_comp D.proj)

end Pair

end SectionConjecture.LogBound.PlaneAnchor.Arc
