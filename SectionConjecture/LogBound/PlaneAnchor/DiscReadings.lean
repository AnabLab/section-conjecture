import SectionConjecture.LogBound.PlaneAnchor.DiscChain

/-!
# Analytic readings on the whole regular chain

Keep the two seam sections and continue each intermediate vertex by
its own fixed projection. The difference of the endpoint primitives is
holomorphic for each piece, with zero logarithmic coefficient. On the
common face these differences agree in the two sets of parameters.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Filter Topology
open scoped unitInterval

variable {B J : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {F : B × ℂ × ℂ → ℂ} {p q : B} {A : J → B × ℂ × ℂ → ℂ} {w : B → ℂ}
  {z : ℂ × ℂ} {k : ℂ × ℂ →L[ℂ] ℂ} {γ : I → ℂ × ℂ}

namespace Chart

variable (M : Chart F A w p z k)

/-- The constant term on one oriented piece. -/
def value (a b : B → ℂ × ℂ) (j : J) (s : B) : ℂ :=
  primitive (k z) (M.disc.density (A j)) (s,k (b s)) -
    primitive (k z) (M.disc.density (A j)) (s,k (a s))

/-- The integrand on the same projected chord, with its actual speed. -/
def integrand (a b : B → ℂ × ℂ) (j : J) (s : B) (_ : ℂ) (t : ℝ) : ℂ :=
  M.disc.density (A j) (s,segmentCoord (k (a s)) (k (b s)) t) * (k (b s) - k (a s))

end Chart

namespace Chain

variable (H : Chain F A w p q γ) {a b : B → ℂ × ℂ}

/-- Vertex sections on the first side, with fixed choices at both ends. -/
def first (a b : B → ℂ × ℂ) := H.vertices a b (fun t => (H.pair t).left.vertex)

/-- Vertex sections in the comparison family. -/
def second (a b : B → ℂ × ℂ) := H.vertices a b (fun t => (H.pair t).right.vertex)

theorem first_vertices (ha : AnalyticAt ℂ a p) (hb : AnalyticAt ℂ b p)
    (ha₀ : a p = γ 0) (hb₀ : b p = γ 1)
    (he : ∀ᶠ s in 𝓝 p, F (s,a s) = 0 ∧ F (s,b s) = 0) : H.Vertices p (H.first a b) :=
  H.vertices_of ha hb ha₀ hb₀ he _ (fun t => (H.pair t).left.analytic_vertex)
    (fun t => (H.pair t).left.vertex_at) (fun t => (H.pair t).left.vertex_on)

theorem second_vertices (ha : AnalyticAt ℂ a q) (hb : AnalyticAt ℂ b q)
    (ha₀ : a q = γ 0) (hb₀ : b q = γ 1)
    (he : ∀ᶠ s in 𝓝 q, F (s,a s) = 0 ∧ F (s,b s) = 0) : H.Vertices q (H.second a b) :=
  H.vertices_of ha hb ha₀ hb₀ he _ (fun t => (H.pair t).right.analytic_vertex)
    (fun t => (H.pair t).right.vertex_at) (fun t => (H.pair t).right.vertex_on)

theorem readings {v : Fin (H.n+1) → B → ℂ × ℂ} (hv : H.Vertices p v)
    (i : Fin H.n) (j : J) :
    let M := (H.pair (H.centre i)).left
    Expansion p w (M.integrand (v i.castSucc) (v i.succ) j)
      (M.value (v i.castSucc) (v i.succ) j) 0 := by
  let M := (H.pair (H.centre i)).left
  exact M.family.chord M.window M.small (hv.analytic i.castSucc) (hv.analytic i.succ)
    (by rw [hv.initial]; exact (H.left i).1) (by rw [hv.initial]; exact (H.right i).1) j

theorem comparison_readings {v : Fin (H.n+1) → B → ℂ × ℂ} (hv : H.Vertices q v)
    (i : Fin H.n) (j : J) :
    let M := (H.pair (H.centre i)).right
    Expansion q w (M.integrand (v i.castSucc) (v i.succ) j)
      (M.value (v i.castSucc) (v i.succ) j) 0 := by
  let M := (H.pair (H.centre i)).right
  exact M.family.chord M.window M.small (hv.analytic i.castSucc) (hv.analytic i.succ)
    (by rw [hv.initial]; exact (H.left i).2) (by rw [hv.initial]; exact (H.right i).2) j

variable {X : Type} [TopologicalSpace X] {x : X} {u u' : X → B} {a' b' : B → ℂ × ℂ}

theorem vertices_face (hu : Tendsto u (𝓝 x) (𝓝 p)) (hu' : Tendsto u' (𝓝 x) (𝓝 q))
    (he : ∀ t, ∀ᶠ r in 𝓝 (x,γ t), F (u r.1,r.2) = F (u' r.1,r.2))
    (ha : ∀ᶠ t in 𝓝 x, a (u t) = a' (u' t)) (hb : ∀ᶠ t in 𝓝 x, b (u t) = b' (u' t)) :
    ∀ᶠ t in 𝓝 x, ∀ i, H.first a b i (u t) = H.second a' b' i (u' t) := by
  refine eventually_all.mpr fun i => ?_
  unfold first second vertices
  split_ifs
  · exact ha
  · exact hb
  · exact (H.pair _).vertex_face hu hu' (he _)

/-- Equality of the holomorphic term on every piece, simultaneously in all
columns, with the same subdivision and choices of vertices. -/
theorem face [Finite J] (h : ∀ t, SmoothAt F A p (γ t)) (h' : ∀ t, SmoothAt F A q (γ t))
    (hu : Tendsto u (𝓝 x) (𝓝 p)) (hu' : Tendsto u' (𝓝 x) (𝓝 q))
    (he : ∀ t, ∀ᶠ r in 𝓝 (x,γ t), F (u r.1,r.2) = F (u' r.1,r.2))
    (hA : ∀ t j, ∀ᶠ r in 𝓝 (x,γ t), A j (u r.1,r.2) = A j (u' r.1,r.2))
    {v v' : Fin (H.n+1) → B → ℂ × ℂ} (hv : H.Vertices p v)
    (eq : ∀ᶠ t in 𝓝 x, ∀ i, v i (u t) = v' i (u' t)) :
    ∀ᶠ t in 𝓝 x, ∀ i : Fin H.n, ∀ j,
      let D := H.pair (H.centre i)
      D.left.value (v i.castSucc) (v i.succ) j (u t) =
        D.right.value (v' i.castSucc) (v' i.succ) j (u' t) := by
  have hx : u x = p := by
    by_contra hn
    exact (hu.eventually (isOpen_ne_fun (continuous_const (y := u x)) continuous_id
      |>.eventually_mem (show u x ≠ id p from hn))).self_of_nhds rfl
  have hc (i) : ContinuousAt (v i ∘ u) x := by
    unfold ContinuousAt
    rw [Function.comp_apply, hx]
    exact (hv.analytic i).continuousAt.tendsto.comp hu
  refine eventually_all.mpr fun i => ?_
  exact (H.pair (H.centre i)).endpoints (h _) (h' _) hu hu' (he _) (hA _)
    (hc i.castSucc) (hc i.succ)
    (by rw [hx, hv.initial]; exact H.left i)
    (by rw [hx, hv.initial]; exact H.right i)
    (a' := v' i.castSucc ∘ u') (b' := v' i.succ ∘ u')
    (eq.mono fun _ e => e i.castSucc) (eq.mono fun _ e => e i.succ)

end Chain

end SectionConjecture.LogBound.PlaneAnchor.Arc
