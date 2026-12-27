import SectionConjecture.LogBound.PlaneAnchor.DiscDensity
import SectionConjecture.LogBound.PlaneAnchor.DiscEndpoint

/-!
# A common regular disc for the family of plane differentials

Choose the radius before the endpoints and use one segment for every column.
Comparison of the endpoint terms along the face permits different ambient
parameter spaces and radii.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc.LocalDisc

open Metric Filter Topology Set

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {F : B × ℂ × ℂ → ℂ} {p : B} {z : ℂ × ℂ} {k : ℂ × ℂ →L[ℂ] ℂ}
  {J : Type} {A : J → B × ℂ × ℂ → ℂ} {w : B → ℂ}

/-- A common radius for the holomorphic density and straight arc expansions. -/
structure Family (D : LocalDisc F p z k) (A : J → B × ℂ × ℂ → ℂ) (w : B → ℂ) where
  r : ℝ
  pos : 0 < r
  regular : ∀ j, AnalyticOnNhd ℂ (D.density (A j)) (ball p r ×ˢ ball (k z) r)
  arc : ∀ j, ∀ a b : B → ℂ, AnalyticAt ℂ a p → AnalyticAt ℂ b p →
    a p ∈ ball (k z) r → b p ∈ ball (k z) r →
    Expansion p w (fun y _ t => D.density (A j) (y,a y + (t : ℂ) * (b y - a y)) * (b y - a y))
      (fun y => primitive (k z) (D.density (A j)) (y,b y) -
        primitive (k z) (D.density (A j)) (y,a y)) 0

variable (D : LocalDisc F p z k)

/-- A finite family of numerators can be read on one disc. -/
theorem family [FiniteDimensional ℂ B] [Finite J] (w : B → ℂ)
    (hf : AnalyticAt ℂ F (p,z)) (hd : det k F (p,z) ≠ 0)
    (ha : ∀ j, AnalyticAt ℂ (A j) (p,z)) : Nonempty (D.Family A w) := by
  have h (j) := D.analyticAt_density hf hd (ha j)
  choose s hs h₁ using fun j => disc_endpoint (h j) w
  choose t ht h₂ using fun j => Metric.eventually_nhds_iff_ball.mp (h j).eventually_analyticAt
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, r ≤ min (s j) (t j) :=
    eventually_all.mpr fun j => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (lt_min (hs j) (ht j)))
  have pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hst⟩ := (pos.and small).exists
  refine ⟨r,hr,?_,?_⟩
  · intro j
    rw [ball_prod_same]
    exact fun _ hx => h₂ j _ (ball_subset_ball (le_min_iff.mp (hst j)).2 hx)
  · intro j a b ha hb h₀ h₃
    exact h₁ j a b ha hb (ball_subset_ball (le_min_iff.mp (hst j)).1 h₀)
      (ball_subset_ball (le_min_iff.mp (hst j)).1 h₃)

variable {B' : Type} [NormedAddCommGroup B'] [NormedSpace ℂ B']
  {F' : B' × ℂ × ℂ → ℂ} {p' : B'} {A' : J → B' × ℂ × ℂ → ℂ} {w' : B' → ℂ}
  {X : Type} [TopologicalSpace X] {x : X} {u : X → B} {u' : X → B'}
  {D : LocalDisc F p z k} {D' : LocalDisc F' p' z k}

/-- Once the plane equations and the numerators agree on the common face,
the same endpoints give equal primitive differences in all columns. -/
theorem Family.face [Finite J] (H : D.Family A w) (H' : D'.Family A' w')
    (hf : AnalyticAt ℂ F (p,z)) (hf' : AnalyticAt ℂ F' (p',z))
    (hu : Tendsto u (𝓝 x) (𝓝 p)) (hu' : Tendsto u' (𝓝 x) (𝓝 p'))
    (he : ∀ᶠ t in 𝓝 (x,z), F (u t.1,t.2) = F' (u' t.1,t.2))
    (hA : ∀ j, ∀ᶠ t in 𝓝 (x,z), A j (u t.1,t.2) = A' j (u' t.1,t.2))
    {a b a' b' : X → ℂ} (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (h₁ : a x ∈ ball (k z) (min H.r H'.r)) (h₂ : b x ∈ ball (k z) (min H.r H'.r))
    (ea : a =ᶠ[𝓝 x] a') (eb : b =ᶠ[𝓝 x] b') :
    ∀ᶠ t in 𝓝 x, ∀ j, primitive (k z) (D.density (A j)) (u t,b t) -
        primitive (k z) (D.density (A j)) (u t,a t) =
      primitive (k z) (D'.density (A' j)) (u' t,b' t) -
        primitive (k z) (D'.density (A' j)) (u' t,a' t) :=
  eventually_all.mpr fun j => primitive_face_germ (H.regular j) (H'.regular j)
    (hu.eventually (ball_mem_nhds p H.pos)) (hu'.eventually (ball_mem_nhds p' H'.pos))
    (mem_ball_self (lt_min H.pos H'.pos)) (D.density_face D' hf hf' hu hu' he (hA j))
    ha hb h₁ h₂ ea eb

end SectionConjecture.LogBound.PlaneAnchor.Arc.LocalDisc
