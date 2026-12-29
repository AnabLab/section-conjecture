import SectionConjecture.LogBound.PlaneAnchor.DiscPair
import SectionConjecture.LogBound.PlaneAnchor.DiscSubdivision

/-!
# One common subdivision of a regular arc

First choose paired discs at all points of the reference arc. The cover by
their common domains yields a finite subdivision valid on both sides. Every
continuous motion of the arc stays subordinate near the reference parameter.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Set Filter Topology
open scoped unitInterval

variable {B J : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {F : B × ℂ × ℂ → ℂ} {p q : B} {A : J → B × ℂ × ℂ → ℂ} {w : B → ℂ}
  {γ : I → ℂ × ℂ}

/-- The common discs and cuts. Each cut point has a chart of its own in
addition to its membership in the incident discs. -/
structure Chain (F : B × ℂ × ℂ → ℂ) (A : J → B × ℂ × ℂ → ℂ) (w : B → ℂ)
    (p q : B) (γ : I → ℂ × ℂ) where
  pair : ∀ t, Pair F A w p q (γ t)
  n : ℕ
  cut : Fin (n+1) → I
  centre : Fin n → I
  start : cut 0 = 0
  finish : cut (Fin.last n) = 1
  mono : Monotone cut
  inside : ∀ j : Fin n, ∀ t ∈ Icc (cut j.castSucc) (cut j.succ),
    γ t ∈ (pair (centre j)).domain

/-- The only pointwise inputs are the regular plane tests on the reference arc. -/
theorem chain [FiniteDimensional ℂ B] [Finite J] (w : B → ℂ) (hγ : Continuous γ)
    (h : ∀ t, SmoothAt F A p (γ t)) (h' : ∀ t, SmoothAt F A q (γ t)) :
    Nonempty (Chain F A w p q γ) := by
  let D := fun t => Classical.choice ((h t).pair (h' t) w)
  obtain ⟨n,cut,centre,h₀,h₁,hm,hc⟩ := disc_subdivision () (fun t => γ t.2)
    (hγ.comp continuous_snd) (fun t => (D t).domain) (fun t => (D t).isOpen) (fun t => (D t).mem)
  exact ⟨D,n,cut,centre,h₀,h₁,hm,hc.self_of_nhds⟩

namespace Chain

variable (H : Chain F A w p q γ)

theorem distinct : (0 : Fin (H.n+1)) ≠ Fin.last H.n := by
  intro he
  have h := H.start
  rw [he, H.finish] at h
  exact one_ne_zero h

theorem left (j : Fin H.n) : γ (H.cut j.castSucc) ∈ (H.pair (H.centre j)).domain :=
  H.inside j _ ⟨le_rfl, H.mono (Fin.castSucc_le_succ j)⟩

theorem right (j : Fin H.n) : γ (H.cut j.succ) ∈ (H.pair (H.centre j)).domain :=
  H.inside j _ ⟨H.mono (Fin.castSucc_le_succ j), le_rfl⟩

/-- The same subdivision works on the transported paths. There is no
differentiability requirement on the exterior trivialization. -/
theorem retains {X : Type} [TopologicalSpace X] {i : X} {g : X × I → ℂ × ℂ}
    (hg : Continuous g) (h : ∀ t, g (i,t) = γ t) :
    ∀ᶠ s in 𝓝 i, ∀ j : Fin H.n, ∀ t ∈ Icc (H.cut j.castSucc) (H.cut j.succ),
      g (s,t) ∈ (H.pair (H.centre j)).domain := by
  refine eventually_all.mpr fun j => isCompact_Icc.eventually_forall_of_forall_eventually ?_
  intro t ht
  exact (hg.tendsto (i, t)).eventually
    ((H.pair (H.centre j)).isOpen.eventually_mem (by rw [h]; exact H.inside j t ht))

/-- Specify the actual seam endpoints. At intermediate vertices use any
continuations of the fixed subdivision points. -/
def vertices (a b : B → ℂ × ℂ) (v : I → B → ℂ × ℂ) (i : Fin (H.n+1)) : B → ℂ × ℂ :=
  if i = 0 then a else if i = Fin.last H.n then b else v (H.cut i)

theorem vertices_start (a b : B → ℂ × ℂ) (v : I → B → ℂ × ℂ) :
    H.vertices a b v 0 = a := by simp [vertices]

theorem vertices_finish (a b : B → ℂ × ℂ) (v : I → B → ℂ × ℂ) :
    H.vertices a b v (Fin.last H.n) = b := by simp [vertices, H.distinct.symm]

/-- A choice of analytic vertex sections near one parameter. -/
structure Vertices (y : B) (v : Fin (H.n+1) → B → ℂ × ℂ) : Prop where
  analytic : ∀ i, AnalyticAt ℂ (v i) y
  initial : ∀ i, v i y = γ (H.cut i)
  fibre : ∀ᶠ s in 𝓝 y, ∀ i, F (s,v i s) = 0

theorem vertices_of {y : B} {a b : B → ℂ × ℂ}
    (ha : AnalyticAt ℂ a y) (hb : AnalyticAt ℂ b y) (ha₀ : a y = γ 0) (hb₀ : b y = γ 1)
    (he : ∀ᶠ s in 𝓝 y, F (s,a s) = 0 ∧ F (s,b s) = 0)
    (v : I → B → ℂ × ℂ) (hv : ∀ t, AnalyticAt ℂ (v t) y) (hv₀ : ∀ t, v t y = γ t)
    (hf : ∀ t, ∀ᶠ s in 𝓝 y, F (s,v t s) = 0) : H.Vertices y (H.vertices a b v) := by
  constructor
  · intro i
    unfold vertices
    split_ifs
    · exact ha
    · exact hb
    · exact hv _
  · intro i
    unfold vertices
    split
    · subst i; rw [ha₀, H.start]
    · split
      · subst i; rw [hb₀, H.finish]
      · exact hv₀ _
  · refine eventually_all.mpr fun i => ?_
    unfold vertices
    split_ifs
    · exact he.mono fun _ h => h.1
    · exact he.mono fun _ h => h.2
    · exact hf _

end Chain

end SectionConjecture.LogBound.PlaneAnchor.Arc
