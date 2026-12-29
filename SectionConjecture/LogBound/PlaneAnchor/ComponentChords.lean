import SectionConjecture.LogBound.PlaneAnchor.RealizedLeg
import SectionConjecture.LogBound.PlaneAnchor.DiscLoop

/-!
# Transporting a closed component loop by chords

For trperiod, Lemma `lem:gen`, C2 of #2721.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {S G J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Node.Pencil S G} {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {p q y : S × G × ℂ} {w : S × G × ℂ → ℂ} {γ : I → ℂ × ℂ}

namespace Node.Chart.Cuts.Product

variable {E X O : Type} [TopologicalSpace X] [TopologicalSpace O]
    {C : E → Chart S G} {U K V : Set (S × G × ℂ)} {r : ℝ} {u v : E → ℂ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F C U K r u v}

/-- The exterior of the old component loop can transport its base point
independently of the prescribed analytic vertex. The same finite list of
chords reads it on every sufficiently close slice. -/
theorem component_rows (P : H.Product π j V O) (hj : IsOpenEmbedding j)
    (base : ∀ z, π (j z) = z.val.1) (δ : C(I, O)) {s₀ : ↥V}
    (central : ∀ t, P.AtPoint s₀ (δ t) (γ t))
    (D : Arc.Chain F.equation B w s₀.val q γ)
    {b b' : Fin (D.n+1) → S × G × ℂ → ℂ × ℂ} (hb : D.Vertices s₀.val b)
    (he : ∀ l : Fin D.n, ∀ j, let M := D.pair (D.centre l)
      M.left.value (b l.castSucc) (b l.succ) j s₀.val =
        M.right.value (b' l.castSucc) (b' l.succ) j q)
    (closed : δ 0 = δ 1) (vertex : b 0 = b (Fin.last D.n)) :
    ∀ᶠ s : ↥V in 𝓝 s₀, ∀ (T : Type) [TopologicalSpace T] (i : C(T, X)) (L : P.Slice s i)
      (τ : ℂ) (Y : SchFT ℂ) (X' Y' P' Q : Γ(Y.X, ⊤)) (A : J → Γ(Y.X, ⊤))
      (k : C(F.fibre s.val, Y.pt (Sp.pt (RingHom.id ℂ)))),
      AffineEvaluation (Y := Y) F s.val B k X' Y' P' Q A →
      ∀ f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T), (∀ z, f (k z) = L.affine z) →
      ∀ {x : T} (l : Path x x), (∀ t, L.old (δ t) = l t) →
        Clock.RealizesRow (Y := Y) X' Y' P' Q A f ((D.periodBlock hb he).forms s.val τ)
          (fun h => pathEval l h) := by
  obtain ⟨W, hW, g, hg⟩ := P.affine_motion hj base δ central
  let x : ↥W := ⟨s₀, mem_of_mem_nhds hW⟩
  have h₀ (t : I) : g (x,t) = γ t := (hg x t).unique (central t) hj.injective
  let u := fun s : ↥W => s.val.val
  have hu : Tendsto u (𝓝 x) (𝓝 s₀.val) :=
    (continuous_subtype_val.comp continuous_subtype_val).tendsto x
  have hf : ∀ᶠ s in 𝓝 x, ∀ t, F.equation (u s, g (s,t)) = 0 := by
    refine Eventually.of_forall fun s t => ?_
    obtain ⟨z, hz, _⟩ := hg s t
    rw [← hz]
    exact z.property
  have ends : ∀ᶠ s in 𝓝 x, g (s,0) = g (s,1) ∧ b 0 (u s) = b (Fin.last D.n) (u s) := by
    refine Eventually.of_forall fun s => ⟨?_, congrFun vertex (u s)⟩
    have h := hg s 0
    rw [closed] at h
    exact h.unique (hg s 1) hj.injective
  rw [← nhdsWithin_eq_nhds.mpr hW]
  refine (eventually_nhds_subtype_iff W x _).mp ?_
  filter_upwards [hu.eventually (D.eventually_inside hb),
    D.replace_loop hb hu g.continuous h₀ hf ends] with s inside repl
  obtain ⟨R, cancel⟩ := repl
  intro T _ i L τ Y X' Y' P' Q A k eval f inc y l same
  refine R.component_row (v' := b') hb he inside τ eval f l ?_ (congrFun vertex _) (cancel ℚ)
  intro t
  exact (inc _).trans (((hg s t).slice L (R.original t)).trans (same t))

end Node.Chart.Cuts.Product
end SectionConjecture.LogBound.PlaneAnchor
