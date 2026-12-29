import SectionConjecture.LogBound.PlaneAnchor.ExteriorRows
import SectionConjecture.LogBound.PlaneAnchor.NeckBlocks
import SectionConjecture.LogBound.PlaneAnchor.RealizedLeg

/-!
# One neighbourhood for all exterior paths

For trperiod, Lemma `lem:gen`, C2.12–15. The component comparisons are
on closed loops. Each other comparison is on an oriented leg with its
two marked ends. There is a unique line leg when the graph row has one,
so only finitely many windows have to be intersected.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open AlgebraicGeometry Filter Topology NeckBlocks Smoothing.Necks
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {S G E B X O : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    {F : Pencil S G} {C : Option E → Chart S G} {U K V : Set (S × G × ℂ)}
    {r : ℝ} {u v : Option E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)}
    {H : Cuts F C U K r u v} (P : H.Product π j V O)
    {p : S} {g : G} (N : (E ⊕ B ⊕ E) → (S × G × ℂ) × ℂ × ℂ → ℂ)
    (D : ArcBlock E B p g) (s : ↥V) (δ : C(I, O))

/-- The component test before choosing the moving base point or the affine model. -/
def ClosedTest : Prop :=
  ∀ (T : Type) [TopologicalSpace T] (i : C(T, X)) (L : P.Slice s i)
    (τ : ℂ) (Y : SchFT ℂ) (x y a b : Γ(Y.X, ⊤)) (A : E ⊕ B ⊕ E → Γ(Y.X, ⊤))
    (k : C(F.fibre s.val, Y.pt (Sp.pt (RingHom.id ℂ)))),
    AffineEvaluation (Y := Y) F s.val N k x y a b A →
    ∀ f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T), (∀ z, f (k z) = L.affine z) →
    ∀ {z : T} (l : Path z z), (∀ t, L.old (δ t) = l t) →
      Clock.RealizesRow (Y := Y) x y a b A f (D.forms s.val τ) (fun h => pathEval l h)

/-- The open test refers to the two points on the affine fibre. -/
def LegTest : Prop :=
  ∀ (T : Type) [TopologicalSpace T] (i : C(T, X)) (L : P.Slice s i)
    (τ : ℂ) (Y : SchFT ℂ) (x y a b : Γ(Y.X, ⊤)) (A : E ⊕ B ⊕ E → Γ(Y.X, ⊤))
    (k : C(F.fibre s.val, Y.pt (Sp.pt (RingHom.id ℂ)))),
    AffineEvaluation (Y := Y) F s.val N k x y a b A →
    ∀ f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T), (∀ z, f (k z) = L.affine z) →
    ∀ (α β : F.fibre s.val) {z z' : T} (l : Path z z'),
      z = L.affine α → z' = L.affine β → (∀ t, L.old (δ t) = l t) →
      Nonempty (D.Leg (Y := Y) s.val τ x y a b A f (k α) (k β) l)

variable {N} {T₀ OC OJ : Type} [TopologicalSpace T₀] [TopologicalSpace OC]
    [TopologicalSpace OJ] [TopologicalSpace (Option E)] {join : E → Prop}
    {near : C(O, T₀)} {neck : C(Option E × I × Circle, T₀)}
    {a : C(OC, O)} {b : C(OJ, O)} {t : I} {o : T₀}
    (L₀ : Loops B near neck t a b join o)
    (A : CycleBlocks B join (p, g, (0 : ℂ)) (fun y => y.2.2) (p, (0 : G), (0 : ℂ)))

/-- All three tests are on the arcs of the same initially chosen loops. -/
theorem exterior_tests [Finite E] [Finite B] {s₀ : ↥V}
    (hc : ∀ j, ∀ᶠ s in 𝓝 s₀, P.ClosedTest N (A.component j) s (a.comp (L₀.arc j).toContinuousMap))
    (hr : ∀ j, ∀ᶠ s in 𝓝 s₀,
      P.LegTest N (A.curve j) s (a.comp (L₀.legs j).exteriorArcs.1))
    (hl : ∀ j h δ, (L₀.legs j).exteriorArcs.2 = some δ →
      ∀ᶠ s in 𝓝 s₀, P.LegTest N (A.line j h) s (b.comp δ)) :
    ∀ᶠ s in 𝓝 s₀, ∀ (T : Type) [TopologicalSpace T] (i : C(T, X)) (L : P.Slice s i)
      (τ : ℂ) (Y : SchFT ℂ) (x y u v : Γ(Y.X, ⊤)) (M : E ⊕ B ⊕ E → Γ(Y.X, ⊤))
      (k : C(F.fibre s.val, Y.pt (Sp.pt (RingHom.id ℂ)))),
      AffineEvaluation (Y := Y) F s.val N k x y u v M →
      ∀ f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T), (∀ z, f (k z) = L.affine z) →
        A.ExteriorRows (Y := Y) L₀ s.val τ x y u v M k f L.old := by
  have lines : ∀ j, ∀ᶠ s in 𝓝 s₀, ∀ h δ, (L₀.legs j).exteriorArcs.2 = some δ →
      P.LegTest N (A.line j h) s (b.comp δ) := by
    intro j
    by_cases hj : join j
    · cases he : (L₀.legs j).exteriorArcs.2 with
      | none => exact Eventually.of_forall fun _ _ _ h => by cases h
      | some δ =>
        filter_upwards [hl j hj δ he] with s hs
        rintro h _ e
        cases e
        exact hs
    · exact Eventually.of_forall fun _ h => (hj h).elim
  filter_upwards [eventually_all.mpr hc, eventually_all.mpr hr, eventually_all.mpr lines]
    with s comp curve line
  intro T _ i L τ Y x y u v M k ev f inc
  refine ⟨fun j => comp j T i L τ Y x y u v M k ev f inc, ?_, ?_⟩
  · intro j l r z z' γ h h' eq
    exact curve j T i L τ Y x y u v M k ev f inc l r γ (h.trans (inc l)) (h'.trans (inc r)) eq
  · intro j hj δ he l r z z' γ h h' eq
    exact line j hj δ he T i L τ Y x y u v M k ev f inc l r γ
      (h.trans (inc l)) (h'.trans (inc r)) eq

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
