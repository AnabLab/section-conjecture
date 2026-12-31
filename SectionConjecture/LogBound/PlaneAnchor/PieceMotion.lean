import SectionConjecture.LogBound.PlaneAnchor.CrossingComparison
import SectionConjecture.LogBound.PlaneAnchor.ExteriorFamily

/-!
# Transporting a measured piece

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Both types of
interval produce paths with the same prescribed moving endpoints.
Every regular fibre has its original clock reading, and a common
representative up to homotopy at each logarithmic lift. The central
comparison uses the corrections of one cochain on the whole curve.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open AlgebraicGeometry Filter Topology Set MvPolynomial
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {ι S G J : Type} [Fintype J] [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {P Q : MvPolynomial (Fin 2) ℂ} {a : ι → ℂ × ℂ}

/-- The affine path reads as the specified period block in any
affine realization and after projection to the chosen space. -/
def ReadsBlock (F : Pencil S G) (p : S) (B : J → (S × G × ℂ) × ℂ × ℂ → ℂ)
    (E : PeriodBlock J (0 : ℂ) id (0 : ℂ)) (t τ : ℂ) {x y : F.fibre (p,0,t)} (q : Path x y) : Prop :=
  ∀ (Y : SchFT ℂ) (X Y' P Q : Γ(Y.X, ⊤)) (A : J → Γ(Y.X, ⊤))
    (k : C(F.fibre (p,0,t), Y.pt (Sp.pt (RingHom.id ℂ)))),
    AffineEvaluation (Y := Y) F (p,0,t) B k X Y' P Q A →
    ∀ (Z : Type) [TopologicalSpace Z] (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), Z)),
      Nonempty (E.Leg (Y := Y) t τ X Y' P Q A f (k x) (k y)
        ((q.map k.continuous).map f.continuous))

namespace TraceCharts

/-- Keep both clocks. The first gives a continuous family at the node.
The second is fixed by time and sheet, even for different parameter paths. -/
structure Track (T : TraceCharts F p a B w P Q) (γ : I → ℂ × ℂ)
    (l r : Arc.Endpoint F p 0) (E : PeriodBlock J (0 : ℂ) id (0 : ℂ))
    (time logTime : I → ℂ) (raw : ℂ → ℂ → I → ℂ × ℂ) where
  path : ∀ i, Path (l.moving (p,0,time i)) (r.moving (p,0,time i))
  cont : Continuous (fun z : I × I => path z.1 z.2)
  fibre : ∀ i s, path i s ∈ F.fibre (p,0,time i)
  reads : ∀ i, time i ≠ 0 →
    ∃ (x y : F.fibre (p,0,time i)) (q : Path x y),
      ReadsBlock F p B E (time i) (logTime i) q ∧ (∀ s, (q s).val = path i s) ∧
      ∃ q₀ : Path x y, q.Homotopic q₀ ∧ ∀ s, (q₀ s).val = raw (time i) (logTime i) s
  compare : time 0 = 0 → ∀ {x y x' y' : F.fibre (p,0,0)} (q : Path x y) (u : Path x' y'),
    (∀ s, (q s).val = path 0 s) → (∀ s, (u s).val = γ s) →
    ∀ {c : (cochain ℚ (F.fibre (p,0,0))).E 1}, (cochain ℚ _).Cycle c →
    ∀ R : T.Primitives (ContinuousMap.id _) c,
      pathEval q c = pathEval u c + (R.correction (γ 1) - R.correction (γ 0))

variable {T : TraceCharts F p a B w P Q}
    {γ : I → ℂ × ℂ} {E : PeriodBlock J (0 : ℂ) id (0 : ℂ)}

set_option maxHeartbeats 400000 in
/-- A common range of times and one common raw path for both the
radial family and all turns at positive radii. -/
theorem Piece.track (he : ∀ s, F.central (p,γ s) = 0)
    (H : T.Piece γ (T.ends.vertex _ (he 0)) (T.ends.vertex _ (he 1)) E) :
    ∃ (U : Set ℂ) (raw : ℂ → ℂ → I → ℂ × ℂ), U ∈ 𝓝 (0 : ℂ) ∧
      ∀ {time logTime : I → ℂ}, CrossingChain.Parameters time logTime →
        (∀ i, time i ∈ U) →
        Nonempty (T.Track γ (T.ends.vertex _ (he 0)) (T.ends.vertex _ (he 1))
          E time logTime raw) := by
  rcases H with ⟨L, rfl⟩ | ⟨i, inside, left, right, crossing⟩
  · obtain ⟨U, hn, choose⟩ := L.motion
    refine ⟨U, fun t _ => L.raw t, hn, ?_⟩
    intro time logTime h ht
    obtain ⟨M⟩ := choose h.cont ht
    refine ⟨⟨M.path, M.cont, ?_, ?_, ?_⟩⟩
    · intro i s
      obtain ⟨x, y, q, _, eq⟩ := M.reads i
      rw [← eq]
      exact (q s).property
    · intro i _
      obtain ⟨x, y, q, read, eq⟩ := M.reads i
      exact ⟨x, y, q, read.leg (logTime i), eq, q, Path.Homotopic.refl _,
        fun s => (eq s).trans (M.track i s)⟩
    · intro h₀ x y x' y' q u eq hu c hc R
      have same (s : I) : (q s).val = L.raw 0 s := by
        rw [eq, M.track, h₀]
      obtain ⟨start, stop⟩ := R.exterior L
      rw [start, stop, sub_self, add_zero]
      exact L.central_reading q u same hu hc
  · obtain ⟨U, raw, hn, choose⟩ := crossing.motion (T.site i).localData.box
    refine ⟨U, raw, hn, ?_⟩
    intro time logTime h ht
    obtain ⟨M⟩ := choose h ht
    refine ⟨⟨(fun j => (M.path j).cast (congrFun left _) (congrFun right _)), M.cont,
      fun j s => (M.patch j s).1, ?_, ?_⟩⟩
    · intro j ne
      obtain ⟨x, y, q, read, eq, q₀, hom, same⟩ := M.reads j ne
      exact ⟨x, y, q, read.leg, eq, q₀, hom, same⟩
    · intro h₀ x y x' y' q u eq hu c _ R
      exact R.central_reading i inside h₀ M q u eq hu

end TraceCharts
end SectionConjecture.LogBound.PlaneAnchor.Node
