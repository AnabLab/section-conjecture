import SectionConjecture.LogBound.PlaneAnchor.ExteriorChords
import SectionConjecture.LogBound.PlaneAnchor.PeriodLegs

/-!
# Exterior legs on the chosen sheet of a smooth plane fibre

The two primitive computations and the affine clock use the same discs
and ordered vertices. For a graph return the inclusion of the plane locus
identifies both endpoints with the appropriate neck endpoints. For a
component loop only the new analytic vertices need to close up.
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

namespace Arc.Chain

variable {H : Chain F.equation B w p q γ}
    {v v' : Fin (H.n+1) → S × G × ℂ → ℂ × ℂ} (hv : H.Vertices p v)
    (he : ∀ i : Fin H.n, ∀ j, let D := H.pair (H.centre i)
      D.left.value (v i.castSucc) (v i.succ) j p =
        D.right.value (v' i.castSucc) (v' i.succ) j q)

/-- The reference entry is the sum of the oriented primitive differences
at the original cuts of the central path. -/
theorem periodBlock_primitive (hv' : H.Vertices q v') (j : J) :
    (H.periodBlock hv he).total j q = ∑ i : Fin H.n,
      let D := H.pair (H.centre i)
      let P := primitive (D.proj (γ (H.centre i))) (D.right.disc.density (B j))
      P (q, D.proj (γ (H.cut i.succ))) - P (q, D.proj (γ (H.cut i.castSucc))) := by
  change (∑ i : Fin H.n, (H.pair (H.centre i)).right.value (v' i.castSucc) (v' i.succ) j q) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Chart.value, hv'.initial, hv'.initial]

variable {Y : SchFT ℂ} {T : Type} [TopologicalSpace T]
    {X Y' P Q : Γ(Y.X, ⊤)} {A : J → Γ(Y.X, ⊤)}
    {k : C(F.fibre y, Y.pt (Sp.pt (RingHom.id ℂ)))}
    {e : I → ℂ × ℂ} (R : H.Replacement y e (fun i => v i y))
    (inside : H.Inside y (fun i => v i y)) (τ : ℂ)
    (D : Node.AffineEvaluation (Y := Y) F y B k X Y' P Q A)
    (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)) {s t : T}

/-- One replacement for all marked cocycles. The clock has exactly the family
of integrands used to define the period block, for every logarithmic lift. -/
def Replacement.periodLeg (l : Path s t) (hl : ∀ t, f (k (R.old t)) = l t)
    (a b : F.fibre y) (ha : v 0 y = a.val) (hb : v (Fin.last H.n) y = b.val)
    (cancel : ∀ d : (cochain ℚ (F.fibre y)).E 1, (cochain ℚ _).Cycle d →
      ∑ i, pathEval (R.chord i) d = pathEval R.old d) :
    (H.periodBlock hv he).Leg (Y := Y) y τ X Y' P Q A f (k a) (k b) l where
  chain := R.clock (v := v) D inside τ
  start := R.clock_vertex (v := v) D inside τ 0 a ha
  stop := R.clock_vertex (v := v) D inside τ (Fin.last H.n) b hb
  read _ hc := R.reading_of_sum (v := v) D inside τ f l hl hc cancel

include inside D in
/-- The moving base point of the old loop can differ from the new vertex.
Use cancellation on the affine fibre before evaluating on the completion. -/
theorem Replacement.component_row (l : Path s s) (hl : ∀ t, f (k (R.old t)) = l t)
    (closed : v 0 y = v (Fin.last H.n) y)
    (cancel : ∀ d : (cochain ℚ (F.fibre y)).E 1, (cochain ℚ _).Cycle d →
      ∑ i, pathEval (R.chord i) d = pathEval R.old d) :
    Clock.RealizesRow (Y := Y) X Y' P Q A f ((H.periodBlock hv he).forms y τ)
      (fun h => pathEval l h) := by
  let a := R.vertex 0
  have ha : v 0 y = a.val := (R.chosen 0).symm
  let L := R.periodLeg (v' := v') hv he inside τ D f l hl a a ha (closed.symm.trans ha) cancel
  exact L.component (H.periodBlock_pos hv he) rfl

end Arc.Chain

namespace Node.Chart.Cuts.Product

variable {E X O : Type} [TopologicalSpace X] [TopologicalSpace O]
    {C : E → Chart S G} {U K V : Set (S × G × ℂ)} {r : ℝ} {u v : E → ℂ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F C U K r u v}
    {P : H.Product π j V O} {s : ↥V}

/-- Recover the prescribed affine endpoints from the complete-fibre path.
Here a and b can be the literal endpoints of any of the chosen cylinders. -/
def Slice.seam_leg {T : Type} [TopologicalSpace T] {i : C(T, X)} (L : P.Slice s i)
    {D : Arc.Chain F.equation B w p q γ}
    {b b' : Fin (D.n+1) → S × G × ℂ → ℂ × ℂ} (hb : D.Vertices p b)
    (he : ∀ l : Fin D.n, ∀ j, let M := D.pair (D.centre l)
      M.left.value (b l.castSucc) (b l.succ) j p =
        M.right.value (b' l.castSucc) (b' l.succ) j q)
    {e : I → ℂ × ℂ} (R : D.Replacement s.val e (fun l => b l s.val))
    (inside : D.Inside s.val (fun l => b l s.val))
    (h₀ : e 0 = b 0 s.val) (h₁ : e 1 = b (Fin.last D.n) s.val)
    (τ : ℂ) {Y : SchFT ℂ} {X' Y' P' Q : Γ(Y.X, ⊤)} {A : J → Γ(Y.X, ⊤)}
    {k : C(F.fibre s.val, Y.pt (Sp.pt (RingHom.id ℂ)))}
    (eval : AffineEvaluation (Y := Y) F s.val B k X' Y' P' Q A)
    (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)) (inc : ∀ z, f (k z) = L.affine z)
    (a d : F.fibre s.val) {x y : T} (l : Path x y)
    (start : x = L.affine a) (stop : y = L.affine d)
    (old : ∀ t, L.affine (R.old t) = l t) :
    (D.periodBlock hb he).Leg (Y := Y) s.val τ X' Y' P' Q A f (k a) (k d) l := by
  have ha : R.old 0 = a := L.aff_inj ((old 0).trans (l.source.trans start))
  have hd : R.old 1 = d := L.aff_inj ((old 1).trans (l.target.trans stop))
  exact R.periodLeg (v' := b') hb he inside τ eval f l (fun t => (inc _).trans (old t)) a d
    (h₀.symm.trans ((R.original 0).symm.trans (congrArg Subtype.val ha)))
    (h₁.symm.trans ((R.original 1).symm.trans (congrArg Subtype.val hd)))
    (fun _ hc => R.sum_fixed hc h₀ h₁)

/-- The neighbourhood is chosen before the fibre model, the lift and the
two incident cylinders. Only the original marked exterior arc is fixed. -/
theorem seam_legs (P : H.Product π j V O) (hj : IsOpenEmbedding j)
    (base : ∀ z, π (j z) = z.val.1) (δ : C(I, O)) {s₀ : ↥V}
    (central : ∀ t, P.AtPoint s₀ (δ t) (γ t))
    (D : Arc.Chain F.equation B w s₀.val q γ)
    {b b' : Fin (D.n+1) → S × G × ℂ → ℂ × ℂ} (hb : D.Vertices s₀.val b)
    (he : ∀ l : Fin D.n, ∀ j, let M := D.pair (D.centre l)
      M.left.value (b l.castSucc) (b l.succ) j s₀.val =
        M.right.value (b' l.castSucc) (b' l.succ) j q)
    (ends : ∀ᶠ s : ↥V in 𝓝 s₀, P.AtPoint s (δ 0) (b 0 s.val) ∧
      P.AtPoint s (δ 1) (b (Fin.last D.n) s.val)) :
    ∀ᶠ s : ↥V in 𝓝 s₀, ∀ (T : Type) [TopologicalSpace T] (i : C(T, X)) (L : P.Slice s i)
      (τ : ℂ) (Y : SchFT ℂ) (X' Y' P' Q : Γ(Y.X, ⊤)) (A : J → Γ(Y.X, ⊤))
      (k : C(F.fibre s.val, Y.pt (Sp.pt (RingHom.id ℂ)))),
      AffineEvaluation (Y := Y) F s.val B k X' Y' P' Q A →
      ∀ f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T), (∀ z, f (k z) = L.affine z) →
      ∀ (a d : F.fibre s.val) {x y : T} (l : Path x y),
        x = L.affine a → y = L.affine d → (∀ t, L.old (δ t) = l t) →
        Nonempty ((D.periodBlock hb he).Leg (Y := Y) s.val τ X' Y' P' Q A f (k a) (k d) l) := by
  filter_upwards [P.chords hj base δ central D hb ends] with s h
  obtain ⟨inside, e, R, h₀, h₁, old⟩ := h
  intro T _ i L τ Y X' Y' P' Q A k eval f inc a d x y l start stop same
  exact ⟨L.seam_leg (b' := b') hb he R inside h₀ h₁ τ eval f inc a d l start stop
    (fun t => (old T i L t).trans (same t))⟩

end Node.Chart.Cuts.Product
end SectionConjecture.LogBound.PlaneAnchor
