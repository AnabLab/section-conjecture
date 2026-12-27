import SectionConjecture.LogBound.PlaneAnchor.DiscReplacement
import SectionConjecture.LogBound.PlaneAnchor.LiftChain
import SectionConjecture.LogBound.PlaneAnchor.NeckPieces

/-!
# The clock of a transported exterior arc

Use the subdivision and the vertices of the primitive calculation for the
actual affine representative. Each chord is read in its own regular disc.
After projection to the complete fibre the chord sum measures the original
path, provided its endpoints are the prescribed sections.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Filter Topology Set
open scoped unitInterval

variable {J : Type}

namespace Chain

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {F : B × ℂ × ℂ → ℂ} {p q : B} {A : J → B × ℂ × ℂ → ℂ} {w : B → ℂ}
    {γ : I → ℂ × ℂ} (H : Chain F A w p q γ)

/-- Use exactly the same cuts and projections on the reference side. -/
def swap : Chain F A w q p γ where
  pair t := ⟨(H.pair t).proj, (H.pair t).right, (H.pair t).left⟩
  n := H.n
  cut := H.cut
  centre := H.centre
  start := H.start
  finish := H.finish
  mono := H.mono
  inside j t ht := ⟨(H.inside j t ht).2, (H.inside j t ht).1⟩

theorem swap_first (a b : B → ℂ × ℂ) : H.swap.first a b = H.second a b := rfl

/-- Each segment must remain inside the domain on which its disc is regular. -/
def Inside (s : B) (b : Fin (H.n+1) → ℂ × ℂ) : Prop :=
  ∀ i : Fin H.n, let W := (H.pair (H.centre i)).left.window
    s ∈ W.U ∧ b i.castSucc ∈ W.domain ∧ b i.succ ∈ W.domain

variable {v : Fin (H.n+1) → B → ℂ × ℂ}

theorem eventually_inside (hv : H.Vertices p v) :
    ∀ᶠ s in 𝓝 p, H.Inside s (fun i => v i s) := by
  refine eventually_all.mpr fun i => ?_
  let W := (H.pair (H.centre i)).left.window
  exact (show ∀ᶠ s in 𝓝 p, s ∈ W.U from W.base.mem_nhds W.initial).and
    (((hv.analytic i.castSucc).continuousAt.eventually
      (W.isOpen.eventually_mem (by rw [hv.initial]; exact (H.left i).1))).and
    ((hv.analytic i.succ).continuousAt.eventually
      (W.isOpen.eventually_mem (by rw [hv.initial]; exact (H.right i).1))))

/-- Use a motion in the affine chart on any neighbourhood of the central
parameter. The motion need only be continuous. -/
theorem fixed_replacement {T : Type} [TopologicalSpace T] {x : T} {u : T → B}
    {g : T × I → ℂ × ℂ} (hv : H.Vertices p v)
    (hu : Tendsto u (𝓝 x) (𝓝 p)) (hg : Continuous g) (h₀ : ∀ t, g (x,t) = γ t)
    (hf : ∀ᶠ s in 𝓝 x, ∀ t, F (u s,g (s,t)) = 0)
    (ends : ∀ᶠ s in 𝓝 x, g (s,0) = v 0 (u s) ∧ g (s,1) = v (Fin.last H.n) (u s)) :
    ∀ᶠ s in 𝓝 x, H.Inside (u s) (fun i => v i (u s)) ∧
      Nonempty (H.Replacement (u s) (fun t => g (s,t)) (fun i => v i (u s))) ∧
      g (s,0) = v 0 (u s) ∧ g (s,1) = v (Fin.last H.n) (u s) :=
  (hu.eventually (H.eventually_inside hv)).and ((H.replace hv hu hg h₀ hf).and ends)

end Chain

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Node.Pencil S G} {p q s : S × G × ℂ}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : S × G × ℂ → ℂ}
    {Y : SchFT ℂ} {X Y' P Q : Γ(Y.X, ⊤)} {A : J → Γ(Y.X, ⊤)}
    {k : C(F.fibre s, Y.pt (Sp.pt (RingHom.id ℂ)))}
    (D : Node.AffineEvaluation (Y := Y) F s B k X Y' P Q A)

include D in
/-- The differential test uses the projected chord speed, including at
points where a standard coordinate projection is ramified. -/
theorem Chart.segment_piece {z : ℂ × ℂ} {l : ℂ × ℂ →L[ℂ] ℂ}
    (M : Chart F.equation B w p z l) (a b : S × G × ℂ → ℂ × ℂ)
    (hs : s ∈ M.window.U) (ha : a s ∈ M.window.domain) (hb : b s ∈ M.window.domain)
    {x y : F.fibre s} (r : Path x y)
    (eq : ∀ t, (r t).val = M.segment s (a s) (b s) t) (τ : ℂ) :
    let xy := fun t => M.disc.xy (s, segmentCoord (l (a s)) (l (b s)) t)
    AnalyticOnNhd ℝ xy (Icc 0 1) ∧
      ∀ j, Clock.Reads (Y := Y) X Y' P Q (A j) (fun t => k (r t)) xy
        (M.integrand a b j s τ) := by
  have reg (t : I) := M.window.regular s hs _ (segmentCoord_mem ha.2 hb.2 t.property)
  refine ⟨fun t ht => Clock.chord (a := l (a s)) (d := l (b s)) (reg ⟨t, ht⟩).disc, ?_⟩
  intro j g L U t v ρ ht hρ he cx cy
  let t' : I := ⟨ρ t, ht⟩
  have hp := D.first (r t')
  have hq := D.second (r t')
  have hd := D.numerator (r t') j
  change g (L + (U - L) * t) = k (r t') at he
  rw [eq t', ← he] at hp hq hd
  exact (reg t').chartDensity_arc (Y := Y) (A := B j) (g := g) (a := L) (b := U)
    (γ := segmentCoord (l (a s)) (l (b s))) X Y' P Q (A j) D.cop hρ
    (segmentCoord_deriv _ _ _) cx cy hp hq hd

namespace Chain

variable {γ : I → ℂ × ℂ} {H : Chain F.equation B w p q γ}
    {v : Fin (H.n+1) → S × G × ℂ → ℂ × ℂ} {e : I → ℂ × ℂ}
    (R : H.Replacement s e (fun i => v i s))

/-- The exact integrands whose expansions are given by Chain.readings. -/
def forms (H : Chain F.equation B w p q γ)
    (v : Fin (H.n+1) → S × G × ℂ → ℂ × ℂ) (s : S × G × ℂ) (τ : ℂ)
    (j : J) (i : Fin H.n) : ℝ → ℂ :=
  (H.pair (H.centre i)).left.integrand (v i.castSucc) (v i.succ) j s τ

/-- Use the same affine evaluation as on the necks. The vertices and
orientation of each edge are retained literally. -/
def Replacement.clock (inside : H.Inside s (fun i => v i s)) (τ : ℂ) :
    Clock.Chain (Y := Y) X Y' P Q A (H.forms v s τ) :=
  let xy := fun (i : Fin H.n) (t : ℝ) =>
    let M := H.pair (H.centre i)
    M.left.disc.xy (s, segmentCoord (M.proj (v i.castSucc s)) (M.proj (v i.succ s)) t)
  let piece := fun (i : Fin H.n) => (H.pair (H.centre i)).left.segment_piece D (v i.castSucc) (v i.succ)
    (inside i).1 (inside i).2.1 (inside i).2.2 (R.chord i) (R.formula i) τ
  Clock.Chain.ofLocus (Y := Y) (Z := F.fibre s) k D.coords R.vertex R.chord xy R.formula
    (fun i => (piece i).1) (fun j i => (piece i).2 j)

/-- This identifies an endpoint with the affine lift of a prescribed seam point. -/
theorem Replacement.clock_vertex (inside : H.Inside s (fun i => v i s)) (τ : ℂ)
    (i : Fin (H.n+1)) (z : F.fibre s) (hz : v i s = z.val) :
    (R.clock (v := v) D inside τ).vertex i = k z :=
  congrArg k (Subtype.ext ((R.chosen i).trans hz))

variable {T L : Type} [TopologicalSpace T] [AddCommGroup L]
    (inside : H.Inside s (fun i => v i s)) (τ : ℂ)
    (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)) {x y : T} (path : Path x y)
    (hp : ∀ t, f (k (R.old t)) = path t) {c : (cochain L T).E 1}

include hp in
/-- Read the original path on the complete fibre whenever the two connectors
cancel on cycles. This also applies to a closed loop with moving base point. -/
theorem Replacement.reading_of_sum (hc : (cochain L T).Cycle c)
    (sum : ∀ d : (cochain L (F.fibre s)).E 1, (cochain L _).Cycle d →
      ∑ i, pathEval (R.chord i) d = pathEval R.old d) :
    (R.clock (v := v) D inside τ).reading f c = pathEval path c := by
  refine (sum _ (hc.map (Betti.pull L (f.comp k)))).trans ?_
  exact DFunLike.congr_fun (pathEval_congr (p := R.old.map (f.comp k).continuous)
    (q := path) hp) c

include hp in
/-- Both connectors are constant for a graph return with prescribed seams. -/
theorem Replacement.reading_clock (hc : (cochain L T).Cycle c)
    (h₀ : e 0 = v 0 s) (h₁ : e 1 = v (Fin.last H.n) s) :
    (R.clock (v := v) D inside τ).reading f c = pathEval path c :=
  R.reading_of_sum (v := v) D inside τ f path hp hc fun _ hd => R.sum_fixed hd h₀ h₁

end Chain
end SectionConjecture.LogBound.PlaneAnchor.Arc
