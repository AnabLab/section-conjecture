import SectionConjecture.LogBound.PlaneAnchor.ClosedReading
import SectionConjecture.LogBound.PlaneAnchor.ReadBlock
import SectionConjecture.LogBound.PlaneAnchor.PlaneTrack

/-!
# Marked readings of a closed track

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Place both ends
of the affine turn on the complete fibres at the supplied marks.
The lifted square in the total space restricts to those very loops.
The positive radial track is identified by its projective coordinates
and the mark it covers.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily

open AlgebraicGeometry MvPolynomial PlaneTest Filter Topology Node
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open scoped unitInterval

variable [Current] {J : Hall} {d : ℕ} {ι K : Type} [Finite ι] [CommRing K]
    {Z : SchFT J.A} {p : K →+* J.A} {a : Terms d → K}
    {z : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q)

local instance : IsNoetherianRing L.P.star.U.H.A :=
  Algebra.FiniteType.isNoetherianRing L.P.star.U.H.E L.P.star.U.H.A

variable (hd : 3 ≤ d) {n : Type} [Fintype n] [DecidableEq n]
    (m : Marking L.P.star.U.H n (Cell.single (model L.coeffsAt).sft) 1)
    (lat : m.Lattice) (u : L.Adjoints hd m)
    {S G α : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Node.Pencil S G} {p₀ : S} {B : n → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {o : α → ℂ × ℂ} {v : n → ℂ} {P Q : MvPolynomial (Fin 2) ℂ}
    {T : TraceCharts F p₀ o B v P Q}
    {D : PeriodBlock n (0 : ℂ) id (0 : ℂ)} {l : Arc.Endpoint F p₀ 0}
    {g : I → ℂ × ℂ} {raw : ℂ → ℂ → I → ℂ × ℂ}

local notation "Y₀" => (model L.coeffsAt)
local notation "M₀" => (L.measured hd m lat u)

/-- One comparison of the analytic and algebraic coordinates for all
marks over a given time. No continuation of individual loops is assumed. -/
structure FibreTest (L : PencilFamily z b q) (hd : 3 ≤ d)
    (m : Marking L.P.star.U.H n (Cell.single (model L.coeffsAt).sft) 1)
    (u : L.Adjoints hd m) (F : Node.Pencil S G) (p₀ : S)
    (B : n → (S × G × ℂ) × ℂ × ℂ → ℂ) (t : ℂ) (s : L.P.star.U.H.Mark) : Prop where
  equation : ∀ z : ℂ × ℂ, F.equation ((p₀,0,t), z) =
    eval₂ (L.P.star.U.H.eval s) ![z.1, z.2] (affineEquation L.coeffsAt)
  numerator : ∀ j (z : ℂ × ℂ), B j ((p₀,0,t), z) =
    eval₂ (L.P.star.U.H.eval s) ![z.1, z.2]
      (MvPolynomial.map L.P.star.loc.ψ (L.numerator hd m u j))
  regular : ∀ z : F.fibre (p₀,0,t), DifferentiableAt ℂ F.equation ((p₀,0,t), z.val)

variable {mark : I → L.P.star.U.H.Mark} {time logTime : I → ℂ}
    {allowed : ∀ i, ∀ t : L.P.star.U.H.Mark, Path (mark i) t → Prop}

set_option maxHeartbeats 400000 in
/-- The end readings on the complete fibres come from the same affine
turn. A different radial clock is compared at the initial sheet. -/
theorem paired_track {ε i : I} (pos : 0 < D.size)
    (R : T.Track g l l D (fun s => time (ε * s)) (fun s => logTime (ε * s)) raw)
    (ne : time (ε * i) ≠ 0)
    (K : T.Track g l l D (turnParameter (time (ε * i)))
      (fun j : I => logTime (ε * i) + (j : ℂ)) raw)
    (start : L.FibreTest hd m u F p₀ B (time (ε * i)) (mark (ε * i)))
    (turn : ∀ t, ∀ γ : Path (mark (ε * i)) t, allowed (ε * i) t γ → ∀ j,
      L.FibreTest hd m u F p₀ B (turnParameter (time (ε * i)) j) (γ j))
    (δ : I → (Y₀).X.pt ℂ)
    (unique : ∀ j (y : (Y₀).sft.pt (Sp.pt (L.P.star.U.H.eval (mark (ε * i))))),
      PSpace.Rep ((Y₀).incl y) ![(R.path i j).2, 1, (R.path i j).1] → y.val = δ j) :
    (M₀).PairedTrace mark D time logTime allowed (ε * i) δ := by
  obtain ⟨x, r, y, f, z, e, hr, hf, he, first, last, same⟩ := R.on_turn i ne K
  obtain ⟨k, rep, read⟩ := L.reads_block hd m lat u (mark (ε * i))
    start.equation start.numerator start.regular
  refine ⟨_, r.map k.continuous, _, f.map k.continuous, ?_, same _ k, read D _ f pos first, ?_⟩
  · intro j
    apply unique j (k (r j))
    rw [← hr]
    exact rep _
  · intro t γ allowed
    have along := turn t γ allowed
    have final := along 1
    rw [turnParameter_one, Path.target] at final
    obtain ⟨k', rep', read'⟩ := L.reads_block hd m lat u t
      final.equation final.numerator final.regular
    refine ⟨_, e.map k'.continuous, ?_, read' D _ e pos last⟩
    refine turn_track L.coeffsAt γ K.cont ?_ ?_ (f.map k.continuous)
      (e.map k'.continuous) ?_ ?_
    · intro j s
      rw [← (along j).equation]
      exact K.fibre j s
    · intro j
      exact (K.path j).target.trans (K.path j).source.symm
    · intro j
      rw [← hf]
      exact rep _
    · intro j
      rw [← he]
      exact rep' _

set_option maxHeartbeats 400000 in
/-- The complete radial sweep, together with its affine central
representative. This applies to either kind of finite return. -/
theorem swept_track (hm : ContinuousOn mark (Set.Ioi 0))
    (params : CrossingChain.Parameters time logTime) (zero : time 0 = 0)
    {V : Set ℂ} (hV : V ∈ 𝓝 (0 : ℂ))
    (start : ∀ i, 0 < i → time i ∈ V → L.FibreTest hd m u F p₀ B (time i) (mark i))
    (turn : ∀ i, 0 < i → ∀ t, ∀ γ : Path (mark i) t, allowed i t γ → ∀ j,
      turnParameter (time i) j ∈ V → L.FibreTest hd m u F p₀ B (turnParameter (time i) j) (γ j))
    {x : F.fibre (p₀,0,0)} (f : Path x x) (pos : 0 < D.size)
    (A : T.Admits (fun t => (f t).val) l l D) :
    ∃ (y : F.fibre (p₀,0,0)) (r : Path y y),
      (∀ c : (cochain ℚ (F.fibre (p₀,0,0))).E 1, (cochain ℚ _).Cycle c →
        pathEval r c = pathEval f c) ∧
      Smoothing.SweepsTo (Y₀).sft m mark (Y₀).j.pt (fun j => affineView (r j).val)
        ((M₀).TurnSheets mark D time logTime allowed) := by
  obtain ⟨ε, raw, hε, ⟨R⟩, circles⟩ := A.short params zero hV
  have atMark (i : I) (hi : 0 < i) :
      L.FibreTest hd m u F p₀ B (time (ε * i)) (mark (ε * i)) := by
    have h := (circles i hi).2.1 0
    rw [turnParameter_zero] at h
    exact start _ (mul_pos hε hi) h
  obtain ⟨y, r, hr, agree⟩ := Node.TraceCharts.Track.central f R (by simpa using zero)
  obtain ⟨g, f', covers, closed, proj, init, unique⟩ :=
    radial_track L.coeffsAt mark hm hε R.cont
      (fun i hi j => by
        rw [← (atMark i hi).equation]
        exact R.fibre i j)
      (fun i => (R.path i).target.trans (R.path i).source.symm)
  refine ⟨y, r, agree, (M₀).sweepsTo_turn mark D time logTime allowed (Y₀).j.pt
    (fun j => affineView (r j).val) hε g f' covers closed proj ?_ ?_⟩
  · intro j
    rw [hr]
    exact init j
  · filter_upwards with i
    intro hi
    obtain ⟨ne, small, ⟨K⟩⟩ := circles i hi
    exact L.paired_track hd m lat u pos R ne K (atMark i hi)
      (fun t γ h j => turn _ (mul_pos hε hi) t γ h j (small j)) _ (unique ⟨i, hi⟩)

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily
