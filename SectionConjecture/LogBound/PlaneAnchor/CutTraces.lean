import SectionConjecture.LogBound.PlaneAnchor.GraphProjects

/-!
# The projection of a graph loop cut at its waist

For trperiod, Lemma `lem:gen`, use the very parametrizations given
by the radii and the exterior legs. On a joining loop the midpoint
is the tree waist. Its two readings agree only after projection.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Analytic
open scoped unitInterval

variable {X Y D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]
  {f : C(Y, X)} {k : C(D, X)} {s t u : Y} {a b c : D}
  {p : Path s t} {q : Path t u}

/-- The parametrized path on the normalization projects to the pinched arc. -/
structure TraceArc (f : C(Y, X)) (k : C(D, X)) (p : Path s t) (a b : D) where
  path : Path a b
  read : ∀ v, f (p v) = k (path v)

/-- Keep the clock on each leg, including the constant intervals. -/
def TraceArc.trans (h : TraceArc f k p a b) (l : TraceArc f k q b c) :
    TraceArc f k (p.trans q) a c where
  path := h.path.trans l.path
  read := by
    intro v
    rw [Path.trans_apply, Path.trans_apply]
    split
    · exact h.read _
    · exact l.read _

/-- A leg of the curve return is smooth with stationary ends and misses the poles. -/
structure AffineArc [Plots D] (f : C(Y, X)) (k : C(D, X)) (F : Set D)
    (p : Path s t) (a b : D) extends TraceArc f k p a b where
  smooth : Curves.Sits path
  avoids : ∀ v, path v ∉ F

/-- Smoothness and avoidance of the poles persist under concatenation. -/
def AffineArc.trans [Plots D] {F : Set D} (h : AffineArc f k F p a b)
    (l : AffineArc f k F q b c) : AffineArc f k F (p.trans q) a c where
  toTraceArc := h.toTraceArc.trans l.toTraceArc
  smooth := h.smooth.trans l.smooth
  avoids := by
    intro v
    change (h.path.trans l.path) v ∉ F
    rw [Path.trans_apply]
    split
    · exact h.avoids _
    · exact l.avoids _

end SectionConjecture.LogBound.PlaneAnchor.Smoothing

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Smoothing
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open scoped unitInterval

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)
    {x : J.Pt} {B Y : Type} [TopologicalSpace Y]

local notation "pt" => J.seat x
local notation "src" => SFT.basePt pt
local notation "kc" => SFT.Hom.an (r.I.c ≫ r.I.π) pt
local notation "kj" => SFT.Hom.an (r.I.l ≫ r.I.π) pt

/-- The upper radial path, exterior and lower radial path of a self-node. -/
theorem cut_self {f : C(Y, r.I.Z.pt pt)} (i : S.o) {z : Y} {γ : Path z z}
    (h : AffineArc f kc (atInfinity r x) γ
      ((r.eo i ≫ r.I.r true).an pt src) ((r.eo i ≫ r.I.r false).an pt src)) :
    Projects (B := B) r x (.inr (.inl (.inl i))) (γ.map f.continuous) :=
  projects_self r i h.path h.smooth h.avoids _ h.read

/-- Cut each joining loop at both waists. Only the first half of
the projected loop needs to avoid the line at infinity. -/
theorem cut_joining {f : C(Y, r.I.Z.pt pt)} (i : S.a ⊕ Unit)
    {z w : Y} {p : Path z w} {q : Path w z}
    (h : AffineArc f kc (atInfinity r x) p
      ((i.elim (fun e => r.ea e ≫ r.I.b) (fun _ => r.I.Q)).an pt src)
      (r.I.P.an pt src))
    (l : TraceArc f kj q (r.I.jP.an pt src)
      ((i.elim (fun e => r.ea e ≫ r.I.k) (fun _ => r.I.jQ)).an pt src)) :
    Projects (B := B) r x (.inr (i.elim (fun e => .inl (.inr e)) .inr))
      ((p.trans q).map f.continuous) := by
  have he : kj (r.I.jP.an pt src) = f w := by
    rw [← l.path.source, ← l.read, q.source]
  rw [Path.map_trans]
  exact projects_joining r i h.path h.smooth h.avoids l.path
    ((p.map f.continuous).cast rfl he) ((q.map f.continuous).cast he rfl) h.read l.read

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
