import SectionConjecture.LogBound.TorusCharts.PathBoxes
import SectionConjecture.LogBound.TorusCharts.FixedSections

/-!
# Interpolating the open boxes of the auxiliary paths

Trmark 163–186 and 189–220. The paths at the fixed parameter c
and the flat patches covering them are inputs. Use one set of names,
including the given names of the endpoints, in every fibre. The
analytic positions of the endpoints at c and their algebraic limiting
sections at zero play different roles. In particular the latter can
be the cusp itself.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts.Centre

noncomputable section

open Vertical AV MvPolynomial PeriodBounds.HodgeBounds
open scoped Classical

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  (B : Centre U N K L)

/-- A is the list of paths, E the common endpoint names, Q the
punctures. At a fixed endpoint include exactly the required tests
for separation at zero. Every intermediate vertex avoids all punctures. -/
structure Routes (E A Q : Type) where
  start : A → E
  finish : A → E
  fixed : E → B.ring
  puncture : Q → B.ring
  avoid : E → Q → Prop
  separate : ∀ (x : B.Fibre) e q, avoid e q → x (fixed e) ≠ x (puncture q)
  atC : B.Fibre → E → ℂ
  path : B.Fibre → A → unitInterval → ℂ
  cont : ∀ x a, Continuous (path x a)
  source : ∀ x a, path x a 0 = atC x (start a)
  target : ∀ x a, path x a 1 = atC x (finish a)
  patches : B.Fibre → A → Set (Set ℂ)
  cover : ∀ x a s, ∃ W ∈ patches x a, IsOpen W ∧ path x a s ∈ W

namespace Routes

variable {B} {E A Q : Type} (d : B.Routes E A Q) {m : ℕ} {ε : ℝ}

/-- Only the interior nodes receive fresh names. -/
abbrev Vertex (E A : Type) (m : ℕ) := E ⊕ (A × Fin (m + 1))

/-- Consecutive edges use the very same name for their common end. -/
def node (a : A) (j : Fin (m + 2 + 1)) : Vertex E A m :=
  if j.val = 0 then .inl (d.start a)
  else if h : j.val = m + 2 then .inl (d.finish a)
  else .inr (a, ⟨j.val - 1, by omega⟩)

/-- Only the intermediate vertices are interpolated independently. -/
def moving (E A : Type) (m : ℕ) : Set (Vertex E A m) := Set.range Sum.inr

private theorem adjacent (a : A) (i : Fin (m + 2)) :
    d.node a i.castSucc ≠ d.node a i.succ ∧
      (d.node a i.castSucc ∈ moving E A m ∨ d.node a i.succ ∈ moving E A m) := by
  have hc : i.castSucc.val = i.val := rfl
  have hs : i.succ.val = i.val + 1 := rfl
  unfold node
  split_ifs <;> simp [moving, Fin.ext_iff] <;> omega

/-- Puncture tests at the intermediate and the prescribed vertices. -/
abbrev Tests (m : ℕ) :=
  ((A × Fin (m + 1)) × Q) ⊕ {z : E × Q // d.avoid z.1 z.2}

variable (b : PathBoxes d.path d.patches ε (m + 2))

/-- The incidence data for regular interpolation. The same path
name at all lifts has the same number of edges and endpoint names. -/
def diagram : B.Paths (Vertex E A m) (A × Fin (m + 2)) (d.Tests m) where
  move := moving E A m
  fixed x := Sum.elim (fun e => x (d.fixed e)) (fun _ => 0)
  region x := Sum.elim (fun _ => Set.univ)
    (fun p => b.region x p.1 p.2.succ.castSucc)
  opens x j hj := by
    obtain ⟨p, rfl⟩ := hj
    exact b.opens x p.1 p.2.succ.castSucc
  inhabited x j hj := by
    obtain ⟨p, rfl⟩ := hj
    exact ⟨_, b.mem x p.1 p.2.succ.castSucc⟩
  edge i := (d.node i.1 i.2.castSucc, d.node i.1 i.2.succ)
  distinct i := (d.adjacent i.1 i.2).1
  puncture := Sum.elim (fun p => (.inr p.1, d.puncture p.2))
    (fun p => (.inl p.val.1, d.puncture p.val.2))
  adjacent _ i h k := ((d.adjacent i.1 i.2).2.elim h k).elim
  separate x p h := by
    cases p with
    | inl p => exact (h ⟨p.1, rfl⟩).elim
    | inr p => exact d.separate x p.val.1 p.val.2 p.property

variable {O : OriginChart G} {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}
  {σ : k →+* ℂ} (R : (d.diagram b).OnCover s z σ)

/-- Read the interpolated interior sections at each actual lift
and the prescribed endpoints at the working parameter. -/
def polygon (x : Sol R.P.zeroPoint (R.P.Cover B.ring)) (a : A) (j : Fin (m + 2 + 1)) : ℂ :=
  Sum.elim (d.atC (R.P.fibreEquiv B.ring x))
    (fun p => σ (x (R.P.fromSpread B.ring (R.w (.inr p))))) (d.node a j)

theorem polygon_source (x a) :
    d.polygon b R x a 0 = d.atC (R.P.fibreEquiv B.ring x) (d.start a) := by
  simp [polygon, node]

theorem polygon_target (x a) :
    d.polygon b R x a (Fin.last _) = d.atC (R.P.fibreEquiv B.ring x) (d.finish a) := by
  simp [polygon, node]

theorem polygon_mem (x a j) :
    d.polygon b R x a j ∈ b.region (R.P.fibreEquiv B.ring x) a j := by
  by_cases h₀ : j.val = 0
  · have hj : j = 0 := Fin.ext h₀
    subst j
    rw [polygon_source, ← d.source, ← b.first]
    exact b.mem _ _ _
  by_cases h₁ : j.val = m + 2
  · have hj : j = Fin.last _ := Fin.ext h₁
    subst j
    rw [polygon_target, ← d.target, ← b.last]
    exact b.mem _ _ _
  let l : Fin (m + 1) := ⟨j.val - 1, by omega⟩
  have hj : l.succ.castSucc = j := Fin.ext (by simp [l]; omega)
  have hi := R.interior x (.inr (a, l)) ⟨(a, l), rfl⟩
  change σ (x (R.P.fromSpread B.ring (R.w (.inr (a, l))))) ∈
    b.region (R.P.fibreEquiv B.ring x) a l.succ.castSucc at hi
  rw [hj] at hi
  simpa [polygon, node, h₀, h₁, l] using hi

/-- Analytic validity at every actual sheet of the pullback over
zero. This uses the given paths at c throughout. -/
def Follows (δ : ℝ) : Prop :=
  ∀ x a, let y := R.P.fibreEquiv B.ring x
    PathMesh (d.path y a) ε (d.polygon b R x a) ∧ b.Fits y a (d.polygon b R x a) δ

/-- One positive slack works for any regular interpolation in the boxes. -/
theorem uniform [Finite A] : ∃ δ > 0, ∀ (R : (d.diagram b).OnCover s z σ), d.Follows b R δ := by
  have : Finite B.Fibre := CentreFibre.finite B.chart.centre B.ring
  obtain ⟨δ, hδ, h⟩ := b.slack
  exact ⟨δ, hδ, fun R x a => ⟨b.mesh _ _ (d.polygon_mem b R x a),
    h _ _ _ (d.polygon_mem b R x a)⟩⟩

/-- Interpolate all the paths on one translated chart. The limiting
endpoint sections are preserved as regular functions on the spread.
The adjacent and puncture differences are units by the fields
`OnCover.edge` and `OnCover.puncture` of the returned witness. -/
theorem realize [IsAlgClosed k] [CharZero k] [Fintype E] [Fintype A] [Fintype Q]
    (σ : k →+* ℂ) (s : V.family.Normalized O) (z : ι → O.R)
    (hz : Algebra.adjoin k (Set.range z) = ⊤) (he : 0 < ε) :
    ∃ (m : ℕ) (b : PathBoxes d.path d.patches ε (m + 2)) (δ : ℝ),
      0 < δ ∧ ∃ R : (d.diagram b).OnCover s z σ,
        (∀ e, R.w (.inl e) = d.fixed e) ∧ d.Follows b R δ := by
  have : Finite B.Fibre := CentreFibre.finite B.chart.centre B.ring
  obtain ⟨m, ⟨b⟩⟩ := PathBoxes.exists_boxes d.cont d.cover he
  obtain ⟨δ, hδ, good⟩ := d.uniform b (s := s) (z := z) (σ := σ)
  let w : Vertex E A m → B.ring := Sum.elim d.fixed (fun _ => 0)
  have match_fixed (x : B.Fibre) (j) (h : j ∉ (d.diagram b).move) :
      x (w j) = (d.diagram b).fixed x j := by
    cases j with
    | inl e => rfl
    | inr p => exact (h ⟨p, rfl⟩).elim
  obtain ⟨R, _, hw, _⟩ := (d.diagram b).translate_fixed σ s z hz w match_fixed
  refine ⟨m, b, δ, hδ, R, fun e => hw (.inl e) ?_, good R⟩
  rintro ⟨p, hp⟩
  cases hp

end Routes
end
end SectionConjecture.LogBound.TorusCharts.Centre
