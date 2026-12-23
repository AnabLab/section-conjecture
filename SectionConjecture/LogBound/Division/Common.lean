import SectionConjecture.LogBound.Division.Valid

/-!
# The common choice of equations in Lemma 12.2

Fix the duplication tower before the multiple in (12.1). Choose a
single system with a nonsingular minor for the actual projected
tuple. The same list after each division, with fixed monomial
multipliers, works for the local tuple and the approximations of
§11. The statement here concerns vanishing and Taylor ranks. The
degree and height estimates are separate.
-/

open SAV Filter Topology

namespace SectionConjecture.LogBound.Counterexample

open AV Vertical Projection.Geometry Coordinates Equations Division

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple}
  {σ ρ : Type}

namespace Original.Charts.Multiple

/-- The tuple of (12.1) in any prescribed finite horizontal slots. -/
def logTuple (s : l.Multiple) (z : ρ → l.T.R) : Tuple l.T ρ P.a (PadicAlgCl p) :=
  ⟨s.q, s.J.z ∘ z, s.J.v⟩

/-- The variables used for the local equations really are values of
the logarithm in (12.5), with both corrections computed from the same
section through zero. -/
theorem logTuple_divide (s : l.Multiple) {D : ℕ} (hd : 0 < D) (z : ρ → l.T.R)
    (q : l.T.R →ₐ[k] PadicAlgCl p)
    (hq : D • l.T.toChart.point q = l.T.toChart.point s.q) :
    let t := l.sectionAtZero
    let a := (s.logTuple z).divide t D q
    ∃ v : l.T.R → PadicAlgCl p,
      t.Logged (l.φ.W.family.map q t.val) v a.v ∧ a.z = v ∘ z :=
  ⟨_, s.division hd q hq, rfl⟩

namespace Ring

attribute [local instance] completedAlgebra

variable (D : s.Ring c)

/-- Specialize the projected point and both kinds of logarithm
entry using just the one evaluation of the common algebra. -/
def evaluate {L : Type} [Field L] [Algebra k L] (f : D.S →ₐ[k] L) (z : ρ → l.T.R) :
    Tuple l.T ρ P.a L :=
  ⟨f.comp D.projected, f ∘ D.z ∘ z, f ∘ D.v⟩

theorem entries {L : Type} [Field L] [Algebra k L] (f : D.S →ₐ[k] L)
    (u : σ → l.T.R) (z : ρ → l.T.R) :
    (D.evaluate f z).entries u = f ∘ D.tuple u z := by
  funext j
  rcases j with j | j | j <;> simp [evaluate, Tuple.entries, tuple]

theorem actual (z : ρ → l.T.R) : D.evaluate D.S.val z = s.logTuple z := by
  rfl

/-- A common family of equations. The tower is given before the
multiple. The target system and the homogenization are fixed before
varying the approximations, the divisions and the jet cutoff. -/
theorem lists [CharZero k] [Fintype σ] [Fintype ρ]
    {u : σ → l.T.R} (T : Tower l.sectionAtZero u) (z : ρ → l.T.R) :
    ∃ (E : Relations.System k (Slots σ ρ P.a) (2 * P.a)) (H : Clearing.Forms E.poly),
      T.Valid H (s.logTuple z) ∧
      ∀ (b : c.Prepared o.I.u) (W : Set (D.S → ℂ_[p])),
        W ∈ 𝓝 (completion k p ∘ D.S.val) →
        ∀ᶠ n in atTop, ∃ C : D.Centre b n,
          (b.model.graph n).val ∘ C.eval ∈ W ∧ T.Valid H (D.evaluate C.eval z) := by
  obtain ⟨E, he, h⟩ := D.equations (D.tuple u z) (D.tuple_admissible u z)
  obtain ⟨H⟩ := Clearing.forms E.poly
  refine ⟨E, H, ?_, ?_⟩
  · apply T.valid H
    rwa [← D.actual z, D.entries]
  · intro b W hW
    filter_upwards [h b W hW] with n hn
    obtain ⟨C, hw, hc⟩ := hn
    refine ⟨C, hw, T.valid H ?_⟩
    rwa [D.entries]

end Ring
end Original.Charts.Multiple
end
end SectionConjecture.LogBound.Counterexample
