import SectionConjecture.LogBound.TorusCharts.MarkedVertices

/-!
# Several seeds on one translated cover

Trmark 153–209, [M] 4880–4888 and 6264–6275. Every seed keeps its own
line. Only the bases are joined: the finite families of all seeds form one
incidence diagram, with edges and puncture tests only inside a seed, and
are interpolated once. Each seed then reads its own vertices on the very
same pullback.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts.Centre

noncomputable section

open Vertical AV

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L] {B : Centre U N K L}

namespace Paths

variable {S : Type} {J I H : S → Type}

/-- The diagrams of all seeds side by side. Every edge and every puncture
test stays inside one seed. -/
def sigma (D : ∀ t, B.Paths (J t) (I t) (H t)) :
    B.Paths (Σ t, J t) (Σ t, I t) (Σ t, H t) where
  move := {j | j.2 ∈ (D j.1).move}
  fixed x j := (D j.1).fixed x j.2
  region x j := (D j.1).region x j.2
  opens x j hj := (D j.1).opens x j.2 hj
  inhabited x j hj := (D j.1).inhabited x j.2 hj
  edge i := (⟨i.1, ((D i.1).edge i.2).1⟩, ⟨i.1, ((D i.1).edge i.2).2⟩)
  distinct i h := (D i.1).distinct i.2 (eq_of_heq (Sigma.mk.inj h).2)
  puncture h := (⟨h.1, ((D h.1).puncture h.2).1⟩, ((D h.1).puncture h.2).2)
  adjacent x i h₁ h₂ := (D i.1).adjacent x i.2 h₁ h₂
  separate x h h₁ := (D h.1).separate x h.2 h₁

variable {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {O : OriginChart G} {s : V.family.Normalized O} {ι : Type} {z : ι → O.R} {σ : k →+* ℂ}

/-- One seed of a joint interpolation. The pullback, its cover and the
map from the spread are the same for all seeds. -/
def OnCover.restrict (r : (sigma D).OnCover s z σ) (t : S) : (D t).OnCover s z σ where
  w j := r.w ⟨t, j⟩
  P := r.P
  presentation := r.presentation
  endpoint x j hj := r.endpoint x ⟨t, j⟩ hj
  interior x j hj := r.interior x ⟨t, j⟩ hj
  edge i := r.edge ⟨t, i⟩
  puncture h := r.puncture ⟨t, h⟩

/-- Every seed reads its vertices on the same pullback. -/
theorem OnCover.restrict_P (r : (sigma D).OnCover s z σ) (t : S) : (r.restrict t).P = r.P :=
  rfl

/-- The vertices of a seed are those of the joint interpolation. -/
theorem OnCover.restrict_w (r : (sigma D).OnCover s z σ) (t : S) (j : J t) :
    (r.restrict t).w j = r.w ⟨t, j⟩ :=
  rfl

end Paths
end
end SectionConjecture.LogBound.TorusCharts.Centre
