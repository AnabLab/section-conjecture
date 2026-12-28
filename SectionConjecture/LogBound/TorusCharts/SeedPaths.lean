import SectionConjecture.LogBound.TorusCharts.ListedHoles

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

open Vertical AV PeriodBounds.MarkedSystems

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L] {B : Centre U N K L}

namespace Paths

variable {S : Type} {J I H : S → Type}

/-- The diagrams of all seeds side by side. Every edge and every puncture
test stays inside one seed. -/
def jointPaths (D : ∀ t, B.Paths (J t) (I t) (H t)) :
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
def OnCover.atSeed (r : (jointPaths D).OnCover s z σ) (t : S) : (D t).OnCover s z σ where
  w j := r.w ⟨t, j⟩
  P := r.P
  presentation := r.presentation
  endpoint x j hj := r.endpoint x ⟨t, j⟩ hj
  interior x j hj := r.interior x ⟨t, j⟩ hj
  edge i := r.edge ⟨t, i⟩
  puncture h := r.puncture ⟨t, h⟩

/-- Every seed reads its vertices on the same pullback. -/
theorem OnCover.atSeed_P (r : (jointPaths D).OnCover s z σ) (t : S) : (r.atSeed t).P = r.P :=
  rfl

/-- The vertices of a seed are those of the joint interpolation. -/
theorem OnCover.atSeed_w (r : (jointPaths D).OnCover s z σ) (t : S) (j : J t) :
    (r.atSeed t).w j = r.w ⟨t, j⟩ :=
  rfl

/-- The extra exclusions on a vertex concern only the holes of its own line. -/
abbrev seedTests (D : ∀ t, B.Paths (J t) (I t) (H t)) (P : S → PuncturedLineData B.ring)
    (c : S → B.ring) (w₀ : ∀ t, J t → B.ring) (hc : ∀ t, (D t).FixedClear (P t) (c t) (w₀ t))
    (t : S) :=
  (D t).withLine (P t) (c t) (w₀ t) (hc t)

/-- With the punctures of a line installed, a cover whose fixed endpoints
are the prescribed sections lists every hole at every vertex, except a
fixed vertex at the cusp. -/
theorem OnCover.listed_withLine {J I H : Type} {D₀ : B.Paths J I H}
    {P : PuncturedLineData B.ring} {c : B.ring} {w₀ : J → B.ring} {hc : D₀.FixedClear P c w₀}
    (C : (D₀.withLine P c w₀ hc).OnCover s z σ) (hfix : ∀ j ∉ D₀.move, C.w j = w₀ j) :
    C.Listed P c := by
  classical
  intro j y hy
  by_cases h : y = c ∧ j ∉ D₀.move ∧ w₀ j = c
  · exact .inl ⟨h.1, (hfix j h.2.1).trans h.2.2⟩
  · exact .inr ⟨.inr ⟨(j, ⟨y, hy⟩), h⟩, rfl⟩

variable (D) in
/-- **One translate for all seeds.** Each seed installs the punctures of
its own line; the joint diagram is interpolated once with the literal fixed
functions and one shared denominator `b`. Each seed lists exactly the holes
of its own line. -/
theorem translate_seeds [IsAlgClosed k] [CharZero k] [Finite S] [∀ t, Finite (J t)]
    [∀ t, Finite (I t)] [∀ t, Finite (H t)] (P : S → PuncturedLineData B.ring)
    (c : S → B.ring) (w₀ : ∀ t, J t → B.ring) (hc : ∀ t, (D t).FixedClear (P t) (c t) (w₀ t))
    (σ : k →+* ℂ) (s : V.family.Normalized O) (z : ι → O.R)
    (hz : Algebra.adjoin k (Set.range z) = ⊤)
    (h₀ : ∀ t, ∀ x : B.Fibre, ∀ j ∉ (D t).move, x (w₀ t j) = (D t).fixed x j) :
    ∃ (C : (jointPaths (seedTests D P c w₀ hc)).OnCover s z σ)
      (b : Localization.Away B.chart.h),
      B.chart.centre b ≠ 0 ∧ IsUnit (C.P.ψ b) ∧ ∀ t,
        let T := seedTests D P c w₀ hc t
        let R := C.atSeed t
        (∀ j ∉ (D t).move, R.w j = w₀ t j) ∧ R.Listed (P t) (c t) ∧
        (∀ i, R.w (T.edge i).1 - R.w (T.edge i).2 ∣ algebraMap _ B.ring b) ∧
        ∀ h, R.w (T.puncture h).1 - (T.puncture h).2 ∣ algebraMap _ B.ring b := by
  classical
  let := Fintype.ofFinite (Σ t, I t)
  let := Fintype.ofFinite (Σ t, H t ⊕ (D t).Extra (P t) (c t) (w₀ t))
  obtain ⟨C, b, hfix, hb, hu, he, hp⟩ :=
    (jointPaths (seedTests D P c w₀ hc)).translate_fixed
      σ s z hz (fun j => w₀ j.1 j.2) (fun x j hj => h₀ j.1 x j.2 hj)
  exact ⟨C, b, hb, hu, fun t => ⟨fun j hj => hfix ⟨t, j⟩ hj,
    OnCover.listed_withLine _ (fun j hj => hfix ⟨t, j⟩ hj),
    fun i => he ⟨t, i⟩, fun h => hp ⟨t, h⟩⟩⟩

end Paths
end
end SectionConjecture.LogBound.TorusCharts.Centre
