import SectionConjecture.LogBound.PlaneAnchor.AnalyticPencil
import SectionConjecture.LogBound.PlaneAnchor.CutShift
import SectionConjecture.LogBound.PlaneAnchor.RegularCuts

/-!
# Choosing crossings before subdividing a return

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Use the same
chart, primitive, logarithmic expansions and replacement cut for all
visits to the same node, including visits on the closing segment.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open MvPolynomial Set MeasureTheory
open scoped unitInterval

variable {J : Type} [Fintype J]

namespace Node

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S} {o : ℂ × ℂ}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {P Q : MvPolynomial (Fin 2) ℂ}

/-- Data attached to one node throughout a finite return. -/
structure CrossingSite (F : Pencil S G) (p : S) (o : ℂ × ℂ)
    (B : J → (S × G × ℂ) × ℂ × ℂ → ℂ) (w : J → ℂ)
    (P Q : MvPolynomial (Fin 2) ℂ) where
  chart : Chart S G
  valid : chart.At F p (fun _ => o) 0
  localData : chart.Crossings F p o B w P Q
  aux : ℂ × ℂ
  cut : AxisCut localData.r aux

namespace CrossingSite

variable {ι : Type} {a : ι → ℂ × ℂ} (M : ∀ i, CrossingSite F p (a i) B w P Q)

/-- A single correction function works on all visits and vanishes at
every regular point. Use a chosen inverse only on the range of the labels. -/
theorem common_shift :
    ∃ s : ℂ × ℂ → ℂ, (∀ z ∉ range a, s z = 0) ∧
      ∀ i z, (∀ k, a k = z → k = i) →
        (M i).localData.shift (M i).aux z = s z := by
  classical
  let s (z : ℂ × ℂ) : ℂ := if h : z ∈ range a then
    (M h.choose).localData.shift (M h.choose).aux z else 0
  refine ⟨s, fun z h => dite_eq_right h, fun i z uniq => ?_⟩
  by_cases h : z ∈ range a
  · unfold s
    rw [dite_eq_left h, uniq _ h.choose_spec]
  · rw [(M i).localData.shift_of_ne _ (show z ≠ a i from fun e => h ⟨i, e.symm⟩)]
    unfold s
    rw [dite_eq_right h]

/-- Subdivide a path using the prescribed sites. On each node interval
the same correction function measures the endpoint displacement.
The interior cuts are regular even if the preimage of a node is infinite. -/
theorem subdivide [Finite ι] (inj : Function.Injective a)
    {γ : I → ℂ × ℂ} (hγ : Continuous γ) :
    ∃ n : ℕ, ∃ cut : Fin (n + 1) → I,
      cut 0 = 0 ∧ cut (Fin.last n) = 1 ∧ Monotone cut ∧
      (∀ j : Fin n, (∀ t ∈ Icc (cut j.castSucc) (cut j.succ), γ t ∉ range a) ∨
        ∃ i, ∀ t ∈ Icc (cut j.castSucc) (cut j.succ), γ t ∈ (M i).localData.O ∧
          ∀ k, a k = γ t → k = i) ∧
      ∀ j : Fin (n + 1), 0 < j → j < Fin.last n → γ (cut j) ∉ range a :=
  Arc.cuts_near_nodes hγ a inj _ (fun i => (M i).localData.isOpen)
    (fun i => (M i).localData.centre)

end CrossingSite
end Node

namespace PlaneEquation

/-- Read the weighted numerator identity simultaneously at all labelled
nodes of the analytic pencil over a fixed complex mark. -/
theorem labelled_crossings {d : ℕ} {R ι : Type} [CommRing R]
    (emb : R →+* ℂ) (a b : Terms d → R) (ν : ι → Fin 3 → R)
    (h : ∀ τ : R →+* ℂ, NodalForm (τ ∘ a) (fun i => τ ∘ ν i))
    (hb : ∀ i, IsUnit (eval (ν i) (form b)))
    {B : J → (ℂ × (Terms d → ℂ) × ℂ) × ℂ × ℂ → ℂ}
    (ha : ∀ j z, AnalyticAt ℂ (B j) ((0, 0, 0), z))
    {col : J → MvPolynomial (Fin 2) ℂ}
    (hcol : ∀ j (z : ℂ × ℂ), B j ((0, 0, 0), z) = eval ![z.1, z.2] (col j))
    {f P Q D : MvPolynomial (Fin 2) ℂ} (w : J → ℂ)
    (he : ∀ z : ℂ × ℂ, eval ![z.2, 1, z.1] (form (emb ∘ a)) = eval ![z.1, z.2] f)
    (eq : (∑ j, MvPolynomial.C (w j) * col j) =
      P * pderiv 1 f - Q * pderiv 0 f + D * f) :
    Nonempty (∀ i, Node.CrossingSite (analyticPencil (fun _ : ℂ => emb) a b) 0
      (emb (ν i 2), emb (ν i 0)) B w P Q) := by
  classical
  refine ⟨fun i => Classical.choice ?_⟩
  obtain ⟨nodal, ⟨C⟩⟩ := analytic_nodes (p := (0 : ℂ)) (fun _ => emb)
    (fun _ => analyticAt_const) a b ν h hb i
  obtain ⟨M⟩ := (C.valid 0).crossings (B := B) nodal (C.inverse 0) (fun j => ha j _) he
    (weighted_columns w (A := fun j z => B j ((0, 0, 0), z)) hcol eq)
  obtain ⟨x, hx⟩ := Node.exists_axisCut M.pos
  exact ⟨⟨C.chart 0, C.valid 0, M, x, hx⟩⟩

end PlaneEquation

end SectionConjecture.LogBound.PlaneAnchor
