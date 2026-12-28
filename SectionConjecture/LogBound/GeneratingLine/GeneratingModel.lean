import SectionConjecture.LogBound.GeneratingLine.OrderedProjections
import SectionConjecture.LogBound.SeedEstimates.PairedFamily

/-!
# Spanning on the ordered moving model

Choose the approximating loops at the original point of the zero fibre.
The full-span and holomorphy comparisons then hold on the same pair of
maps at every placement of the model, including its full marked family.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems
open MarkedCharts.HallFrames
open SectionConjecture.LogBound.LegendreBlock
open Polynomial

variable {F₀ F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F₀]
    {ι : Type} [Fintype ι] {B : BoundaryPair F₀ ι}
    {c v : Option ι ⊕ Option ι → F} {Q : Formula c v}
    {n : Type} [DecidableEq n] [Fintype n]

namespace Projections

variable {H : Hall} {C : Cage H} {le : F ≤ H.E} {b : Option ι ⊕ Option ι → H.A}
    (d : Projections B C Q b le) (V : ArithmeticSystem 2 B.U n)

/-- Both assertions use the same lifts and are available at any
placement, even when the reference point is outside the placement. -/
def Everywhere : Prop :=
  ∀ {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → H.Pt}
    (a : Placement C P (fun t => (π t).toRingHom)),
    Diagonal.OnFibres (placed a) d.left ∧ Diagonal.OnFibres (placed a) d.right ∧
    ∀ x ∈ P.landing, (placed a).Full ((V.pull d.left).tensor (V.dual.pull d.right)) x

/-- Carry the approximating loops from the anchor to the point beneath
each marked line. Both projections follow the same transport. -/
theorem everywhere (aux : C.aux = 1) {y : B.U.Pt}
    (hc : algebraMap F ℂ ∘ c = Sum.elim (B.open.coord y) (B.open.coord y))
    {L : Type} (γ : L → Path y y) (h : Spanning V γ) (h' : Spanning V.dual (fun j => (γ j).symm))
    {δ : ℝ} (clear : ClearLoops B γ δ)
    {K : Set (Option ι ⊕ Option ι → ℂ)} (shadow : Shadows Q K (pairedLoops B hc γ) δ)
    (hr : (H.a ∘ b) ∈ K) : d.Everywhere V := by
  intro T _ P π a
  have hd (x : C.W.Pt) : aeval (x C.w) Q.D ≠ 0 :=
    ((d.domain _ _).mp (C.pt_clear x)).2.1
  exact ⟨Formula.on_fibres a Q b Sum.inl d.left (fun x => (d.reads x).1) hd,
    Formula.on_fibres a Q b Sum.inr d.right (fun x => (d.reads x).2) hd,
    Formula.full_on_chart a Q b V d.left d.right aux d.reads hc γ h h' clear shadow
      H.a hr (fun w hn hw hl hᵣ => (d.domain H.a w).mpr ⟨hn, hw, hl, hᵣ⟩)⟩

end Projections

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] [CommRing E] [CommRing R] [IsDomain R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} [FiniteDimensional ℚ F]
    (σ : k →+* ℂ) (hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x)
    (b : Option ι ⊕ Option ι → R)

set_option maxHeartbeats 400000 in
/-- A single line, with the two passes, gives spanning in every placement.
Only its original horizontal point enters the approximation argument.
The line precedes the vertex list and both finite sets of functions
on the descent, so the comparison radius can be fixed before them. -/
theorem generating_model (V : ArithmeticSystem 2 B.U n)
    (G : VariationBase B) (gen : G.Generates V) (h : F₀ ≤ F)
    (dense : DenseRange (algebraMap F ℂ))
    (hf : f.Etale) (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (bl : b (.inl none) = 0) (br : b (.inr none) = 0)
    (vl : v (.inl none) = 1) (vr : v (.inr none) = 1)
    (face : MvPolynomial.aeval (z ∘ q ∘ b) (boundaryProduct B h) ≠ 0)
    (hc : algebraMap F ℂ ∘ c =
      Sum.elim (B.open.coord (B.U.loc G.cp)) (B.open.coord (B.U.loc G.cp))) :
    ∃ P : Formula c v,
    ∀ {J : Type} [Finite J] (w : J → E) (s : Set E) (_ : s.Finite) (t : Set R) (_ : t.Finite),
    ∃ d : OrderedPair (p := p) (q := q) B σ hz w b s t P,
      d.legs.Everywhere V := by
  obtain ⟨γ, δ, hd, hγ, hγ', clear⟩ := choose_loops V G gen
  have diag (i : Option ι) : c (.inr i) = c (.inl i) :=
    (algebraMap F ℂ).injective ((congrFun hc (.inr i)).trans (congrFun hc (.inl i)).symm)
  have aux : (algebraMap F ℂ ∘ c) ∘ Sum.inl ∈ B.open.good ∧
      (algebraMap F ℂ ∘ c) ∘ Sum.inr ∈ B.open.good := by
    rw [hc]
    exact ⟨B.open.good_coord _, B.open.good_coord _⟩
  obtain ⟨a, F', hF', ha, mem⟩ := exists_ground_lift σ F
  have xl : (z ∘ q ∘ b) (.inl none) = 0 := by simp [bl]
  have xr : (z ∘ q ∘ b) (.inr none) = 0 := by simp [br]
  let m := parameters p f a b
  have hm := parameters_zero σ hz a ha hq b
  have hface : (z.comp q) (m (boundaryProduct B h)) ≠ 0 :=
    (RingHom.congr_fun hm _).trans_ne face
  obtain ⟨U, _, _, i, π, hi, hπ, unit⟩ := keep_open (z.comp q) _ hface
  have hmi : π.comp (i.comp m) = (MvPolynomial.aeval (z ∘ q ∘ b)).toRingHom := by
    rw [← RingHom.comp_assoc, hπ]
    exact hm
  obtain ⟨P, d, e, o, shadow, -, -, -, -, -, eq⟩ := ordered_formula dense c v
    {z ∘ q ∘ b} isCompact_singleton
    (z ∘ q ∘ b) (.inl none) (.inr none) (by simp) xl xr vl vr (boundaryProduct B h) face
    ((paired_open B h _).mpr aux) (pairedLoops B hc γ) δ hd (i.comp m) π hmi
  refine ⟨P, ?_⟩
  intro J _ w s hs t ht
  obtain ⟨pair⟩ := ordered_pair B σ hz w b h hf hp hq bl br diag s hs t ht a F' ha mem
    i π hi hπ unit o P eq
  exact ⟨pair, pair.legs.everywhere V pair.aux hc γ hγ hγ' clear shadow
    (Set.mem_singleton_iff.mpr pair.anchor)⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
