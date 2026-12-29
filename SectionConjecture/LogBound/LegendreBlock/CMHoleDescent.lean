import SectionConjecture.LogBound.LegendreBlock.CMHoles
import SectionConjecture.LogBound.LegendreBlock.CMLoops
import SectionConjecture.LogBound.TraceCharts.BlockModel

/-!
# Descent of the two CM punctures

Trmark 175–209 and fxstart 10–26. Retain the prescribed number
field and a square root of −1 when descending the moving line.
The two sections upstairs are unordered, so the same field works
for every complex embedding. On the resulting hall the sections
are the images of i and −i, with the sign fixed by the embedding.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock

variable {k : Type} [Field k] [CharZero k]

namespace BlockModel

/-- Choose the finite extension before choosing any complex embedding. -/
theorem exists_cm_field [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k]
    (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀] :
    ∃ F : IntermediateField ℚ k, FiniteDimensional ℚ F ∧ F₀ ≤ F ∧
      ∀ σ : k →+* ℂ, Complex.I ∈ F.map σ.toRatAlgHom := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < 2 by decide)
  let F := IntermediateField.adjoin ℚ ({w} : Set k) ⊔ F₀
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({w} : Set k)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hF : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup _ _
  have h : w ∈ F := le_sup_left (b := F₀) (IntermediateField.mem_adjoin_simple_self ℚ w)
  refine ⟨F, hF, le_sup_right, fun σ => ?_⟩
  have eq : σ w ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, hw, map_neg, map_one, Complex.I_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
  · exact ⟨w, h, e⟩
  · exact ⟨-w, F.neg_mem h, show σ (-w) = Complex.I by rw [map_neg, e, neg_neg]⟩

/-- Pull the unordered pair of punctures back along the inclusion
of the model. The comparison of squares takes place upstairs. -/
private theorem descend_pair {A T : Type} [CommRing A] [CommRing T] [IsDomain T]
    {P : PuncturedLineData A} {Q : PuncturedLineData T}
    (f : A →+* T) (inj : Function.Injective f)
    (holes : f '' (P.holes : Set A) = Q.holes)
    (pair : ∃ a : T, a ∈ Q.holes ∧ -a ∈ Q.holes ∧ a ^ 2 = -1)
    (x : A) (hx : x ^ 2 = -1) : x ∈ P.holes ∧ -x ∈ P.holes := by
  have up {a : A} (ha : f a ∈ Q.holes) : a ∈ P.holes := by
    have : f a ∈ f '' (P.holes : Set A) := by rw [holes]; exact ha
    obtain ⟨b, hb, eq⟩ := this
    exact inj eq ▸ hb
  obtain ⟨a, pos, neg, sq⟩ := pair
  have eq : f x ^ 2 = a ^ 2 := by rw [← map_pow, hx, map_neg, map_one, sq]
  refine ⟨up ?_, up ?_⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · rw [h]; exact pos
    · rw [h]; exact neg
  · rw [map_neg]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · rw [h]; exact neg
    · rw [h, neg_neg]; exact pos

variable {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}
  {A : Type} {Y : A → T}

section Model

variable [IsAlgClosed k] [IsDomain T] (R : BlockModel C p q P Q Y)

/-- The extra conditions for the quadratic projection on the same
cage used by the ordinary Legendre blocks. -/
structure HasCMHoles : Prop where
  hi : Complex.I ∈ R.hall.E
  pos : algebraMap R.hall.E R.hall.A ⟨Complex.I, hi⟩ ∈ R.cage.holes
  neg : -algebraMap R.hall.E R.hall.A ⟨Complex.I, hi⟩ ∈ R.cage.holes

theorem hasCMHoles (hi : Complex.I ∈ R.hall.E)
    (pair : ∃ a : T, a ∈ Q.holes ∧ -a ∈ Q.holes ∧ a ^ 2 = -1) :
    R.HasCMHoles := by
  let i : R.hall.E := ⟨Complex.I, hi⟩
  have sq : i ^ 2 = -1 := Subtype.ext Complex.I_sq
  have hs : (algebraMap R.hall.E R.hall.A i) ^ 2 = -1 := by
    rw [← map_pow, sq, map_neg, map_one]
  obtain ⟨pos, neg⟩ := descend_pair (P := R.M.line) (Q := Q) R.M.D.incl R.M.D.inj
    R.M.holes_eq pair (algebraMap R.hall.E R.hall.A i) hs
  exact ⟨hi, pos, neg⟩

/-- Descend the line and the ordinary coordinates together. The
inclusion of the prescribed field is retained on both sides of σ. -/
theorem exists_cm_model [Algebra.IsAlgebraic ℚ k] [Finite J]
    (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀]
    (C : D.OnCover s z σ) (hB : Nonempty B.Fibre)
    (hp : p.Etale) (he : q.comp p = evalRingHom 0) (d : Holes Q Y)
    (pair : ∃ a : T, a ∈ Q.holes ∧ -a ∈ Q.holes ∧ a ^ 2 = -1)
    (hQ : q '' (Q.holes : Set T) = P.holes) (h : C.Listed P 0) :
    ∃ R : BlockModel C p q P Q Y, F₀ ≤ R.M.A.F ∧
      F₀.map σ.toRatAlgHom ≤ R.hall.E ∧ R.HasCMHoles := by
  obtain ⟨F, hF, h₀, hI⟩ := exists_cm_field F₀
  obtain ⟨M, hM, -⟩ := exists_lineModel_over F B.spreadChart_etale hp he Q 0 C.w
    ∅ Set.finite_empty ∅ Set.finite_empty
  obtain ⟨hc, y, hy, dy⟩ := Holes.on_model M d
  let R : BlockModel C p q P Q Y := ⟨M, hc, y, hy, dy, hB, hQ, h⟩
  have large : F.map σ.toRatAlgHom ≤ R.hall.E :=
    IntermediateField.map_mono σ.toRatAlgHom hM
  exact ⟨R, h₀.trans hM, (IntermediateField.map_mono _ h₀).trans large,
    R.hasCMHoles (large (hI σ)) pair⟩

section Projection

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open TateLanding MarkedCharts.HallFrames SeedEstimates.GeneratingLine

/-- Use the specified placement on the descended model. In particular
one can take the canonical placement on the full family. -/
theorem placed_cm_projection (h : R.HasCMHoles) {X : Type} [TopologicalSpace X]
    {P' : MarkedLines X} {π : X → R.hall.Pt}
    (b : Placement R.cage P' (fun t => (π t).toRingHom)) :
    ∃ (f : Pass R.cage.W (line R.hall.E).H) (u : (line R.hall.E).H.Mark),
      coord u = Complex.I ∧ f.ψ ((line R.hall.E).X () ^ 2) = -(R.cage.w ^ 2) ∧
      (∀ x : R.cage.W.Mark, coord (f.lift x) ^ 2 = -(R.cage.W.eval x R.cage.w ^ 2)) ∧
      (∀ x ∈ P'.landing, (line R.hall.E).H.loc u = (line R.hall.E).H.loc (f.lift (b.mark x))) ∧
      CoversLoops (project (placed b) f) :=
  placed_projection R.cage h.hi (π := π) b R.holes.cusp R.holes.aux h.pos h.neg

end Projection
end Model

section Reading

open PeriodFlags TorusCharts.GenericData LegendreBlock.Sections

variable {F Ω K' J' : Type} [Field F] [CharZero F] [Field Ω] [CharZero Ω]
    [Field K'] [Algebra K' Ω] [CommRing A] {h d r : ℕ} {S : FlagData F h}
    {R : FrameData S d r} {θ : F →+* Ω} {xb : J' → Ω}
    {ρ : A →+* K'} {base : A →+* B.ring}
    {e : B.ring →+* markingField K' (entries R θ xb)}
    {τ : Set (MvPolynomial (ListIndex h d r J' (Index h)) A)}
    (v : Reading ρ (entries R θ xb) base e τ)
    (u : MvPolynomial (ListIndex h d r J' (Index h)) A)
    (hu : generic ρ (entries R θ xb) u ^ 2 = -1)
    (sub : lineTests (cmListed u) 1 ⊆ τ)

/-- Descend after separating the enlarged list of sections. The paths
must have been chosen for this list, including both CM punctures. -/
theorem cm_of_reading [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [Finite J]
    (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀]
    (C : D.OnCover s z σ) (hB : Nonempty B.Fibre)
    (hlist : C.Listed (cmLine v u hu sub) 0)
    (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (Y : Fin h → T) (eq : ∀ i, q (Y i) = coord v i) :
    ∃ (T' : Type) (_ : CommRing T') (j : T →+* T') (q' : T' →+* B.ring)
      (N : PuncturedLineData T')
      (M : BlockModel C (j.comp p) q' (cmLine v u hu sub) N (j ∘ Y)) (_ : IsDomain T'),
      (j.comp p).Etale ∧ q'.comp j = q ∧ q'.comp (j.comp p) = evalRingHom 0 ∧
      (∀ i, M.M.D.incl (M.y i) = j (Y i)) ∧
      (∀ i, M.M.D.toSpread (M.y i) = coord v i) ∧
      F₀ ≤ M.M.A.F ∧ F₀.map σ.toRatAlgHom ≤ M.hall.E ∧ M.HasCMHoles := by
  have : IsDomain B.ring := B.M.domain
  obtain ⟨T', _, j, q', N, hT, he, hj, hzero, hQ, d, pair⟩ :=
    cm_domain_line v u hu sub B.spreadChart B.spreadChart_etale p hp q hq Y eq
  obtain ⟨M, hf, le, hcm⟩ := exists_cm_model F₀ C hB he hzero d pair hQ hlist
  refine ⟨T', inferInstance, j, q', N, M, hT, he, hj, hzero, M.moving, ?_, hf, le, hcm⟩
  exact fun i => (M.origin i).trans ((RingHom.congr_fun hj (Y i)).trans (eq i))

end Reading

end BlockModel
end SectionConjecture.LogBound.TraceCharts
end
