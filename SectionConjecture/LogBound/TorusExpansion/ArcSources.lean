import SectionConjecture.LogBound.TorusExpansion.ArcInputs
import SectionConjecture.LogBound.TorusCharts.CentredSpread

/-!
# Preserve the inverse chart and logarithm when choosing the tape

Trperiod 779–855 and 946–969. Keep the inverse, primitive and unsquared
clearing factor fixed before extending the ground field. The descended
series can vary with the coding field. Their assembly is the expansion
used to construct the actual tape at every level.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial
open InverseChart FormalExtension Vertical.Family

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k}

attribute [local instance] FixedField.number

/-- Choices made on the original chart, before the coding field. -/
structure ArcSource (l : o.Charts P) (u : σ → l.T.R) where
  b : Parameters l.T.origin u
  f : l.T.R →ₐ[k] b.Series
  inverse : b.IsInverse f
  r : ℕ
  order : b.J ⊕ Fin P.a ≃ Fin r
  primitive : Primitive l.sectionAtZero order
  a : ℕ
  pos : 0 < a

/-- Both blocks of the chart over the coding field, with their original
ordering and the common square scaling on the base. -/
def ArcSource.Matches (S : ArcSource l u) {D : FixedField K I} {hv : V.Fits B}
    {hw : Nested W B} (A : OnTower D hv hw z S.b (S.a ^ 2)) : Prop :=
  ∃ (g : σ ⊕ τ → MvPowerSeries S.b.J D.F) (w : ρ ⊕ Fin P.a → MvPowerSeries S.b.J D.F),
    A.expansion.series = assemble g w ∧
    (∀ i, MvPowerSeries.map D.F.val.toRingHom (g i) =
      groupValues u V ((scale S.b.J (S.a ^ 2 : k)).comp S.f)
        (regular_scale S.inverse V _) i) ∧
    ∀ i, MvPowerSeries.map D.F.val.toRingHom (w i) =
      scale S.b.J (S.a ^ 2 : k) (RegularForms.entries S.primitive z i)

section

variable [Algebra.IsAlgebraic ℚ k] [Finite σ] [Finite ρ] [Finite τ]

/-- For an inverse, an order and a primitive fixed in advance, so that the
Lie frame of the flag can be formed from them first, only the clearing
factor and the field are chosen here, still before the local data. -/
theorem uniform_with_series_at (U₀ : V.Presentation u) (z : ρ → l.T.R)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) (b : Parameters l.T.origin u)
    (f : l.T.R →ₐ[k] b.Series) (hf : b.IsInverse f) {r : ℕ} (e : b.J ⊕ Fin P.a ≃ Fin r)
    (R : Primitive l.sectionAtZero e) :
    ∃ (a : ℕ) (ha : 0 < a) (F : IntermediateField ℚ k), FiniteDimensional ℚ F ∧
      ∀ {K : IntermediateField ℚ k}, F ≤ K → ∀ {I : Finset (PadicAlgCl p)} (D : FixedField K I)
        {B : Disk l.T ℂ_[p]} (hv : V.Fits B) {T : Tower l.sectionAtZero u}
        {W : Patch T (PadicAlgCl p)} (hw : Nested W B),
        (∀ i, u i ∈ W.ball.s) →
        ∃ A : OnTower D hv hw z b (a ^ 2), (ArcSource.mk b f hf r e R a ha).Matches A := by
  let := Fintype.ofFinite σ
  obtain ⟨D₁, hg⟩ := bounded_group_at U₀ hu b f hf
  obtain ⟨A⟩ := Vertical.Family.law l.sectionAtZero ℂ_[p]
  obtain ⟨_, D₂, hh⟩ := RegularForms.bounded_entries A R z hu hf
  have := D₁.ground.finite
  have := D₂.ground.finite
  let a := D₁.ground.den * D₂.ground.den
  have ha := Nat.mul_pos D₁.ground.pos D₂.ground.pos
  refine ⟨a, ha, D₁.ground.field ⊔ D₂.ground.field,
    IntermediateField.finiteDimensional_sup _ _, ?_⟩
  intro K hK I D B hv T W hw hs
  have h := hK.trans D.contains
  obtain ⟨L, g, hL, h₁⟩ := hg D.F (le_sup_left.trans h) a ha (dvd_mul_right ..)
  obtain ⟨M, w, _, h₂⟩ := hh D.F (le_sup_right.trans h) a ha (dvd_mul_left ..)
  obtain ⟨Z, hZ⟩ := of_series_eq D hv hw z hf A R U₀ hu hs ha hL
    (fun i => ⟨(h₁ i).1, (h₁ i).2 D.φ⟩) (fun i => ⟨(h₂ i).1, (h₂ i).2 D.φ⟩)
  exact ⟨Z, g, w, hZ, fun i => (h₁ i).1, fun i => (h₂ i).1⟩

/-- The field and source may be fixed before the choice of local data. -/
theorem uniform_with_series (U₀ : V.Presentation u) (z : ρ → l.T.R)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    ∃ (S : ArcSource l u) (F : IntermediateField ℚ k), FiniteDimensional ℚ F ∧
      ∀ {K : IntermediateField ℚ k}, F ≤ K → ∀ {I : Finset (PadicAlgCl p)} (D : FixedField K I)
        {B : Disk l.T ℂ_[p]} (hv : V.Fits B) {T : Tower l.sectionAtZero u}
        {W : Patch T (PadicAlgCl p)} (hw : Nested W B),
        (∀ i, u i ∈ W.ball.s) → ∃ A : OnTower D hv hw z S.b (S.a ^ 2), S.Matches A := by
  let := Fintype.ofFinite σ
  obtain ⟨b, f, hf, _⟩ := at_origin l.T u hu
  obtain ⟨A⟩ := Vertical.Family.law l.sectionAtZero ℂ_[p]
  let e := Fintype.equivFin (b.J ⊕ Fin P.a)
  obtain ⟨R⟩ := FormalExtension.primitive l.sectionAtZero e hf A
  obtain ⟨a, ha, F, hF, h⟩ := uniform_with_series_at U₀ z hu b f hf e R
  exact ⟨⟨b, f, hf, _, e, R, a, ha⟩, F, hF, h⟩

/-- Choose the same interpolants as in the scalar tape, retaining the
series witnesses needed to identify the formal logarithm. -/
theorem exists_for_with_series [IsAlgClosed k] (U₀ : V.Presentation u) (z : ρ → l.T.R)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) (K : IntermediateField ℚ k)
    [FiniteDimensional ℚ K] :
    ∃ (E : RationalRows.Extra (U₀.slots ρ P.a)) (K₀ : IntermediateField ℚ k)
      (S : ArcSource l u),
      K ⊔ E.ground.field ≤ K₀ ∧ FiniteDimensional ℚ K₀ ∧
      ∀ (I : Finset (PadicAlgCl p)) {R : ℕ}, 0 < R →
      ∃ Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K₀ I R,
      ∀ {B : Disk l.T ℂ_[p]} (hv : V.Fits B) {T : Tower l.sectionAtZero u}
        {W : Patch T (PadicAlgCl p)} (hw : Nested W B),
      (∀ i, u i ∈ W.ball.s) → (∀ i, l.T.atZero (PadicAlgCl p) (u i) ∈ field ℚ_[p] I) →
      ∃ A : OnTower Q.ground hv hw z S.b (S.a ^ 2), S.Matches A ∧ ∀ c : ℕ,
        ∃ H ∈ 𝓝 l.zero, ∀ s : l.Multiple, s.tuple ∈ H → ∀ d : LocalData W z I s,
          Nonempty (Interpolation A c d) := by
  obtain ⟨E⟩ := RationalRows.Extra.exists_for (U₀.slots ρ P.a)
  obtain ⟨S, F, hF, h⟩ := uniform_with_series U₀ z hu
  have := E.ground.finite
  have := IntermediateField.finiteDimensional_sup K E.ground.field
  let K₀ := K ⊔ E.ground.field ⊔ F
  have hK : FiniteDimensional ℚ K₀ := IntermediateField.finiteDimensional_sup _ _
  refine ⟨E, K₀, S, le_sup_left, hK, ?_⟩
  intro I R hR
  obtain ⟨Q⟩ := ArcInput.exists_for (Reserved.points (Slots σ ρ P.a) τ) K₀ I hR
  refine ⟨Q, ?_⟩
  intro B hv T W hw hs hI
  obtain ⟨A, hA⟩ := h le_sup_right Q.ground hv hw hs
  exact ⟨A, hA, fun c => interpolation A hs hI c (pow_pos S.pos _)⟩

/-- The interpolants of the scalar tape for an inverse, an order and a
primitive fixed in advance. The clearing factor and the rational rows are
chosen before the coding field, and the source is the same for every field. -/
theorem exists_for_with_series_at [IsAlgClosed k] (U₀ : V.Presentation u) (z : ρ → l.T.R)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) (b : Parameters l.T.origin u)
    (f : l.T.R →ₐ[k] b.Series) (hf : b.IsInverse f) {r : ℕ} (e : b.J ⊕ Fin P.a ≃ Fin r)
    (R : Primitive l.sectionAtZero e) :
    ∃ (a : ℕ) (ha : 0 < a) (E : RationalRows.Extra (U₀.slots ρ P.a)),
      ∀ (K : IntermediateField ℚ k) [FiniteDimensional ℚ K],
      ∃ K₀ : IntermediateField ℚ k, K ⊔ E.ground.field ≤ K₀ ∧ FiniteDimensional ℚ K₀ ∧
      ∀ (I : Finset (PadicAlgCl p)) {N : ℕ}, 0 < N →
      ∃ Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K₀ I N,
      ∀ {B : Disk l.T ℂ_[p]} (hv : V.Fits B) {T : Tower l.sectionAtZero u}
        {W : Patch T (PadicAlgCl p)} (hw : Nested W B),
      (∀ i, u i ∈ W.ball.s) → (∀ i, l.T.atZero (PadicAlgCl p) (u i) ∈ field ℚ_[p] I) →
      ∃ A : OnTower Q.ground hv hw z b (a ^ 2), (ArcSource.mk b f hf r e R a ha).Matches A ∧
        ∀ c : ℕ, ∃ H ∈ 𝓝 l.zero, ∀ s : l.Multiple, s.tuple ∈ H → ∀ d : LocalData W z I s,
          Nonempty (Interpolation A c d) := by
  obtain ⟨E⟩ := RationalRows.Extra.exists_for (U₀.slots ρ P.a)
  obtain ⟨a, ha, F, hF, h⟩ := uniform_with_series_at U₀ z hu b f hf e R
  refine ⟨a, ha, E, fun K _ => ?_⟩
  have := E.ground.finite
  have := IntermediateField.finiteDimensional_sup K E.ground.field
  let K₀ := K ⊔ E.ground.field ⊔ F
  have hK : FiniteDimensional ℚ K₀ := IntermediateField.finiteDimensional_sup _ _
  refine ⟨K₀, le_sup_left, hK, ?_⟩
  intro I N hN
  obtain ⟨Q⟩ := ArcInput.exists_for (Reserved.points (Slots σ ρ P.a) τ) K₀ I hN
  refine ⟨Q, ?_⟩
  intro B hv T W hw hs hI
  obtain ⟨A, hA⟩ := h le_sup_right Q.ground hv hw hs
  exact ⟨A, hA, fun c => interpolation A hs hI c (pow_pos ha _)⟩

/-- As `exists_for_with_series`, but the source (inverse, order, primitive and
clearing factor) and the rational rows are chosen once, before the coding
field, so that the Lie frame formed from the source serves every field. -/
theorem exists_source_with_series [IsAlgClosed k] (U₀ : V.Presentation u) (z : ρ → l.T.R)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    ∃ (S : ArcSource l u) (E : RationalRows.Extra (U₀.slots ρ P.a)),
      ∀ (K : IntermediateField ℚ k) [FiniteDimensional ℚ K],
      ∃ K₀ : IntermediateField ℚ k, K ⊔ E.ground.field ≤ K₀ ∧ FiniteDimensional ℚ K₀ ∧
      ∀ (I : Finset (PadicAlgCl p)) {N : ℕ}, 0 < N →
      ∃ Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K₀ I N,
      ∀ {B : Disk l.T ℂ_[p]} (hv : V.Fits B) {T : Tower l.sectionAtZero u}
        {W : Patch T (PadicAlgCl p)} (hw : Nested W B),
      (∀ i, u i ∈ W.ball.s) → (∀ i, l.T.atZero (PadicAlgCl p) (u i) ∈ field ℚ_[p] I) →
      ∃ A : OnTower Q.ground hv hw z S.b (S.a ^ 2), S.Matches A ∧
        ∀ c : ℕ, ∃ H ∈ 𝓝 l.zero, ∀ s : l.Multiple, s.tuple ∈ H → ∀ d : LocalData W z I s,
          Nonempty (Interpolation A c d) := by
  let := Fintype.ofFinite σ
  obtain ⟨b, f, hf, _⟩ := at_origin l.T u hu
  obtain ⟨A⟩ := Vertical.Family.law l.sectionAtZero ℂ_[p]
  let e := Fintype.equivFin (b.J ⊕ Fin P.a)
  obtain ⟨R⟩ := FormalExtension.primitive l.sectionAtZero e hf A
  obtain ⟨a, ha, E, h⟩ := exists_for_with_series_at U₀ z hu b f hf e R
  exact ⟨⟨b, f, hf, _, e, R, a, ha⟩, E, h⟩

end

open MvPowerSeries Projection.Geometry

variable [Finite σ] [Finite ρ] [Finite τ] {h : ℕ}

/-- One logarithm on the source for all the descended charts and all
levels and embeddings, with the same two blocks of variables. -/
def ArcSource.LogOn (S : ArcSource l u) (V : Values l.T τ) (z : ρ → l.T.R)
    (tor : Fin h ↪ τ) (lie : Fin h ↪ ρ ⊕ Fin P.a)
    (log : Fin h → MvPowerSeries (Fin h) k) : Prop :=
  ∀ {K : IntermediateField ℚ k} {I : Finset (PadicAlgCl p)} {R : ℕ}
    {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R} {B : Disk l.T ℂ_[p]}
    {T : Tower l.sectionAtZero u} {W : Patch T (PadicAlgCl p)}
    {hv : V.Fits B} {hw : Nested W B} {A : OnTower Q.ground hv hw z S.b (S.a ^ 2)},
    S.Matches A → ∀ {s : l.Multiple} {d : LocalData W z I s}
      {c : ℕ} (Y : Interpolation A c d) (ψ : k →+* ℂ) (n : ℕ),
    let α := ψ.comp Q.ground.F.val.toRingHom
    (∀ j, arcPoint α (Y.arc n) (.inl (.inr (lie j))) = 1) ∧
      ∀ j, subst (fun i => displacement α (Y.arc n) (.inr (tor i))) (MvPowerSeries.map ψ (log j)) =
        displacement α (Y.arc n) (.inl (.inr (lie j)))

/-- Pull back on the original chart before descending either block of series. -/
theorem ArcSource.section_log (S : ArcSource l u)
    {T₀ : l.φ.W.family.B k} {U₁ : ScalarChart (V := l.φ.W.family) T₀ τ}
    (M : U₁.Pullback l.sectionAtZero) (U₀ : M.values.Presentation u)
    (z : ρ → l.T.R) (tor : Fin h ↪ τ) (lie : Fin h ↪ ρ ⊕ Fin P.a)
    (het : (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away U₁.h))
      (fun i => (U₁.y (tor i)).val)).Etale) :
    ∃ log, S.LogOn M.values z tor lie log := by
  have hd : IsUnit (S.f M.d) := by
    rw [isUnit_iff_constantCoeff, S.inverse.origin]
    exact isUnit_iff_ne_zero.mpr M.regular
  obtain ⟨log, hlog⟩ := M.section_log tor het S.inverse hd S.primitive z
  refine ⟨log ∘ lie, ?_⟩
  intro K I R Q B T W hv hw A hA s d c Y ψ n
  obtain ⟨g, w, he, hg, hz⟩ := hA
  exact Y.arc_inputs U₀ S.inverse S.primitive he hg hz tor lie hd (log ∘ lie)
    (fun i => hlog (lie i)) ψ n

omit [CharZero k] in
/-- The native scalar chart has the prescribed number of torus entries. -/
theorem chart_arity (P : Projector G p) : P.a + (Vertical.model (target P)).dim = 2 * P.a := by
  have hm : (Vertical.model (target P)).dim = P.a := by
    exact_mod_cast (Vertical.model_dimension (target P)).symm.trans (target_dim P)
  rw [hm, two_mul]

omit [CharZero k] in
private theorem cast_etale {h n : ℕ} {A : Type} [CommRing A] [Algebra k A] (e : h = n)
    (z : Fin n → A) (he : (MvPolynomial.eval₂Hom (algebraMap k A) z).Etale) :
    (MvPolynomial.eval₂Hom (algebraMap k A) (fun i => z ((finCongr e) i))).Etale := by
  subst n
  exact he

/-- Use the scalar coordinates of the chosen torsion centre in their
native order. Étaleness is supplied by the construction of the spread. -/
theorem ArcSource.centre_log (S : ArcSource l u) {X : ScalarOpen l.φ.W.family}
    {N : ℕ} {K' L' : Type} [Field K'] [Field L']
    [Algebra (MvPolynomial (Fin P.a) X.C.R) K'] [Algebra K' L']
    (C₀ : TorusCharts.Centre (V := l.φ.W) X N K' L')
    (M : C₀.chart.Pullback l.sectionAtZero) (U₀ : M.values.Presentation u)
    (z : ρ → l.T.R) (lie : Fin (2 * P.a) ↪ ρ ⊕ Fin P.a) :
    ∃ log, S.LogOn M.values z (finCongr (chart_arity P).symm).toEmbedding lie log :=
  S.section_log M U₀ z (finCongr (chart_arity P).symm).toEmbedding lie
    (cast_etale (chart_arity P).symm (fun i => (C₀.chart.y i).val) C₀.chart_etale)

end
end SectionConjecture.LogBound.TorusExpansion
