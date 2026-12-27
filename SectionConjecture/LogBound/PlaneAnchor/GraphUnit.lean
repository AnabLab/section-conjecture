import SectionConjecture.LogBound.PlaneAnchor.CompareEndpoints
import SectionConjecture.LogBound.PlaneAnchor.Joins
import SectionConjecture.LogBound.PlaneAnchor.NormalizeCone
import SectionConjecture.LogBound.PlaneAnchor.PointTate
import SectionConjecture.LogBound.PlaneAnchor.PointTransport
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-!
# The graph unit in the full reduced incidence cone

For #2721, trperiod 1129–1155. The last attachment has incidence Q − P
after contraction of the joining line. Its negative connecting class reads
one on a path from Q to P. Use this class in the marked frame of the whole
reduced cone and then include the central panel in the Hom coinvariants.
The comparison with the uncontracted model retains its separate joining
line term F_J(j_Q) − F_J(j_P) in the central inclusion.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies
open SectionConjecture.LogBound.AbelianPanel

section Betti

variable {S : Scheme.{0}} {K : Cell (SFT S)} {C : SFT S}
    (g : K.plus (single (SFT.base S)) ⟶ single C)
    (d : Bool → (SFT.base S ⟶ C))
    (row : plus.inr K _ ≫ g = singleMap (d true) - singleMap (d false))
    (s : S.pt ℂ)

/-- The chosen coordinate is zero on all other rows. -/
theorem graph_other (K : Cell (SFT S)) (x : (single (SFT.base S)).HB s ℚ 0) :
    pullB s ℚ 0 (plus.inl K _) (pullB s ℚ 0 (-plus.snd K _) x) = 0 := by
  rw [pullB, pullB, ← pullS_comp_apply, Preadditive.comp_neg, plus.inl_snd, neg_zero,
    pullS_zero, LinearMap.zero_apply]

/-- The Betti column before restriction to the two endpoints. -/
def graphB : (single (SFT.base S)).HB s ℚ 0 →ₗ[ℚ] (cone g).HB s ℚ 1 :=
  (δB s ℚ g (zero_add 1)).comp (pullB s ℚ 0 (-plus.snd K _))

/-- Restrict the full cone along the final incidence row. -/
def lastRow :
    cone (singleMap (d true) - singleMap (d false)) ⟶ cone g :=
  coneMap _ _ (plus.inr K _) (𝟙 _) (row.trans (Category.comp_id _).symm)

/-- The signed entry restricts to the negative connecting coordinate. -/
theorem graph_last (c : ℚ) :
    pullB s ℚ 1 (lastRow g d row) (graphB g s (unitB s ℚ c)) =
      δB s ℚ (singleMap (d true) - singleMap (d false)) (zero_add 1) (unitB s ℚ (-c)) := by
  have h : pullB s ℚ 0 (plus.inr K _) (pullB s ℚ 0 (-plus.snd K _) (unitB s ℚ c)) =
      unitB s ℚ (-c) := by
    rw [pullB, pullB, ← pullS_comp_apply, Preadditive.comp_neg, plus.inr_snd,
      pullS_neg, pullS_id, LinearMap.neg_apply, LinearMap.id_apply, map_neg]
  exact (δS_pullS (SFT.anFunctor s) ℚ _ g (plus.inr K _) (𝟙 _)
    (row.trans (Category.comp_id _).symm) (zero_add 1) _).symm.trans (congrArg _ h)

variable (γ : Path ((SFT.markMap d).an s (SFT.markPt s Bool true))
    ((SFT.markMap d).an s (SFT.markPt s Bool false)))

/-- Evaluate a class of the reduced cone on the indicated Q-to-P path. -/
def endpointValue (v : (cone g).HB s ℚ 1) : ℚ :=
  let e := LinearEquiv.ofBijective (CompareEndpoints.comparison d s ℚ)
    ⟨CompareEndpoints.comparison_injective d s ℚ, CompareEndpoints.comparison_surjective d s ℚ⟩
  Betti.relValue ((SFT.markMap d).an s)
    (x := SFT.markPt s Bool true) (y := SFT.markPt s Bool false) γ
    (pairB s ℚ 1 (SFT.markMap d) (e.symm (pullB s ℚ 1 (lastRow g d row) v)))

/-- In particular the unit has value +1. No claim of injectivity of the
entire connecting map is needed. -/
theorem graph_value (c : ℚ) :
    endpointValue g d row s γ (graphB g s (unitB s ℚ c)) = c := by
  let e := LinearEquiv.ofBijective (CompareEndpoints.comparison d s ℚ)
    ⟨CompareEndpoints.comparison_injective d s ℚ, CompareEndpoints.comparison_surjective d s ℚ⟩
  let z := pullB s ℚ 1 (lastRow g d row) (graphB g s (unitB s ℚ c))
  obtain ⟨sq, h⟩ := compare_endpoints d
  exact ((h s ℚ).2.2 γ (e.symm z) (-c)
    ((e.apply_symm_apply z).trans (graph_last g d row s c))).trans (neg_neg c)

include γ row in
theorem graph_injective : Function.Injective (graphB g s) := by
  intro x y eq
  obtain ⟨a, rfl⟩ := (unitB s ℚ).surjective x
  obtain ⟨b, rfl⟩ := (unitB s ℚ).surjective y
  have h := congrArg (endpointValue g d row s γ) eq
  rw [graph_value, graph_value] at h
  exact congrArg _ h

end Betti

section Panels

variable {H : Hall} {K : Cell (SchFT H.A)} {C : SchFT H.A}
    (g : K.plus (single (SFT.base (Sp H.A))) ⟶ single C)
    (d : Bool → (SFT.base (Sp H.A) ⟶ C))
    (row : plus.inr K _ ≫ g = singleMap (d true) - singleMap (d false))
    (s : H.Mark)
    (γ : Path ((SFT.markMap d).an (H.seat (H.loc s)) (SFT.markPt (H.seat (H.loc s)) Bool true))
      ((SFT.markMap d).an (H.seat (H.loc s)) (SFT.markPt (H.seat (H.loc s)) Bool false)))

/-- The connecting map in the same de Rham cone. -/
def graphDelta :
    (K.plus (single (SFT.base (Sp H.A)))).HN 0 →ₗ[H.A] (cone g).HN 1 where
  __ := coneδ (Geo.N H.A) g (zero_add 1)
  map_smul' := coneδ_smul _ H.A g (zero_add 1)

/-- Pull the normalized point unit to the signed last factor and take
its connecting class in the full cone. -/
def graphN (j : Unit) : (cone g).HN 1 :=
  graphDelta g (pullN 0 (-plus.snd K _)
    ((Along.singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))).pullN 0 (fieldUnit H j)))

variable {i c : Type} [Fintype i] [DecidableEq i] [Fintype c] [DecidableEq c]
    (hk : Compatible (K.plus (single (SFT.base (Sp H.A)))))
    (hc : Compatible (single C)) (hg : Compatible (cone g))
    {k : Marking H i (K.plus (single (SFT.base (Sp H.A)))) 0}
    {b : Basis i H.A ((K.plus (single (SFT.base (Sp H.A)))).HN 0)}
    {V : Panel 2 H i} (hv : k.DefinesPeriodFrame b V)
    {m : Marking H c (cone g) 1} {B : Basis c H.A ((cone g).HN 1)}
    {C₀ : Panel 2 H c} (hm : m.DefinesPeriodFrame B C₀)

include row γ hk hc hg hv hm

/-- A single panel injection with the Betti and de Rham columns of the
signed final incidence coordinate, in the prescribed central frame. -/
theorem graph_unit :
    ∃ u : (Panel.tate 2 H 0).Map C₀, u.Mono ∧
      Expresses u.dR (graphN g) B ∧
      ∀ t, Expresses u.β (fun _ : Unit =>
        graphB g (H.seat (H.loc t)) (unitB (H.seat (H.loc t)) ℚ 1)) (m.b t) := by
  have := MarkedGeneratorLaws.holds
  have := ArtinKit.assembled
  obtain ⟨ht, a, e, hp, hb, he⟩ :=
    point_tate H (fun h _ _ l r q => point_transport h 2 l r q)
  obtain ⟨p, pd, pb⟩ := MarkedGeneratorLaws.panel_map ht hk hp hv (-plus.snd K _)
  obtain ⟨q, qd, qb⟩ := MarkedGeneratorLaws.panel_delta hk hc hg hv hm (zero_add 1)
  have betti (t : H.Mark) :
      Expresses (q.comp p).β (graphB g (H.seat (H.loc t)) ∘ a.b t) (m.b t) :=
    ((pb t).map (δB (H.seat (H.loc t)) ℚ g (zero_add 1))).trans (qb t)
  refine ⟨q.comp p, ?_, ?_, fun t => ?_⟩
  · exact (mulVec_injective_iff_of_expresses (betti s)).mpr
      (graph_injective g d row (H.seat (H.loc s)) γ)
  · refine ((pd.map (graphDelta g)).trans qd).congr_left fun j => ?_
    rw [Function.comp_apply, he j]
    rfl
  · refine (betti t).congr_left fun j => ?_
    rw [Function.comp_apply, hb t, pointBetti_apply]

variable {y r a : Type} [DecidableEq y] [Fintype y] [DecidableEq r] [Fintype r]
    [DecidableEq a] [Fintype a] {Y : Panel 2 H y} {R : Panel 2 H r} {A : Panel 2 H a}

/-- Include the central graph line in Y itself. Neither of the maps to
the relative quotient R is used to construct this line. -/
theorem graph_unit_inclusion (span : SpanMaps C₀ Y R A) :
    ∃ (u : (Panel.tate 2 H 0).Map C₀) (v : (Panel.tate 2 H 0).Map Y),
      u.Mono ∧ Expresses u.dR (graphN g) B ∧
      (∀ t, Expresses u.β (fun _ : Unit =>
        graphB g (H.seat (H.loc t)) (unitB (H.seat (H.loc t)) ℚ 1)) (m.b t)) ∧
      v = span.includeC.comp u ∧ v.Mono ∧
      v.β = span.includeC.β * u.β ∧ v.dR = span.includeC.dR * u.dR := by
  obtain ⟨u, mono, dr, betti⟩ := graph_unit g d row s γ hk hc hg hv hm
  exact ⟨u, span.includeC.comp u, mono, dr, betti, rfl,
    Panel.Map.mono_comp span.monoC mono, rfl, rfl⟩

end Panels

end

end SectionConjecture.LogBound.PlaneAnchor.Relative
