import SectionConjecture.LogBound.PlaneAnchor.ComponentBasis
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Point.LocalFamily
import OAI.NumberTheory.Transcendence.Geo.An.Set
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-!
# A dual basis on the normalization component away from the nodes

The two loop inputs are specialized to this curve. Supply the duality and
avoidance fields of the marked loop construction. No marking of the smoothing
is used to produce the component basis.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry Module OAI.NumberTheory.Transcendence Analytic Betti

local notation "sℂ" => Sp.pt (RingHom.id ℂ)

/-- Delete exactly the prescribed finite set of complex points. -/
theorem component_open (C : SchFT ℂ) {S : Set C.ratPt} (hS : S.Finite) :
    ∃ U : C.X.Opens, ∀ z : C.ratPt, z.val.support ∈ U ↔ z ∉ S := by
  let := hS.fintype
  let T : Set C.X := ⋃ i : S, {i.val.val.support}
  have hc : IsClosed T := isClosed_iUnion_of_finite fun i => SFT.ratPt_closed i.val
  refine ⟨⟨Tᶜ, hc.isOpen_compl⟩, fun z => ?_⟩
  change z.val.support ∉ T ↔ z ∉ S
  apply not_congr
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    have he : z = i.val := C.support_injective hi
    exact he.symm ▸ i.property
  · intro hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, rfl⟩

/-- The same index set both computes the rational rank of the complete
component and gives the identity block over the integers. -/
theorem component_basis [Cell.HBFinite] (C : SchFT ℂ) [Smooth C.π] [IsProjective C.π]
    [PathConnectedSpace C.ratPt] (hd : ∀ x, C.π.rdim x = 1)
    (dual : ∀ (x : C.ratPt) {n : ℕ}
      (b : Basis (Fin n) ℚ ((Cell.single C).HB sℂ ℚ 1)),
      (Cell.single C).IntegralBasis sℂ 1 b → ∀ v : Fin n → ℤ,
      ∃ p : Path x x, ∀ i, loopValue p (Cell.singleB sℂ ℚ 1 C (b i)) = (v i : ℚ))
    (avoid : ∀ (U : C.X.Opens),
      Set.Finite {z : C.ratPt | z.val.support ∉ U} →
      ∀ (x : (C.openSub U).ratPt)
        (p : Path ((C.openImm U).pt x) ((C.openImm U).pt x)),
      ∃ (q : Path x x) (g : ℝ → (C.openSub U).ratPt),
        SmoothOn g (Set.Icc 0 1) ∧ (∀ t : unitInterval, g t = q t) ∧
          p.Homotopic (q.map ((C.openImm U).an sℂ).continuous))
    {S : Set C.ratPt} (hS : S.Finite) :
    ∃ n : ℕ, finrank ℚ ((Cell.single C).HB sℂ ℚ 1) = n ∧
      ∃ A : ComponentBasis (Fin n) S, ∀ i, ∃ g : ℝ → C.ratPt,
        SmoothOn g (Set.Icc 0 1) ∧ ∀ t : unitInterval, g t = A.q i t := by
  obtain ⟨U, hU⟩ := component_open C hS
  have hf : Set.Finite {z : C.ratPt | z.val.support ∉ U} :=
    hS.subset fun z hz => by
      by_contra h
      exact hz ((hU z).mpr h)
  let a := (C.openImm U).an sℂ
  have ha (y : (C.openSub U).ratPt) : a y ∉ S :=
    (hU _).mp ((SFT.mem_range_openImm U _).mp ⟨y, rfl⟩)
  have hdim (z : C.ratPt) : 0 < cdim z := by
    rw [C.π.cdim_an, hd]
    exact zero_lt_one
  have hrange : (Set.range a)ᶜ = {z : C.ratPt | z.val.support ∉ U} := by
    ext z
    exact not_congr (SFT.mem_range_openImm U z)
  have dense := (paths_removal hdim a ((C.openImm U).isOpenEmbedding_an sℂ).isEmbedding.isInducing
    (by rw [hrange]; exact hf.countable)).1
  obtain ⟨x⟩ := dense.nonempty
  obtain ⟨n, b, hb⟩ := (Cell.single C).exists_integralBasis sℂ 1
  let P := fun q : unitInterval → C.ratPt => ∃ g : ℝ → C.ratPt,
    SmoothOn g (Set.Icc 0 1) ∧ ∀ t : unitInterval, g t = q t
  have move (p : Path (a x) (a x)) :
      ∃ q : Path (a x) (a x), (∀ t, q t ∉ S) ∧ P q ∧ p.Homotopic q := by
    obtain ⟨q, g, hg, ht, hq⟩ := avoid U hf x p
    have hr (y : (C.openSub U).ratPt) : SmoothAt a y := (C.openImm U).regAt_pt y
    refine ⟨q.map a.continuous, fun t => ha (q t), ?_, hq⟩
    exact ⟨a ∘ g, fun {t} h => (hr (g t)).comp (hg h), fun t => congrArg a (ht t)⟩
  obtain ⟨A, hA, _⟩ := component_basis_at C sℂ b hb S (a x) (ha x) P (dual (a x) b hb) move
  exact ⟨n, by rw [finrank_eq_card_basis b, Fintype.card_fin], A, hA⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
