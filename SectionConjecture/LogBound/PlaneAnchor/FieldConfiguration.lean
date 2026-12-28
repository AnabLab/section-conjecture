import SectionConjecture.LogBound.PlaneAnchor.PointedAxes
import SectionConjecture.LogBound.PlaneAnchor.NodeField
import SectionConjecture.LogBound.PlaneAnchor.FiniteOrbit

/-!
# The labelled plane configuration over the function field

Step I.1 of piece I of input 1 (`Prefix`, #2920; C2.1–C2.16 of #2721). Over a field `K`
inside `ℂ`, take the pointed curve through `p` and `q` (`PointedModel.exists_model`), its
plane projection with the chart equations (`exists_pointed_equations`), and a finite
extension `E` of `K` inside `ℂ` over which every node of the projection is rational
(`split_finite_orbit`). On `E`-points the two branches of every node are then ordered
(`ordered_lifts`). In the application `K` is the function field of the chart and `X` the
whole base change of the abelian variety, with `p = 0` and `q` the generic point; the
primitive element of `E` gives the étale cover of the chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry CategoryTheory JoiningSection OAI.NumberTheory.Transcendence.Groups
open Nodes RowSelection

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]

/-- The pointed curve, its plane projection and the ordered branches of all nodes over one
finite extension `E ⊆ ℂ`, at the embedding `algebraMap K ℂ`. -/
theorem field_configuration (X : SchFT K) [Smooth X.π] [IsProjective X.π]
    (m : ℕ) (hm : ∀ x, X.π.rdim x = m) (hpos : 1 ≤ m) {p q : X.ratPt} (hne : p ≠ q)
    [PathConnectedSpace (X.pt (Sp.pt (algebraMap K ℂ)))]
    (avoid : ∀ {κ : Type} [Fintype κ] {T : Type} [Preaffine T] [Affine T]
      {Z : Set T} (_ : ZConstructible Z) {m : ℕ} (_ : zdim Z < m)
      (A : T → Matrix (Fin m) κ ℂ) (_ : ∀ i j, Regular fun t => A t i j)
      (_ : ∀ t ∈ Z, Function.Surjective (A t).mulVec),
      ∃ U : Set (κ → ℂ), ZOpen U ∧ U.Nonempty ∧
        ∀ u ∈ U, ∀ t ∈ Z, (A t).mulVec u ≠ 0)
    {n : ℕ} (hn : 7 ≤ n) :
    ∃ M : PointedModel X p q n,
      letI := Fintype.ofFinite M.sectionJ.ι
      let b := SFT.cart M.C (Sp.map (algebraMap K ℂ))
      letI : Fintype (M.sectionJ.baseChange b).ι := inferInstanceAs (Fintype M.sectionJ.ι)
      ∃ (c d : (Fin n → M.sectionJ.ι) → K)
        (hX : (M.sectionJ.L ^ n).Generates (M.sectionJ.axisPair c d))
        (hP : (M.sectionJ.L ^ n).Generates (M.sectionJ.planeTriple c d))
        (E : IntermediateField K ℂ),
        FiniteDimensional K E ∧ IsFinite (axisMap hX).hom ∧ IsFinite (planeMap hP).hom ∧
        HasChartEquations hX hP ∧
        Tests (M.sectionJ.baseChange b) (algebraMap K ℂ ∘ c) (algebraMap K ℂ ∘ d) ∧
        Vertical (M.sectionJ.baseChange b) (algebraMap K ℂ ∘ c) (algebraMap K ℂ ∘ d) ∧
        ∃ (u : Bool → Label (M.sectionJ.baseChange_plane_generates c d b hP) →
            SourcePoint E M.C)
          (v : Label (M.sectionJ.baseChange_plane_generates c d b hP) →
            (PSpace.rel (Fin 3) (Sp K)).pt (Sp.pt (algebraMap K E))),
          (∀ i e, readPoint b E (u i e) = branch _ i e) ∧
          (∀ i e, fieldImage hP E (u i e) = v e) ∧ Function.Injective v ∧
          ∀ e y, fieldImage hP E y = v e → ∃! i, u i e = y := by
  obtain ⟨M⟩ := PointedModel.exists_model (n := n) m hm hpos hne (by omega)
  let _ := Fintype.ofFinite M.sectionJ.ι
  refine ⟨M, ?_⟩
  intro b
  let _ : Fintype (M.sectionJ.baseChange b).ι := inferInstanceAs (Fintype M.sectionJ.ι)
  have : Smooth (M.C.baseChange (Sp.map (algebraMap K ℂ))).π := b.smooth_π
  have : IsProjective (M.C.baseChange (Sp.map (algebraMap K ℂ))).π :=
    MorphismProperty.of_isPullback (P := @IsProjective) b.pb inferInstance
  have hd : ∀ z, (M.C.baseChange (Sp.map (algebraMap K ℂ))).π.rdim z = 1 :=
    fun z => (b.rdim_π z).trans (M.dim _)
  obtain ⟨c, d, hX, hP, fX, fP, T, V, -, eqs⟩ := PointedModel.exists_pointed_equations M b avoid hn
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨E, fin, split⟩ := split_finite_orbit M.C (locus hP (algebraMap K ℂ))
    (locus_finite hP b hd T) (fun τ x hx => locus_stable hP τ x hx)
  obtain ⟨u, v, h1, h2, h3, h4⟩ := ordered_lifts hP b E split T
  exact ⟨c, d, hX, hP, E, fin, fX, fP, eqs, T, V, u, v, h1, h2, h3, h4⟩

end SectionConjecture.LogBound.PlaneAnchor
