import SectionConjecture.LogBound.Preparation

/-!
# The fixed projection of §11

There are two fields at a centre. The geometric graph, over the
algebraic closure of ℚ, gives the specialization bound. The action on
division points uses the arithmetic graph, over a fixed number field.
All automorphisms below are field automorphisms with no continuity
condition. Only their action on algebraic extensions of the graph
field is used.
-/

open Filter SAV CategoryTheory AlgebraicGeometry IntermediateField

namespace SectionConjecture.LogBound

open AV

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- Finite-level translation assertion of Proposition 11.1
(`prop:kummer2`). We keep the action trivial on the entire 2-power
torsion, including levels beyond the chosen division point. -/
def TranslationFloor {F : Type} [Field F] [Algebra F ℂ_[p]] (A : AbVar F)
    (L : IntermediateField F ℂ_[p]) (P : A.Point ℂ_[p]) (s : ℕ) : Prop :=
  ∀ n : ℕ, (∃ Q : A.Point ℂ_[p], (2 ^ n : ℕ) • Q = P) ∧
    ∀ Q τ : A.Point ℂ_[p], (2 ^ n : ℕ) • Q = P → (2 ^ n : ℕ) • τ = 0 →
      ∃ σ : ℂ_[p] ≃ₐ[F] ℂ_[p], (∀ z ∈ L, σ z = z) ∧
        (∀ l : ℕ, ∀ R : A.Point ℂ_[p], (2 ^ l : ℕ) • R = 0 → A.map σ.toAlgHom R = R) ∧
        A.map σ.toAlgHom Q = Q + (2 ^ s : ℕ) • τ

namespace Counterexample.Coordinates

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {w : Counterexample G U m y} {c : w.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}

/-- A fixed algebraic projection defined over algebraic numbers, with
its target descended to a number field in the chosen embedding. -/
structure Projector (G : AbVar k) (p : ℕ) [Fact p.Prime] [Algebra k (PadicAlgCl p)] where
  F : IntermediateField ℚ ℂ_[p]
  [finite : FiniteDimensional ℚ F]
  A : AbVar F
  a : ℕ
  dim : topologicalKrullDim A.sch.left = (a : WithBot ℕ∞)
  incl : F →+* k
  compatible : ∀ r : F, algebraMap k ℂ_[p] (incl r) = (r : ℂ_[p])
  morphism : G.sch.left ⟶ A.sch.left
  «over» : morphism ≫ A.sch.hom = G.sch.hom ≫ Spec.map (CommRingCat.ofHom incl)
  point : G.Point ℂ_[p] →+ A.Point ℂ_[p]
  surj : Function.Surjective point
  interp : ∀ v, (Additive.toMul (point v)).left = (Additive.toMul v).left ≫ morphism

attribute [instance] Projector.finite

/-- Include the coefficients of the map in the chosen source coordinates.
This field can be larger than the field defining the target. -/
structure Projection (G : AbVar k) (p : ℕ) [Fact p.Prime] [Algebra k (PadicAlgCl p)]
    extends Projector G p where
  constants : IntermediateField F ℂ_[p]
  [finiteConstants : FiniteDimensional F constants]

attribute [instance] Projection.finiteConstants

namespace Prepared

variable (d : c.Prepared u)

/-- Function field of the arithmetic image graph. -/
def arithmetic (π : Projection G p) (j : ℕ) : IntermediateField π.F ℂ_[p] :=
  π.constants ⊔ (adjoin (adjoin π.F (Set.range d.model.centres.base))
    (Set.range (d.model.centres.point j))).restrictScalars π.F

def projected (π : Projection G p) (j : ℕ) : π.A.Point ℂ_[p] :=
  π.point (G.map (d.model.graph j).val (d.abelian j))

/-- Dimension at specializations. It suffices to have a positive
multiple of the point in the image of a morphism from a variety
of dimension a, compatibly with the cyclic group law. -/
def BoundedAt (a j : ℕ) : Prop :=
  ∀ b : G.Point k, image (d.abelian j) ⤳ image b → cyclicDim b ≤ (a : WithBot ℕ∞)

structure ModelAt (π : Projection G p) (j : ℕ) : Prop where
  bounded : d.BoundedAt π.a j
  descent : ∃ P : π.A.Point (d.arithmetic π j),
    π.A.map (d.arithmetic π j).val P = d.projected π j

structure Suitable (π : Projection G p) (j s : ℕ) : Prop extends d.ModelAt π j where
  translations : TranslationFloor π.A (d.arithmetic π j) (d.projected π j) s

/-- Equivalent subpower bound in Proposition 11.1. The dyadic scale
can be used since the later scale is a fixed positive power of it up
to a bounded factor. -/
def SmallIndex (s : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, (2 : ℝ) ^ s j ≤ (d.model.centres.scale j : ℝ) ^ ε

def Choices : Prop :=
  ∃ (N : ℕ) (π : Fin N → Projection G p) (s : ℕ → ℕ), d.SmallIndex s ∧
    ∀ᶠ j in atTop, ∃ i : Fin N, d.Suitable (π i) j (s j)

/-- The same projection works at arbitrarily large indices. The use of
`Frequently` permits intersecting with any later eventual condition. -/
structure Fixed where
  π : Projection G p
  s : ℕ → ℕ
  small : d.SmallIndex s
  good : ∃ᶠ j in atTop, d.Suitable π j (s j)

variable {d}

theorem Choices.fix (hc : d.Choices) : Nonempty d.Fixed := by
  obtain ⟨N, π, s, hs, h⟩ := hc
  obtain ⟨i, hi⟩ := frequently_exists.mp h.frequently
  exact ⟨⟨π i, s, hs, hi⟩⟩

variable [IsAlgClosed k]

/-- The lower dimension bound in §11 follows from specialization to an
algebraic point of the *original* locus. -/
theorem Fixed.dimension (f : d.Fixed) : m ≤ f.π.a := by
  obtain ⟨j, hj, hv⟩ := (f.good.and_eventually d.valid).exists
  obtain ⟨b, hb, hyb⟩ := Chart.algebraic_point w.locallyClosed _ hv.1
  exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp
    ((w.uniform b hb).trans (hj.bounded b hyb)))

/-- The projection step after Proposition 11.1. The only algebraic
input to this estimate is that the projected data are algebraic over
the original joint field with at most a extra coordinates. -/
theorem Fixed.projected_small (f : d.Fixed) (T : IntermediateField k (PadicAlgCl p))
    (extra : Fin f.π.a → PadicAlgCl p)
    (h : ∀ v ∈ T, IsAlgebraic (adjoin (adjoin k (Set.range c.tuple)) (Set.range extra)) v) :
    Algebra.trdeg k T < ((2 * f.π.a : ℕ) : Cardinal) :=
  projected_trdeg_lt extra c.small f.dimension h

end Prepared
end Counterexample.Coordinates
end
end SectionConjecture.LogBound
