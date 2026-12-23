import Mathlib.Algebra.AlgebraicCard
import OAI.NumberTheory.Transcendence.Geo.RET.Removal
import SectionConjecture.Inputs.AbelianZP
import SectionConjecture.AbelianVarieties.Subvariety.Relative

/-!
# Generic sequences in abelian varieties

The first reduction of §2 of *The Abelian Zilber–Pink Conjecture*
uses the countability of the algebraic numbers to pass from density
to a sequence avoiding each fixed proper closed subset.
-/

open SAV

namespace SectionConjecture.Phase2

open AV

/-- In §2 of *The Abelian Zilber–Pink Conjecture*, a sequence in `X` is generic if it
eventually avoids every proper closed subset of `X`. Membership in `X` is stated separately. -/
def ZariskiGeneric {k : Type} [Field k] {G : AbVar k}
    (X : Set G.sch.left) (x : ℕ → G.Point k) : Prop :=
  ∀ Z : Set G.sch.left, IsClosed Z → ¬ X ⊆ Z → ∀ᶠ n in Filter.atTop, image (x n) ∉ Z

/-- Genericity persists under passage to a subsequence, as used in §2,
`prop:sequence-implies-nondensity`, when fixing the codimension. -/
theorem ZariskiGeneric.comp {k : Type} [Field k] {G : AbVar k}
    {X : Set G.sch.left} {x : ℕ → G.Point k} (hx : ZariskiGeneric X x)
    {f : ℕ → ℕ} (hf : StrictMono f) : ZariskiGeneric X (x ∘ f) :=
  fun Z hZ hXZ => hf.tendsto_atTop.eventually (hx Z hZ hXZ)

/-- The first step of §2, `prop:sequence-implies-nondensity` (lines 246–251, 259–260).
Density gives a generic sequence in `X` together with the abelian subvarieties witnessing
the strict codimension bound and division-hull membership. -/
theorem exists_generic_highCodimension {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] (G : AbVar k) (X : Set G.sch.left) (hc : IsClosed X)
    (hi : IsIrreducible X) (hd : X ⊆ closure (Inputs.highCodimension G X)) :
    ∃ (x : ℕ → G.Point k) (B : ℕ → Subvariety G), (∀ i, image (x i) ∈ X) ∧
      ZariskiGeneric X x ∧ (∀ i, (B i).dim + topologicalKrullDim X < G.dim) ∧
      (∀ i, (B i).inDivisionHull (x i)) := by
  have : Countable k := Set.countable_univ_iff.mp <|
    (Algebraic.countable ℚ k).mono fun z _ => Algebra.IsAlgebraic.isAlgebraic z
  have := G.sch.hom.firstCountableTopology
  have hη := hi.isGenericPoint_genericPoint hc
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp (hd hη.mem)
  choose x hx hX B hdim hdiv using hz
  refine ⟨x, B, hX, ?_, hdim, hdiv⟩
  intro Z hZ hXZ
  have hηZ : hi.genericPoint ∉ Z := mt (hη.mem_closed_set_iff hZ).mp hXZ
  filter_upwards [hlim.eventually_mem (hZ.compl_mem_nhds hηZ)] with i hiZ
  rwa [hx]

end SectionConjecture.Phase2
