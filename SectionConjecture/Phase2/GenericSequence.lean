import Mathlib.Algebra.AlgebraicCard
import OAI.NumberTheory.ShaAV.Pow.Points
import OAI.NumberTheory.Transcendence.Geo.RET.Removal
import SectionConjecture.AbelianVarieties.Cyclic
import SectionConjecture.Inputs.AbelianZP
import SectionConjecture.AbelianVarieties.Subvariety.Relative

/-!
# Generic sequences in abelian varieties

The first reduction of §2 of *The Abelian Zilber–Pink Conjecture*
uses the countability of the algebraic numbers to pass from density
to a sequence avoiding each fixed proper closed subset. We then choose
torsion cosets of constant dimension so that each point avoids all
earlier cosets.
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

/-- In §2, `prop:sequence-implies-nondensity`, genericity forces eventual avoidance
of each proper torsion coset, since its intersection with `X` is proper and closed. -/
theorem ZariskiGeneric.eventually_notMem_torsionCoset {k : Type} [Field k] {G : AbVar k}
    {X : Set G.sch.left} {x : ℕ → G.Point k} (hx : ZariskiGeneric X x)
    (hn : NoProperTorsionCoset G X) (C : TorsionCoset G) (hC : C.B.dim < G.dim) :
    ∀ᶠ i in Filter.atTop, x i ∉ C.points := by
  obtain ⟨y, hy, hyC⟩ := hn C hC
  have hmem (z : G.Point k) :
      image z ∈ (shift C.τ).left ⁻¹' C.B.carrier ↔ z ∈ C.points := by
    rw [Set.mem_preimage, shift_image]
    rfl
  have hZ := C.B.closed.preimage (shift C.τ).left.continuous
  exact (hx _ hZ (fun h => hyC ((hmem y).mp (h hy)))).mono fun i hi =>
    mt (hmem (x i)).mpr hi

/-- The choice of a translate in §2, `prop:sequence-implies-nondensity`, line 259.
Multiplication by a positive integer is surjective on the points of `B.variety`. -/
theorem exists_torsionCoset_of_inDivisionHull {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {B : Subvariety G} {x : G.Point k} (hx : B.inDivisionHull x) :
    ∃ C : TorsionCoset G, C.B = B ∧ x ∈ C.points := by
  refine (B.inDivisionHull_iff ?_ x).mp hx
  intro n hn b hb
  obtain ⟨z, rfl⟩ := (B.range_embed b).mpr hb
  obtain ⟨y, rfl⟩ := PowAPI.surj B.variety k hn z
  exact ⟨B.embed y, (B.range_embed _).mp ⟨y, rfl⟩, (map_nsmul B.embed n y).symm⟩

/-- The generic points and torsion cosets of fixed dimension in §2,
`prop:sequence-implies-nondensity` (lines 246–251, 259–261). Avoidance of earlier
cosets makes both the points and the translates pairwise distinct. -/
structure ExceptionalSequence {k : Type} [Field k] {G : AbVar k}
    (X : Set G.sch.left) (x : ℕ → G.Point k) (C : ℕ → TorsionCoset G) (d : ℕ) : Prop where
  mem : ∀ i, image (x i) ∈ X
  generic : ZariskiGeneric X x
  mem_coset : ∀ i, x i ∈ (C i).points
  dim_eq : ∀ i, (C i).B.dim = d
  codim : (d : WithBot ℕ∞) + topologicalKrullDim X < G.dim
  avoid : ∀ i j, i < j → x j ∉ (C i).points

/-- The conditions in §2, `prop:sequence-implies-nondensity`, persist under further
extraction, with the same dimension. -/
theorem ExceptionalSequence.comp {k : Type} [Field k] {G : AbVar k}
    {X : Set G.sch.left} {x : ℕ → G.Point k} {C : ℕ → TorsionCoset G} {d : ℕ}
    (h : ExceptionalSequence X x C d) {f : ℕ → ℕ} (hf : StrictMono f) :
    ExceptionalSequence X (x ∘ f) (C ∘ f) d :=
  ⟨fun i => h.mem (f i), h.generic.comp hf, fun i => h.mem_coset (f i),
    fun i => h.dim_eq (f i), h.codim, fun i j hij => h.avoid (f i) (f j) (hf hij)⟩

/-- Extraction of the torsion cosets in §2, `prop:sequence-implies-nondensity`
(lines 259–261). Among the indices of a recurring dimension, choose each successive
index large enough to avoid every previously chosen translate. -/
theorem exists_exceptionalSequence {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] (G : AbVar k) (X : Set G.sch.left) (hc : IsClosed X)
    (hi : IsIrreducible X) (hn : NoProperTorsionCoset G X)
    (hd : X ⊆ closure (Inputs.highCodimension G X)) :
    ∃ x C d, ExceptionalSequence X x C d := by
  obtain ⟨x, B, hX, hx, hdim, hdiv⟩ := exists_generic_highCodimension G X hc hi hd
  choose C hB hC using fun i => exists_torsionCoset_of_inDivisionHull (hdiv i)
  have hX₀ : 0 ≤ topologicalKrullDim X := by
    have : IrreducibleSpace X := isIrreducible_iff_irreducibleSpace.mp hi
    exact Order.krullDim_nonneg_iff.mpr
      ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩⟩
  have hlt (i : ℕ) : (B i).dim < G.dim :=
    (le_add_of_nonneg_right hX₀).trans_lt (hdim i)
  have hnat (A : AbVar k) : ∃ n : ℕ, (n : WithBot ℕ∞) = A.dim :=
    ⟨_, A.toTC.finrank_tangentSpace_eq_dim⟩
  obtain ⟨D, hD⟩ := hnat G
  have hfinite : ∀ᶠ i in Filter.atTop, ∃ d ∈ Finset.range D, (B i).dim = d := by
    refine Filter.Eventually.of_forall fun i => ?_
    obtain ⟨d, he⟩ := hnat (B i).variety
    rw [(B i).variety_dim] at he
    refine ⟨d, Finset.mem_range.mpr ?_, he.symm⟩
    exact ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp
      (he.trans_lt ((hlt i).trans_eq hD.symm)))
  obtain ⟨d, _, hfreq⟩ := (Filter.frequently_exists_finset _).mp hfinite.frequently
  have havoid (i : ℕ) : ∀ᶠ j in Filter.atTop, i < j ∧ x j ∉ (C i).points := by
    refine (Filter.eventually_gt_atTop i).and (hx.eventually_notMem_torsionCoset hn (C i) ?_)
    rw [hB]
    exact hlt i
  obtain ⟨f, hf, hav⟩ := exists_seq_of_forall_finset_exists (fun i => (B i).dim = d)
    (fun i j => i < j ∧ x j ∉ (C i).points) fun s _ =>
      (hfreq.and_eventually ((Filter.eventually_all_finset s).mpr fun i _ => havoid i)).exists
  have hmono : StrictMono f := fun i j hij => (hav i j hij).1
  refine ⟨x ∘ f, C ∘ f, d, fun i => hX (f i), hx.comp hmono, fun i => hC (f i),
    fun i => by rw [Function.comp_apply, hB, hf], ?_, fun i j hij => (hav i j hij).2⟩
  rw [← hf 0]
  exact hdim _

end SectionConjecture.Phase2
