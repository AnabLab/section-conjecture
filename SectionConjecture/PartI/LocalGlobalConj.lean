import SectionConjecture.PartI.Restriction
import SectionConjecture.PartI.ArithmeticGroups
import SectionConjecture.NumberField.OddDecomposition

/-!
# Two steps of the local-global principle for geometrically abelian sections

Draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.144–154): "Over a number field two such sections
conjugate at every permitted place are globally conjugate." Write `Δ` for the geometric
fundamental group and `Δ'` for the closure of its commutator subgroup. The proof of this
principle (`exists_conj_of_forall_odd_conj` in `PartI/Main.lean`) uses two general steps.

* `exists_conj_apply_of_forall_odd_conj`, the Chebotarev step: suppose two continuous maps
  `u v : G' → π₁(X)` on an open subgroup `G'` of `G_K` are conjugate modulo `Δ'` by a geometric
  element on the decomposition group of each place over an odd prime. Then at each element of
  `G'` they are conjugate modulo `Δ'` by a geometric element, which may depend on the element.
  The elements where this holds form a closed set, and the decomposition groups at these places
  are dense.
* `AdicSystem.exists_coboundary_of_eq_zero_on_ker`, the scalar argument of draft Lemma 8.1
  (`lem:avoid`, l.60–66): a continuous cocycle with values in one of the rational `p`-adic
  representations of an `AdicSystem` that vanishes on the closed kernel of the action is a
  coboundary, because of the homothety in the image (Sah's argument).
-/

namespace SectionConjecture.PartI

namespace AdicSystem

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **The scalar argument of draft Lemma 8.1** (`lem:avoid`, cutjoint.tex l.62–66: "if zero,
the class would inflate from the image on `T_l A_*`. This image contains a central scalar
`a ≠ 1` … so rational first cohomology on this image is zero"). A continuous cocycle with values
in the rational `p`-adic representation of an `AdicSystem`, which vanishes at every element
acting trivially, is a coboundary. The elements acting trivially form a closed subgroup, in
general not open.

Otherwise the class is detected on all of `G` (`Detected`). The restriction argument
(`exists_subgroups`) then gives a subgroup `H` of `G` and a subgroup of infinite index of `H`
that contains all of `H`, which is absurd. -/
theorem exists_coboundary_of_eq_zero_on_ker (T : AdicSystem G) (p : Nat.Primes)
    (z : G → AdicSpace p (T.dim p)) (hz : Continuous z)
    (hadd : ∀ g h, z (g * h) = z g + T.ρ p g (z h)) (hker : ∀ g, T.ρ p g = 1 → z g = 0) :
    ∃ v, ∀ g, z g = T.ρ p g v - v := by
  by_contra hn
  obtain ⟨H, hH⟩ := T.exists_subgroups (fun _ : Unit ↦ Set.univ)
    fun _ ↦ ⟨p, z, hz, hadd, hn, fun g _ ↦ hker g⟩
  obtain ⟨N, hN, hmem⟩ := hH ()
  rw [show N = ⊤ from eq_top_iff.mpr fun g _ ↦ hmem g trivial] at hN
  exact hN inferInstance

end AdicSystem

open ValuationSubring

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- **Pointwise conjugacy from conjugacy at the odd places** (draft Lemma 8.2, `lem:graph`,
cutjoint.tex l.144–149: "two such sections conjugate at every permitted place … A nonzero
rational class in some component would be detected on a Chebotarev set"). Write `Δ'` for the
closure of the commutator subgroup of the geometric fundamental group. Let `u` and `v` be
continuous maps from an open subgroup `G'` of `G_K` to `π₁(X)`. Suppose that at each place `V`
of `K̄` over an odd prime, some geometric `a` satisfies `u(g) ≡ a v(g) a⁻¹` modulo `Δ'` for
`g ∈ G' ∩ D_V`. Then at each `g ∈ G'` some geometric `a`, depending on `g`, satisfies
`u(g) ≡ a v(g) a⁻¹` modulo `Δ'`.

The elements of `G'` with such an `a` form a closed set: it is the projection of a closed subset
of `G' × π₁(X)`, and `π₁(X)` is compact. It contains the intersection of `G'` with the union of
the decomposition groups at the odd places. This intersection is dense in `G'`, since `G'` is
open and the union is dense in `G_K` by the Chebotarev density theorem
(`dense_odd_decomposition`). -/
theorem exists_conj_apply_of_forall_odd_conj [NumberField K] (G' : OpenSubgroup (GK K F))
    (u v : G' → Pi1 K F) (hu : Continuous u) (hv : Continuous v)
    (hloc : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      ∃ a ∈ (pi1Res K F).ker, ∀ g : G', (g : GK K F) ∈ decompositionSubgroup K V →
        u g * (a * v g * a⁻¹)⁻¹ ∈
          (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (g : G') : ∃ a ∈ (pi1Res K F).ker, u g * (a * v g * a⁻¹)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have := compactSpace_pi1 K F
  set Δ := (pi1Res K F).ker
  set D' := (⁅Δ, Δ⁆ : Subgroup (Pi1 K F)).topologicalClosure
  let S := {g : G' | ∃ a ∈ Δ, u g * (a * v g * a⁻¹)⁻¹ ∈ D'}
  -- `S` is the projection of a closed subset of `G' × π₁(X)`.
  have hS : IsClosed S := by
    let f (x : G' × Pi1 K F) := u x.1 * (x.2 * v x.1 * x.2⁻¹)⁻¹
    have hf : Continuous f := (hu.comp continuous_fst).mul
      ((continuous_snd.mul (hv.comp continuous_fst)).mul continuous_snd.inv).inv
    let C := {x : G' × Pi1 K F | x.2 ∈ Δ ∧ f x ∈ D'}
    have hC : IsClosed C := ((isClosed_ker_pi1Res K F).preimage continuous_snd).inter
      ((Subgroup.isClosed_topologicalClosure _).preimage hf)
    have he : S = Prod.fst '' C := by
      ext g
      constructor
      · rintro ⟨a, ha, h⟩
        exact ⟨(g, a), ⟨ha, h⟩, rfl⟩
      · rintro ⟨⟨g, a⟩, ⟨ha, h⟩, rfl⟩
        exact ⟨a, ha, h⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace C hC
  -- `S` contains a dense subset of `G'`.
  have hdense : Dense (((↑) : G' → GK K F) ⁻¹' {g | ∃ V : ValuationSubring (Kbar K F),
      Odd (ringChar (IsLocalRing.ResidueField V)) ∧ g ∈ decompositionSubgroup K V}) :=
    (dense_odd_decomposition K (Kbar K F)).preimage G'.isOpen.isOpenMap_subtype_val
  have hsub : ((↑) : G' → GK K F) ⁻¹' {g | ∃ V : ValuationSubring (Kbar K F),
      Odd (ringChar (IsLocalRing.ResidueField V)) ∧ g ∈ decompositionSubgroup K V} ⊆ S := by
    rintro g ⟨V, hV, hg⟩
    obtain ⟨a, ha, h⟩ := hloc V hV
    exact ⟨a, ha, h g hg⟩
  have hg : g ∈ closure S := (hdense.mono hsub).closure_eq ▸ Set.mem_univ g
  rw [hS.closure_eq] at hg
  exact hg

end SectionConjecture.PartI
