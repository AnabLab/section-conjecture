import SectionConjecture.PartI.Restriction
import SectionConjecture.NumberField.OddDecomposition

/-!
# Simultaneous avoidance at one split place

For draft Lemma 8.1 (`lem:avoid`), use the nonzero rational classes to choose a
place at which none of the integral tests can vanish. Use the vanishing of local
invariants to deal with the classes whose rational images are zero.
-/

open Filter ValuationSubring
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar integers)

namespace SectionConjecture.PartI.AdicSystem

section CoboundaryLocus

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The pointwise coboundary locus in draft Lemma 8.1 (`lem:avoid`) is closed when the
possible coboundary vectors range over a compact set. -/
theorem isClosed_compact_coboundaryLocus
    (T : AdicSystem G) (p : Nat.Primes) (z : G → AdicSpace p (T.dim p))
    (S : Set (AdicSpace p (T.dim p))) (hz : Continuous z) (hS : IsCompact S) :
    IsClosed {g : G | ∃ v ∈ S, z g = T.ρ p g v - v} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hv : Continuous (fun x : G × S => (x.2 : AdicSpace p (T.dim p))) :=
    continuous_subtype_val.comp continuous_snd
  let C := {x : G × S | z x.1 = T.ρ p x.1 x.2 - x.2}
  have hf : Continuous (fun x : G × S => T.ρ p x.1 x.2 - x.2) :=
    (((T.cont p).comp continuous_fst).clm_apply hv).sub hv
  have hC : IsClosed C := isClosed_eq (hz.comp continuous_fst) hf
  have he : {g : G | ∃ v ∈ S, z g = T.ρ p g v - v} = Prod.fst '' C := by
    ext g
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨(g, ⟨v, hv⟩), h, rfl⟩
    · rintro ⟨⟨g, v⟩, h, rfl⟩
      exact ⟨v, v.property, h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace C hC

/-- A non-coboundary class detects its pointwise coboundary locus as in draft Lemma 8.1
(`lem:avoid`), since a coboundary vanishes on the kernel of the action. -/
theorem detected_coboundaryLocus
    (T : AdicSystem G) (p : Nat.Primes) (z : G → AdicSpace p (T.dim p))
    (S : Set (AdicSpace p (T.dim p))) (hz : Continuous z)
    (hadd : ∀ g h, z (g * h) = z g + T.ρ p g (z h))
    (hn : ¬ ∃ v, ∀ g, z g = T.ρ p g v - v) :
    T.Detected {g : G | ∃ v ∈ S, z g = T.ρ p g v - v} := by
  refine ⟨p, z, hz, hadd, hn, ?_⟩
  rintro g ⟨v, -, hv⟩ hρ
  simpa [hρ] using hv

end CoboundaryLocus

/-- An integral Kummer test of draft Lemma 8.1 (`lem:avoid`) which does not vanish
identically. The compact set `S` is the image of the integral Tate module in rational
coordinates. Nonvanishing is required only with respect to `S`, allowing a nonzero
torsion class whose rational image is zero. -/
structure KummerTest {G : Type} [Group G] [TopologicalSpace G] (T : AdicSystem G) where
  /-- A prime detecting the test. This need not be the testing prime of (6.1). -/
  q : Nat.Primes
  /-- The Kummer cocycle in rational coordinates. -/
  z : G → AdicSpace q (T.dim q)
  /-- The integral vectors. -/
  S : Set (AdicSpace q (T.dim q))
  compact : IsCompact S
  cont : Continuous z
  cocycle : ∀ g h, z (g * h) = z g + T.ρ q g (z h)
  nonzero : ¬ ∃ v ∈ S, ∀ g, z g = T.ρ q g v - v

variable {G : Type} [Group G] [TopologicalSpace G] {T : AdicSystem G}

/-- At a zero of a test in draft §8, its integral class is locally a coboundary. -/
def KummerTest.LocalZero (C : T.KummerTest) (H : Subgroup G) : Prop :=
  ∃ v ∈ C.S, ∀ g ∈ H, C.z g = T.ρ C.q g v - v

/-- If the rational class of an integral test vanishes, then no local zero is possible
where the rational Tate space has no invariants. Indeed any local coboundary vector
would have to equal the global rational vector, making the latter integral. This is the
torsion case of draft Lemma 8.1 (`lem:avoid`). -/
theorem KummerTest.not_coboundary_of_localZero (C : T.KummerTest) {H : Subgroup G}
    (hfix : ∀ v, (∀ g ∈ H, T.ρ C.q g v = v) → v = 0)
    (h : C.LocalZero H) : ¬ ∃ v, ∀ g, C.z g = T.ρ C.q g v - v := by
  rintro ⟨v, hv⟩
  obtain ⟨w, hw, hw'⟩ := h
  have he : v - w = 0 := by
    refine hfix _ fun g hg ↦ ?_
    rw [map_sub]
    have he := (hv g).symm.trans (hw' g hg)
    exact sub_eq_sub_iff_sub_eq_sub.mp he
  exact C.nonzero ⟨v, sub_eq_zero.mp he ▸ hw, hv⟩

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- At a degree-one place whose residue characteristic satisfies a cofinite condition,
find a decomposition element avoiding all the closed tests of draft Lemma 8.1
(`lem:avoid`). -/
theorem exists_split_avoiding {K L : Type} [Field K] [NumberField K] [Field L]
    [Algebra K L] [IsAlgClosure K L] (T : AdicSystem Gal(L/K))
    {ι : Type} [Finite ι] (E : ι → Set Gal(L/K)) (hdet : ∀ i, T.Detected (E i))
    (hclosed : ∀ i, IsClosed (E i)) (P : Nat.Primes → Prop) (hp : ∀ᶠ p in cofinite, P p) :
    ∃ p : Nat.Primes, P p ∧ ∃ j : L →+* Qpbar p,
      (∀ a : K, ∃ t : ℚ_[p.val], j (algebraMap K L a) = algebraMap ℚ_[p.val] (Qpbar p) t) ∧
      ringChar (IsLocalRing.ResidueField ((integers (Qpbar p)).comap j)) = p.val ∧
      ∃ σ ∈ ValuationSubring.decompositionSubgroup K ((integers (Qpbar p)).comap j),
        ∀ i, σ ∉ E i := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨H, hH⟩ := T.exists_subgroups E hdet
  choose N hN hmem using hH
  obtain ⟨g, hg⟩ := exists_forall_notMem_of_not_finiteIndex N hN
  let U := ⋂ i, (E i)ᶜ
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => (hclosed i).isOpen_compl
  have hUn : U.Nonempty := ⟨g, Set.mem_iInter.mpr fun i hi => hg i (hmem i g hi)⟩
  obtain ⟨σ, hσ, p, hp', j, hj, hchar, hdec⟩ :=
    (dense_split_decomposition K L P hp).inter_open_nonempty U hU hUn
  exact ⟨p, hp', j, hj, hchar, σ, hdec, Set.mem_iInter.mp hσ⟩

/-- **Simultaneous avoidance** in draft Lemma 8.1 (`lem:avoid`), at an odd place of
local degree one under any cofinite restriction. Keep the tests with nonzero rational
image. A single element outside their compact coboundary loci suffices, since a local
zero would necessarily be among the retained tests. -/
theorem exists_avoiding_localZeros {K L : Type} [Field K] [NumberField K] [Field L]
    [Algebra K L] [IsAlgClosure K L] {T : AdicSystem Gal(L/K)} {ι : Type} [Finite ι]
    (C : ι → T.KummerTest) (P : Nat.Primes → Prop) (hP : ∀ᶠ p in cofinite, P p)
    (hfix : ∀ V : ValuationSubring L, Odd (ringChar (IsLocalRing.ResidueField V)) →
      ∀ (q : Nat.Primes) v, (∀ g ∈ decompositionSubgroup K V, T.ρ q g v = v) → v = 0) :
    ∃ p : Nat.Primes, P p ∧ Odd p.val ∧ ∃ j : L →+* Qpbar p,
      (∀ a : K, ∃ t : ℚ_[p.val], j (algebraMap K L a) = algebraMap ℚ_[p.val] (Qpbar p) t) ∧
      ∀ i, ¬ (C i).LocalZero (decompositionSubgroup K ((integers (Qpbar p)).comap j)) := by
  let I := {i : ι // ¬ ∃ v, ∀ g, (C i).z g = T.ρ (C i).q g v - v}
  let E (i : I) := {g : Gal(L/K) | ∃ v ∈ (C i.val).S, (C i.val).z g = T.ρ (C i.val).q g v - v}
  have hd (i : I) : T.Detected (E i) :=
    T.detected_coboundaryLocus _ _ _ (C i.val).cont (C i.val).cocycle i.property
  have hc (i : I) : IsClosed (E i) :=
    T.isClosed_compact_coboundaryLocus _ _ _ (C i.val).cont (C i.val).compact
  have h₂ : ∀ᶠ p : Nat.Primes in cofinite, p.val ≠ 2 :=
    Subtype.val_injective.tendsto_cofinite.eventually (eventually_cofinite_ne 2)
  obtain ⟨p, ⟨hp, hp₂⟩, j, hj, hchar, σ, hσ, havoid⟩ :=
    exists_split_avoiding T E hd hc (fun p ↦ P p ∧ p.val ≠ 2) (hP.and h₂)
  have ho := p.property.odd_of_ne_two hp₂
  refine ⟨p, hp, ho, j, hj, fun i h ↦ ?_⟩
  have hV := hfix ((integers (Qpbar p)).comap j) (hchar.symm ▸ ho)
  have hn := (C i).not_coboundary_of_localZero (hV _) h
  obtain ⟨v, hv, he⟩ := h
  exact havoid ⟨i, hn⟩ ⟨v, hv, he σ hσ⟩

end SectionConjecture.PartI.AdicSystem
