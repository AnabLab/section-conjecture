import SectionConjecture.Inputs.OpenAI
import SectionConjecture.Inputs.Classical
import SectionConjecture.LogBound.Statement
import SectionConjecture.PartI.PointKummer
import SectionConjecture.PartI.PointSection
import SectionConjecture.Standard.MordellWeil

/-!
# Part I: from the logarithm bound (L) to the section conjecture (draft §§2–9)

The deduction of draft Thm 1.1 (`thm:main6`) from (L) (Thm 1.2, `thm:as6`) and the
openai/math inputs. The chain is: Thm 5.1 → Props 7.2 and 7.4 → Thm 7.5 → Criterion 6.1
→ Prop 9.1 → Cor 9.4 → Thm 1.1. See `blueprint/PartI.md`.
-/

namespace SectionConjecture

/-- **Point sections exist.** A rational place `P` has a point section. The decomposition group
of a place `W` of `Ω` over `P` maps onto `G_K`, with kernel the inertia group of `W` (the
residue field of `W` is `K̄`, that of `P` is `K`). Inertia dies in `π₁`, so lifting into the
decomposition group gives a continuous splitting. This is the definition of the point map
`X(K) → 𝒮(X/K)` in draft §1 (see Stix, *Rational points and arithmetic of fundamental
groups*, LNM 2054). -/
theorem exists_pointSection_of_isRational (K : Type) [Field K] [NumberField K] (F : Type)
    [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) (P : Place K F)
    (hP : P.IsRational) : ∃ s : GaloisSection K F, IsPointSection K F P s :=
  exists_pointSection K F hP

/-- **Injectivity of the point map.** A Galois section is a point section for at most one
rational place. Draft Cor 9.4 (`cor:full`), last sentence: "Injectivity follows by Abel
embedding and Kummer theory on the finitely generated Mordell–Weil group." Kummer theory
makes the class of `P - Q` divisible by every `N` in `Pic⁰(F/K)`
(`exists_sub_nsmul_mem_principals_of_isPointSection`), which is finitely generated
(`Divisor.fg_pic0`), so `P - Q` is principal. In positive genus this forces `P = Q`
(`Place.eq_of_ord_eq_single_sub_single`). -/
theorem pointSection_injective (ci : ClassicalInputs) (K : Type) [Field K] [NumberField K]
    (F : Type) [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (s : GaloisSection K F) (P Q : Place K F) (hP : P.IsRational) (hQ : Q.IsRational)
    (hsP : IsPointSection K F P s) (hsQ : IsPointSection K F Q s) : P = Q := by
  classical
  have hP' : P.degree = 1 := hP
  have hQ' : Q.degree = 1 := hQ
  have hD : (Finsupp.single P 1 - Finsupp.single Q 1 : Divisor K F).deg = 0 := by
    rw [← Divisor.degHom_apply, map_sub, Divisor.degHom_apply, Divisor.degHom_apply,
      Divisor.deg_single, Divisor.deg_single, hP', hQ', sub_self]
  -- Kummer theory and Mordell–Weil: `P - Q` is principal.
  obtain ⟨u, -, hu⟩ := Divisor.mem_principals_of_forall_exists_sub_nsmul_mem hF
    (Divisor.fg_pic0 K F hF) hD fun N hN =>
      exists_sub_nsmul_mem_principals_of_isPointSection hF s hP hQ hsP hsQ N hN
  -- A function with divisor `P - Q` forces `P = Q` in positive genus.
  refine Place.eq_of_ord_eq_single_sub_single hF (by omega) hQ (u := u) fun R => ?_
  rw [← hu, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [eq_comm]

section Surjectivity

open ValuationSubring
open scoped Pointwise

variable (K F : Type) [Field K] [Field F] [Algebra K F]

/-- Restriction to the constants on the arithmetic fundamental group. Its kernel is the
geometric fundamental group. -/
noncomputable def pi1Res : Pi1 K F →* GK K F :=
  QuotientGroup.lift (inertiaKernel K F) (res K F) inertiaKernel_le_ker_res

variable {K F}

/-- The representative condition on a section makes it a right inverse of restriction. -/
theorem GaloisSection.pi1Res_apply (s : GaloisSection K F) (g : GK K F) :
    pi1Res K F (s.toHom g) = g := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (s.toHom g)
  rw [← hσ]
  exact s.isSection g σ hσ

/-- At each prolongation to `K̄` of an odd finite place, one geometric conjugator works
on the entire decomposition group. The conjugator may depend on the prolongation. -/
def GaloisSection.LocallyConjugateAtOddPlaces (s t : GaloisSection K F) : Prop :=
  ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
    ∃ a ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K V,
      a * t.toHom g * a⁻¹ = s.toHom g

/-- The subgroup of the cover pointed by `s` in draft Cor 9.4 (`cor:full`).
We take the geometric subgroup `D = Δ ∩ U`, which is normal in the arithmetic group. -/
noncomputable def GaloisSection.pointedSubgroup (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) : Subgroup (Pi1 K F) :=
  (pi1Res K F).ker ⊓ U.toSubgroup ⊔ s.toHom.toMonoidHom.range

/-- **Diagonal local marks.** Draft Cor 9.4 (`cor:full`), first paragraph and application
of the local section theorem (`OpenAIInputs.pAdicSection`) with `S₀ = {2}`. Restrict to each
completion via base change of the fundamental group. The full section supplies both
projections in Prop 9.1 (`prop:pairtest`), so Criterion 6.1 (`crit:sc`) under (L) gives a
single rational point inducing all the local marks. Changing paths gives local geometric
conjugacy with any section of this point. This needs further decomposition. -/
theorem exists_isRational_locallyConjugateAtOddPlaces [NumberField K] (oai : OpenAIInputs)
    (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (s : GaloisSection K F) :
    ∃ P : Place K F, P.IsRational ∧ ∀ t : GaloisSection K F, IsPointSection K F P t →
      s.LocallyConjugateAtOddPlaces t := by
  sorry

/-- **A fixed sheet on one pointed cover.** Draft Cor 9.4 (`cor:full`), full group case.
For `H = s.pointedSubgroup U`, a local conjugator `b` gives a fixed sheet `b⁻¹H` over the
point. Lifting the path identifies the local section on the cover. Apply Lemma 9.3
(`lem:fibre`) to the geometrically abelian section on that cover to obtain a rational
sheet `a⁻¹H`. This needs further decomposition. -/
theorem exists_fixedSheet_of_locallyConjugateAtOddPlaces [NumberField K] (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) {P : Place K F} (hP : P.IsRational)
    {s t : GaloisSection K F} (ht : IsPointSection K F P t)
    (hloc : s.LocallyConjugateAtOddPlaces t) (U : OpenNormalSubgroup (Pi1 K F)) :
    ∃ a ∈ (pi1Res K F).ker, ∀ g, a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U := by
  sorry

/-- A fixed sheet gives conjugacy modulo `U`. Projection to the constants determines
which element of the splitting occurs in the pointed subgroup. -/
theorem GaloisSection.conj_mul_inv_mem_of_mem_pointedSubgroup {s t : GaloisSection K F}
    {U : OpenNormalSubgroup (Pi1 K F)} {a : Pi1 K F} (ha : a ∈ (pi1Res K F).ker)
    {g : GK K F} (hg : a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U) :
    a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈ U := by
  unfold pointedSubgroup at hg
  obtain ⟨d, hd, _, ⟨h, rfl⟩, he⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  change d * s.toHom h = a * t.toHom g * a⁻¹ at he
  have hh := congrArg (pi1Res K F) he
  rw [map_mul, MonoidHom.mem_ker.mp hd.1, s.pi1Res_apply, one_mul, map_mul, map_mul,
    map_inv, MonoidHom.mem_ker.mp ha, t.pi1Res_apply, one_mul, inv_one, mul_one] at hh
  rw [← he, hh, mul_inv_cancel_right]
  exact hd.2

private theorem eq_one_of_mem_openNormalSubgroups_quotient {A : Type} [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]
    {N : Subgroup A} [N.Normal] (hN : IsClosed (N : Set A)) {x : A ⧸ N}
    (hx : ∀ U : OpenNormalSubgroup (A ⧸ N), x ∈ U) : x = 1 := by
  by_contra h
  have : T1Space (A ⧸ N) := QuotientGroup.t1Space_iff.mpr hN
  let q := QuotientGroup.mk' N
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hopen : IsOpen (q ⁻¹' {x}ᶜ) := isClosed_singleton.isOpen_compl.preimage hq
  have hone : 1 ∈ q ⁻¹' {x}ᶜ := by
    rw [Set.mem_preimage, map_one]
    exact Ne.symm h
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen hone
  let U : OpenNormalSubgroup (A ⧸ N) :=
    { toSubgroup := V.toSubgroup.map q
      isOpen' := QuotientGroup.isOpenMap_coe _ V.toOpenSubgroup.isOpen
      isNormal' := V.isNormal'.map q (QuotientGroup.mk'_surjective N) }
  obtain ⟨y, hy, he⟩ := hx U
  exact hV hy he

/-- **Compactness in draft Cor 9.4** (`cor:full`). Simultaneous conjugacy modulo each
open normal subgroup gives one geometric conjugator for the two sections. -/
theorem GaloisSection.exists_conjugator_of_forall_openNormalSubgroup [NumberField K]
    {s t : GaloisSection K F} (h : ∀ U : OpenNormalSubgroup (Pi1 K F),
      ∃ a ∈ (pi1Res K F).ker, ∀ g, a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈ U) :
    ∃ a ∈ (pi1Res K F).ker, ∀ g, a * t.toHom g * a⁻¹ = s.toHom g := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : T2Space (GK K F) := krullTopology_t2
  have : T1Space (GK K F) := T2Space.t1Space
  have hr : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  let C (U : OpenNormalSubgroup (Pi1 K F)) : Set (Pi1 K F) :=
    {a | a ∈ (pi1Res K F).ker ∧ ∀ g, a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈ U}
  have hclosed (U) : IsClosed (C U) := by
    simp only [C, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ((isClosed_singleton (x := 1)).preimage hr) (isClosed_iInter fun g => ?_)
    have hc : Continuous fun a : Pi1 K F => a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ :=
      ((continuous_id.mul continuous_const).mul continuous_id.inv).mul continuous_const
    exact U.toOpenSubgroup.isClosed.preimage hc
  have hdir : Directed (· ⊇ ·) C := fun U V =>
    ⟨U ⊓ V, fun _ ha => ⟨ha.1, fun g => (ha.2 g).1⟩, fun _ ha => ⟨ha.1, fun g => (ha.2 g).2⟩⟩
  let top : OpenNormalSubgroup (Pi1 K F) := { toSubgroup := ⊤, isOpen' := isOpen_univ }
  have : Nonempty (OpenNormalSubgroup (Pi1 K F)) := ⟨top⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hdir h (fun U => (hclosed U).isCompact) hclosed
  refine ⟨a, (Set.mem_iInter.mp ha top).1, fun g => mul_inv_eq_one.mp ?_⟩
  exact eq_one_of_mem_openNormalSubgroups_quotient (N := inertiaKernel K F)
    (Subgroup.isClosed_topologicalClosure _) fun U => (Set.mem_iInter.mp ha U).2 g

/-- Transport a point section by translating the valuation subring above its place. -/
theorem IsPointSection.of_conjugate {P : Place K F} {s t : GaloisSection K F}
    (ht : IsPointSection K F P t) {a : Pi1 K F}
    (h : ∀ g, a * t.toHom g * a⁻¹ = s.toHom g) : IsPointSection K F P s := by
  obtain ⟨W, hW, htW⟩ := ht
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective a
  refine ⟨σ • W, fun x => ?_, fun g => ?_⟩
  · rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.commutes]
    exact hW x
  · obtain ⟨τ, hτ, he⟩ := htW g
    refine ⟨σ * τ * σ⁻¹, ?_, ?_⟩
    · rw [decompositionSubgroup, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
      exact ⟨τ, hτ, rfl⟩
    · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, he]
      exact h g

end Surjectivity

/-- **Surjectivity of the point map** (the heart of Part I). Every Galois section is a point
section of some rational place. Draft Cor 9.4 (`cor:full`) for the full group: the local
section theorem (`OpenAIInputs.pAdicSection`) shows that the section is induced by local points
at the places away from `S₀ = {2}`; Prop 9.1 (`prop:pairtest`), through Criterion 6.1
(`crit:sc`) and hence (L), shows that this family of local points is the diagonal family of a
rational point `x`; Lemma 9.3 (`lem:fibre`) on characteristic covers and compactness give that
the section is the point section of `x`. -/
theorem exists_isRational_pointSection (oai : OpenAIInputs) (ci : ClassicalInputs)
    (hL : LogBound) (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [Algebra K F]
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (s : GaloisSection K F) :
    ∃ P : Place K F, P.IsRational ∧ IsPointSection K F P s := by
  obtain ⟨P, hP, hlocal⟩ := exists_isRational_locallyConjugateAtOddPlaces oai ci hL hF hg s
  obtain ⟨t, ht⟩ := exists_pointSection K F hP
  have hsheet := exists_fixedSheet_of_locallyConjugateAtOddPlaces ci hF hg hP ht (hlocal t ht)
  refine ⟨P, hP, ?_⟩
  obtain ⟨a, _, ha⟩ := GaloisSection.exists_conjugator_of_forall_openNormalSubgroup
      (s := s) (t := t) fun U => by
    obtain ⟨b, hb, hbg⟩ := hsheet U
    exact ⟨b, hb, fun g => GaloisSection.conj_mul_inv_mem_of_mem_pointedSubgroup hb (hbg g)⟩
  exact ht.of_conjugate ha

/-- Part I of the draft: the section conjecture over number fields follows from (L) and the
openai/math and standard inputs. -/
theorem section_conjecture_of_logBound (oai : OpenAIInputs) (ci : ClassicalInputs) (hL : LogBound)
    (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [Algebra K F]
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) : SectionConjectureFor K F := by
  refine ⟨fun s => ?_, fun P hP => exists_pointSection_of_isRational K F hF P hP⟩
  obtain ⟨P, hP, hsP⟩ := exists_isRational_pointSection oai ci hL K F hF hg s
  exact ⟨P, ⟨hP, hsP⟩, fun Q ⟨hQ, hsQ⟩ =>
    (pointSection_injective ci K F hF hg s P Q hP hQ hsP hsQ).symm⟩

end SectionConjecture
