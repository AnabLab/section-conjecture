import SectionConjecture.PartI.AffineCoordinates
import SectionConjecture.PartI.AffinePowers
import SectionConjecture.Foundations.UniformGroups

/-!
# The affine subgroup as a finitely generated pro-`p` group

In draft §5 (`sec:metrotower`, splitglobal.tex lines 297–308), the two factors of
`P = p^u T ⋊ H` give generators of a dense subgroup. In each open normal quotient,
a suitable `p`-power of any element is a translation, itself of `p`-power order.
-/

set_option autoImplicit false

namespace SectionConjecture.PartI.Affine

open Matrix

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (Lin p d)}

/-- The affine subgroup of §5, lines 297–308 is pro-`p` when `H` is pro-`p` and acts
trivially modulo `p^(u+1)`. -/
theorem group_isProP {u : ℕ} (hH : IsProP p H)
    (hcong : ∀ h ∈ H, ∀ i j, (p : ℤ_[p]) ^ (u + 1) ∣ (h.val - 1) i j) :
    IsProP p (group H u) := by
  have : CompactSpace H := hH.1
  refine ⟨compactSpace_group H u, inferInstance, totallyDisconnectedSpace_group H u, ?_⟩
  intro U
  have htrans (a : Col p d) :
      ∃ n : ℕ, (translation H u a : group H u ⧸ U.toSubgroup) ^ (p ^ n) = 1 := by
    have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).mpr dvd_rfl)
    have ht := ((continuous_translation H u).tendsto 0).comp (hp.zero_smul_const a)
    rw [translation_zero] at ht
    obtain ⟨n, hn⟩ := (ht.eventually_mem U.toOpenSubgroup.mem_nhds_one).exists
    refine ⟨n, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, translation_pow,
      ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
    exact hn
  let V : OpenNormalSubgroup H :=
    ⟨U.toOpenSubgroup.comap (linear H u) (continuous_linear H u), U.isNormal'.comap _⟩
  have : V.toSubgroup.Normal := V.isNormal'
  refine isPGroup_iff_pow_pow_eq_one.mpr fun y => QuotientGroup.induction_on y fun x => ?_
  obtain ⟨h, hh, a, ha, hx⟩ := exists_block x.property
  let h' : H := ⟨h, hh⟩
  obtain ⟨m, hm⟩ := (hH.2.2.2 V).exists_pow_pow_eq_one (h' : H ⧸ V.toSubgroup)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hm
  have hlin : (linear H u (h' ^ (p ^ m)) : group H u ⧸ U.toSubgroup) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hm
  obtain ⟨_, b, hb, he⟩ := block_pow_mem hcong hh ha m
  obtain ⟨c, rfl⟩ := divCol_iff_exists_smul.mp (hb.weaken (Nat.le_add_right u m))
  have hxpow : x ^ (p ^ m) = translation H u c * linear H u (h' ^ (p ^ m)) := by
    apply Subtype.ext
    simp [hx, he, h', block_mul]
  obtain ⟨n, hn⟩ := htrans c
  refine ⟨m + n, ?_⟩
  rw [pow_add, pow_mul, ← QuotientGroup.mk_pow, hxpow, QuotientGroup.mk_mul, hlin, mul_one, hn]

/-- Topological generators for the subgroup of §5, lines 297–301 are the lifts of
generators of `H` together with translations by the scaled standard basis. -/
theorem group_isTopologicallyFG (hH : IsTopologicallyFG H) (u : ℕ) :
    IsTopologicallyFG (group H u) := by
  obtain ⟨s, hs, hd⟩ := hH
  let e : Fin d → Col p d := fun i => single i () 1
  let t := linear H u '' s ∪ Set.range (fun i => translation H u (e i))
  refine ⟨t, (hs.image _).union (Set.finite_range _), ?_⟩
  let K := (Subgroup.closure t).topologicalClosure
  have hK : IsClosed (K : Set (group H u)) := (Subgroup.closure t).isClosed_topologicalClosure
  have ht : t ⊆ K := fun _ hx => (Subgroup.closure t).le_topologicalClosure
    (Subgroup.subset_closure hx)
  have hlin (h : H) : linear H u h ∈ K := by
    have hc : Subgroup.closure s ≤ K.comap (linear H u) :=
      (Subgroup.closure_le _).mpr fun x hx => ht (.inl ⟨x, hx, rfl⟩)
    exact (Subgroup.closure s).topologicalClosure_minimal hc
      (hK.preimage (continuous_linear H u)) (hd h)
  have he (i : Fin d) (z : ℤ_[p]) : translation H u (z • e i) ∈ K := by
    refine PadicInt.denseRange_natCast.induction_on z ?_ ?_
    · exact hK.preimage ((continuous_translation H u).comp (continuous_id.smul continuous_const))
    · intro n
      rw [Nat.cast_smul_eq_nsmul, ← translation_pow]
      exact K.pow_mem (ht (.inr ⟨i, rfl⟩)) n
  intro x
  change x ∈ K
  obtain ⟨a, h, rfl⟩ := exists_translation_linear x
  refine K.mul_mem ?_ (hlin h)
  refine Matrix.induction_on' a ?_ ?_ ?_
  · rw [translation_zero]
    exact K.one_mem
  · intro b c hb hc
    rw [translation_add]
    exact K.mul_mem hb hc
  · rintro i ⟨⟩ z
    simpa [e, Matrix.smul_single] using he i z

end SectionConjecture.PartI.Affine
