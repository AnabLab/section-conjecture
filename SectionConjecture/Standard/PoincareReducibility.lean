import SectionConjecture.AbelianVarieties.Cosets
import SectionConjecture.Standard.DualRestriction

/-!
# Poincaré complete reducibility

Every abelian subvariety `B` of an abelian variety `G` over an algebraically closed field has
a complement: an abelian subvariety `C` with `B + C = G` and `B ∩ C` finite, so that addition
`B × C → G` is an isogeny. It is used for the endomorphism killing an abelian subvariety in
§2, `lemma:real-calculus`, of *The Abelian Zilber–Pink Conjecture* (24 September 2026).
-/

open SAV

namespace SectionConjecture.Standard

open AV

/-- **Standard result.** Poincaré complete reducibility: an abelian subvariety `B` of an
abelian variety `G` over an algebraically closed field has an abelian subvariety `C` such
that `(b, c) ↦ b + c : B × C → G` is an isogeny. Here this is stated on rational points:
every point is a sum `b + c`, and `B ∩ C` is finite. J. S. Milne, *Abelian Varieties*
(v2.00, 2008), Proposition 10.1 and its proof (p. 42: `B'` is the identity component of
the kernel of `i^∨ ∘ φ_L : A → B^∨`); D. Mumford, *Abelian Varieties*, §19, Theorem 1.

The carrier of a `Subvariety` is the underlying set of a reduced abelian subvariety
(`Subvariety.variety`), and over an algebraically closed field a surjection of varieties
is surjective on rational points. Searched Mathlib, TauCeti, openai/math and this
repository: none of them has complete reducibility or a complement of an abelian
subvariety. -/
theorem exists_poincare_complement {k : Type} [Field k] [IsAlgClosed k] {G : AbVar k}
    (B : Subvariety G) :
    ∃ C : Subvariety G, (∀ x : G.Point k, ∃ b ∈ B.points, ∃ c ∈ C.points, b + c = x) ∧
      ((B.points ⊓ C.points : AddSubgroup (G.Point k)) : Set (G.Point k)).Finite := by
  obtain ⟨H, ψ, hψ, hsurj, hfin⟩ := exists_hom_restrict_isogeny B
  obtain ⟨C, hCψ, n, hn, hnC⟩ := exists_kernel_identityComponent hψ
  refine ⟨C, fun x ↦ ?_, hfin.subset fun b hb ↦ ⟨hb.1, hCψ b hb.2⟩⟩
  obtain ⟨y, rfl⟩ := nsmul_surjective G hn x
  obtain ⟨b, hb, hby⟩ := hsurj (ψ y)
  refine ⟨n • b, B.points.nsmul_mem hb n, n • (y - b), hnC _ ?_, ?_⟩
  · rw [map_sub, hby, sub_self]
  · simp only [smul_sub, add_sub_cancel]

end SectionConjecture.Standard
