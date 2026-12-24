import SectionConjecture.Standard.SemisimpleProjection
import SectionConjecture.Standard.SurfaceCocycle

/-!
# Surface groups and the Chevalley–Weil formula

The fundamental group `Γ_g = ⟨a₁, b₁, …, a_g, b_g | [a₁, b₁] ⋯ [a_g, b_g]⟩` of a closed
orientable surface of genus `g`, as a presented group, and the Chevalley–Weil formula for its
normal subgroups of finite index. Used for `exists_linearIndependent_smul_geomProP` (item B11 of
the Theorem 5.1 work list, #557, #829; draft `splitglobal.tex` l.92–102).
-/

namespace SectionConjecture.Standard

open scoped commutatorElement

/-- The surface relator `[a₁, b₁] ⋯ [a_g, b_g]` in the free group on `a₁, …, a_g, b₁, …, b_g`,
where `Sum.inl i` is `aᵢ` and `Sum.inr i` is `bᵢ`. -/
def surfaceRelator (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  (List.ofFn fun i : Fin g ↦
    ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)), FreeGroup.of (Sum.inr i)⁆).prod

/-- The surface group `Γ_g = ⟨a₁, b₁, …, a_g, b_g | [a₁, b₁] ⋯ [a_g, b_g]⟩`, the fundamental
group of a closed orientable surface of genus `g`. -/
abbrev SurfaceGroup (g : ℕ) : Type :=
  PresentedGroup {surfaceRelator g}

/-- **Standard result.** The Chevalley–Weil formula for surface groups. Let `N` be a normal
subgroup of finite index of the surface group `Γ_g`, and let `G = Γ_g ⧸ N` act on `N^ab` by
conjugation (`γ` acts as conjugation by any representative, here `Quotient.out γ`; elements of
`N` act trivially on `N^ab`). Then `N^ab` contains a free `ℤ[G]`-module of rank `2g − 2`: there
are `x₁, …, x_{2g−2} ∈ N` (none if `g ≤ 1`) whose translates `γ • xᵢ`, `γ ∈ G`, are linearly
independent in `N^ab` over `ℤ`.

This is the lattice form of `ℚ ⊗ N^ab ≅ ℚ² ⊕ ℚ[G]^{2g−2}` for `g ≥ 1`: take for the `xᵢ`
the generators of the regular summands, multiplied by an integer so that they lie in the image
of `N^ab`. The formula is the case of free actions of the theorem of C. Chevalley and A. Weil,
*Über das Verhalten der Integrale 1. Gattung bei Automorphismen des Funktionenkörpers*, Abh.
Math. Sem. Hamburg 10 (1934), 358–361: `N` is the fundamental group of the cover `Y` of a
closed surface `X` of genus `g` with group `G`, `N^ab = H₁(Y, ℤ)`, and `G` acts freely on `Y`.
`H₀(Y, ℚ)` and `H₂(Y, ℚ)` are trivial representations, and by the Lefschetz fixed point formula
the character of `H₀ − H₁ + H₂` is `χ(X) = 2 − 2g` times the regular character, so
`H₁(Y, ℚ) ≅ ℚ² ⊕ ℚ[G]^{2g−2}`. W. Gaschütz, *Über modulare Darstellungen endlicher Gruppen,
die von freien Gruppen induziert werden*, Math. Z. 60 (1954), 274–286, proves the analogue for
free groups.

Use the universal cocycle of the free group with values in the free rational group
algebra module on the generators. Kill two vectors, the value at the relator and
the sum of the values along a transversal, by projecting onto a free module of rank
`2g − 2`. The first condition lets the cocycle descend. The second makes its
restriction to `N` span the entire target. Clear denominators there. -/
theorem exists_linearIndependent_conj_surfaceGroup (g : ℕ) (N : Subgroup (SurfaceGroup g))
    [N.Normal] [N.FiniteIndex] :
    ∃ x : Fin (2 * g - 2) → N,
      LinearIndependent ℤ fun i : Fin (2 * g - 2) × (SurfaceGroup g ⧸ N) ↦
        Additive.ofMul (Abelianization.of (MulAut.conjNormal (Quotient.out i.2) (x i.1))) := by
  classical
  let G := SurfaceGroup g ⧸ N
  let p := PresentedGroup.mk {surfaceRelator g}
  let π := QuotientGroup.mk' N
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨d, hd, hgen⟩ := exists_freeGroup_cocycle (π.comp p)
  choose s hs using fun q : G ↦ PresentedGroup.mk_surjective {surfaceRelator g} (Quotient.out q)
  obtain ⟨P, hp, hr, hsum⟩ := exists_projection_killing_pair g
    (d (surfaceRelator g)) (∑ q : G, d (s q))
  obtain ⟨c, hc, hcd⟩ := exists_presentedGroup_cocycle {surfaceRelator g} π
    (fun t ↦ P (d t)) (fun x y ↦ by rw [hd, map_add, map_smul]; rfl)
    (by rintro r (hr' : r = surfaceRelator g); exact hr' ▸ hr)
  have hc0 : ∑ q : G, c (Quotient.out q) = 0 := by
    refine Eq.trans ?_ hsum
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ (congrArg c (hs q).symm).trans (hcd (s q))
  apply exists_independent_conjugates_of_cocycle N (2 * g - 2) c hc
  refine span_restriction_eq_top N (2 * g - 2) c hc hc0 P hp fun i ↦ ?_
  exact ⟨p (FreeGroup.of i), (hcd _).trans (congrArg P (hgen i))⟩

end SectionConjecture.Standard
