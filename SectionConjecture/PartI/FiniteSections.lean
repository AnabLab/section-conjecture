import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Set.Finite.Basic

/-!
# Finitely many splittings at a finite level

The twists in the proof of draft Theorem 7.5 (`thm:cutoff`, "The twists"): "At every finite
level the possible homomorphisms splitting the abelian extension over `G_{K,S}` form a finite
set, if nonempty." The draft records the splittings by homomorphisms to a fixed finite group
and counts those by Hermite–Minkowski.

We prove the recording step. Let `π : E → G` be a homomorphism and `N` a normal subgroup of
`E` meeting the kernel of `π` trivially. Then a section `s` of `π` is determined by its
composition with `E → E/N`. So if `G` has finitely many homomorphisms to `E/N`, there are
finitely many sections.
-/

namespace SectionConjecture.PartI

variable {E G : Type*} [Group E] [Group G] (π : E →* G) (N : Subgroup E) [N.Normal]

/-- **A section is recorded by a homomorphism to a quotient** (draft Theorem 7.5,
`thm:cutoff`, "The twists"). Two sections with the same image modulo `N` agree when `N`
meets the kernel of `π` trivially. -/
theorem section_eq_of_mk_comp_eq (hN : N ⊓ π.ker = ⊥) {s t : G →* E}
    (hs : ∀ g, π (s g) = g) (ht : ∀ g, π (t g) = g)
    (h : (QuotientGroup.mk' N).comp s = (QuotientGroup.mk' N).comp t) : s = t := by
  ext g
  have hq := DFunLike.congr_fun h g
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hq
  have hk : (s g)⁻¹ * t g ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hs, ht, inv_mul_cancel]
  have hmem : (s g)⁻¹ * t g ∈ N ⊓ π.ker := ⟨hq, hk⟩
  rw [hN, Subgroup.mem_bot] at hmem
  exact inv_mul_eq_one.mp hmem

/-- **Finitely many sections** (draft Theorem 7.5, `thm:cutoff`, "The twists"). If only
finitely many homomorphisms `G → E/N` satisfy a condition `P`, and `N` meets the kernel of
`π` trivially, then only finitely many sections of `π` have their image modulo `N`
satisfying `P`. In the draft `P` is continuity, and Hermite–Minkowski bounds the
homomorphisms. -/
theorem finite_sections (hN : N ⊓ π.ker = ⊥) (P : (G →* E ⧸ N) → Prop)
    (hP : {φ : G →* E ⧸ N | P φ}.Finite) :
    {s : G →* E | (∀ g, π (s g) = g) ∧ P ((QuotientGroup.mk' N).comp s)}.Finite := by
  have hinj : Set.InjOn (fun s : G →* E => (QuotientGroup.mk' N).comp s)
      {s : G →* E | (∀ g, π (s g) = g) ∧ P ((QuotientGroup.mk' N).comp s)} :=
    fun s hs t ht he => section_eq_of_mk_comp_eq π N hN hs.1 ht.1 he
  refine Set.Finite.of_finite_image (hP.subset ?_) hinj
  rintro _ ⟨s, hs, rfl⟩
  exact hs.2

end SectionConjecture.PartI
