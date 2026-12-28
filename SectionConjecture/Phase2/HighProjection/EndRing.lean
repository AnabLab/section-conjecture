import SectionConjecture.LogBound.Projection.Recovery
import SectionConjecture.Phase2.HighProjection.Fiber

/-!
# The endomorphism ring and its Lie representation

The represented endomorphisms of an abelian variety form a ring, which acts on the complex Lie
algebra (§2, `lemma:real-calculus`, of *The Abelian Zilber–Pink Conjecture*, 24 September
2026). By Poincaré reducibility every endomorphism has a generalized inverse up to a positive
integer. This gives quotients, up to isogeny, as endomorphisms.
-/

open SAV CategoryTheory AlgebraicGeometry

namespace SectionConjecture.Phase2.HighProjection

open AV

noncomputable section

variable {k : Type} [Field k]

/-- The ring of represented endomorphisms of an abelian variety. -/
def endRing (G : AbVar k) : Subring (AddMonoid.End (G.Point k)) :=
  LogBound.Projection.ring G k

/-- Poincaré reducibility for `G`, as von Neumann regularity of the endomorphism ring up to
positive integers. -/
def RegularEnd (G : AbVar k) : Prop :=
  ∀ f : G.Point k →+ G.Point k, Represented f → ∃ g : G.Point k →+ G.Point k,
    Represented g ∧ ∃ N : ℕ, 0 < N ∧ ∀ x, f (g (f x)) = N • f x

variable {G : AbVar k}

/-- The homomorphism of rational points underlying an element of the endomorphism ring. -/
def hom (x : endRing G) : G.Point k →+ G.Point k := x.1

/-- The homomorphism underlying an element of `endRing G` is represented. -/
theorem rep (x : endRing G) : Represented (hom x) := x.2

/-- Multiplication in the endomorphism ring induces composition on rational points. -/
theorem hom_mul (x y : endRing G) : hom (x * y) = (hom x).comp (hom y) := rfl

/-- Addition in the endomorphism ring induces addition on rational points. -/
theorem hom_add (x y : endRing G) : hom (x + y) = hom x + hom y := rfl

/-- The unit of the endomorphism ring induces the identity on rational points. -/
theorem hom_one : hom (1 : endRing G) = AddMonoidHom.id _ := rfl

/-- Zero in the endomorphism ring induces the zero homomorphism on rational points. -/
theorem hom_zero : hom (0 : endRing G) = 0 := rfl

variable [Algebra k ℂ]

/-- Equal represented endomorphisms have equal differentials. -/
theorem lieMap_congr {f g : G.Point k →+ G.Point k} (hf : Represented f) (hg : Represented g)
    (h : f = g) : lieMap hf = lieMap hg := by
  subst h
  rfl

/-- The action of an endomorphism on the complex Lie algebra. -/
def lieEnd (x : endRing G) : LieC G →ₗ[ℂ] LieC G := lieMap (rep x)

/-- The Lie action of an endomorphism is the differential of its represented homomorphism. -/
theorem lieEnd_eq (x : endRing G) : lieEnd x = lieMap (rep x) := rfl

variable [IsAlgClosed k]

/-- The unit endomorphism acts as the identity on the complex Lie algebra. -/
theorem lieEnd_one : lieEnd (1 : endRing G) = LinearMap.id := by
  rw [lieEnd_eq, lieMap_congr (rep 1) Represented.id hom_one, lieMap_id]

/-- The zero endomorphism acts as zero on the complex Lie algebra. -/
theorem lieEnd_zero : lieEnd (0 : endRing G) = 0 := by
  rw [lieEnd_eq, lieMap_congr (rep 0) Represented.zero hom_zero, lieMap_zero]

/-- The Lie action preserves addition of endomorphisms. -/
theorem lieEnd_add (x y : endRing G) : lieEnd (x + y) = lieEnd x + lieEnd y := by
  rw [lieEnd_eq, lieEnd_eq, lieEnd_eq, lieMap_congr _ ((rep x).add (rep y)) (hom_add x y),
    lieMap_add (rep x) (rep y)]

/-- The Lie action sends a product of endomorphisms to a composite of linear maps. -/
theorem lieEnd_mul (x y : endRing G) : lieEnd (x * y) = lieEnd x ∘ₗ lieEnd y := by
  rw [lieEnd_eq, lieEnd_eq, lieEnd_eq, lieMap_congr _ ((rep x).comp (rep y)) (hom_mul x y),
    lieMap_comp (rep y) (rep x)]

/-- A map of a ring to linear endomorphisms, with the axioms stated for linear maps. -/
theorem exists_ringHom_end {R V : Type*} [Ring R] [AddCommGroup V] [Module ℂ V]
    (D : R → V →ₗ[ℂ] V) (h1 : D 1 = LinearMap.id) (h0 : D 0 = 0)
    (ha : ∀ x y, D (x + y) = D x + D y) (hm : ∀ x y, D (x * y) = D x ∘ₗ D y) :
    ∃ φ : R →+* Module.End ℂ V, ∀ x, φ x = D x :=
  ⟨{ toFun := D, map_one' := h1, map_zero' := h0, map_add' := ha, map_mul' := hm }, fun _ => rfl⟩

/-- The action of the endomorphism ring on the complex Lie algebra is a ring homomorphism. -/
theorem exists_lieHom (G : AbVar k) :
    ∃ D : endRing G →+* Module.End ℂ (LieC G), ∀ x : endRing G, D x = lieEnd x :=
  exists_ringHom_end lieEnd lieEnd_one lieEnd_zero lieEnd_add lieEnd_mul

/-- A finite-dimensional complex representation of the endomorphism ring in which the rank of an
endomorphism is the dimension of its image, and which is faithful. The construction of the
complex Lie algebra is hidden behind this structure. -/
structure LieRep (G : AbVar k) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- The action. -/
  D : endRing G →+* Module.End ℂ V
  /-- The rank is the dimension of the image. -/
  dimN_act : ∀ x : endRing G, dimN (act (rep x) '' (Set.univ : Set G.sch.left)) =
    Module.finrank ℂ (LinearMap.range (D x))
  /-- The rank of the identity is the dimension of the variety. -/
  finrank_eq : (Module.finrank ℂ V : WithBot ℕ∞) = G.dim
  /-- The action is faithful. -/
  eq_zero : ∀ x : endRing G, D x = 0 → x = 0

/-- The dimension of the image of an endomorphism is the rank of its differential. -/
theorem RegularEnd.dimN_act_lieEnd (h : RegularEnd G) (x : endRing G) :
    dimN (act (rep x) '' (Set.univ : Set G.sch.left)) =
      Module.finrank ℂ (LinearMap.range (lieEnd x)) := by
  have hirr : IrreducibleSpace G.sch.left :=
    inferInstanceAs (IrreducibleSpace G.toTC.toScheme)
  obtain ⟨φ, hφ⟩ := id (rep x)
  obtain ⟨H, hH⟩ := image_subgroup φ hφ
  have hp (p : G.Point k) : p ∈ H.points ↔ ∃ t, hom x t = p := by
    rw [Subvariety.mem_points H, hH, image_membership hφ]
  have hc := act_isClosedMap (rep x) _ isClosed_univ
  have hS : act (rep x) '' (Set.univ : Set G.sch.left) = H.carrier := by
    have key (p : G.Point k) :
        image p ∈ act (rep x) '' (Set.univ : Set G.sch.left) ↔ image p ∈ H.carrier := by
      rw [mem_act (rep x) isClosed_univ, ← Subvariety.mem_points H, hp]
      simp
    exact (closed_subset_of_points hc H.closed fun p => (key p).mp).antisymm
      (closed_subset_of_points H.closed hc fun p => (key p).mpr)
  have h1 := dimN_eq (isIrreducible_act (rep x) (IrreducibleSpace.isIrreducible_univ G.sch.left))
  have h2 := finrank_range_lieMap h (rep x) hp
  rw [← lieEnd_eq] at h2
  have h3 : topologicalKrullDim (act (rep x) '' (Set.univ : Set G.sch.left)) = H.dim := by
    rw [hS]
    rfl
  exact_mod_cast h1.trans (h3.trans h2.symm)

/-- An endomorphism with zero Lie action is zero under Poincaré reducibility. -/
theorem RegularEnd.eq_zero_of_lieEnd (h : RegularEnd G) {x : endRing G} (hx : lieEnd x = 0) :
    x = 0 := by
  rw [lieEnd_eq] at hx
  exact Subtype.ext (eq_zero_of_lieMap_eq_zero h (rep x) hx)

/-- The complex Lie algebra is such a representation. -/
theorem RegularEnd.exists_lieRep (h : RegularEnd G) :
    ∃ R : LieRep G (LieC G), ∀ x : endRing G, R.D x = lieEnd x := by
  obtain ⟨D, hD⟩ := exists_lieHom G
  exact ⟨⟨D, fun x => by rw [hD, h.dimN_act_lieEnd], finrank_lieC G,
    fun x hx => h.eq_zero_of_lieEnd ((hD x).symm.trans hx)⟩, hD⟩

end

end SectionConjecture.Phase2.HighProjection
