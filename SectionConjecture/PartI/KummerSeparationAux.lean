import SectionConjecture.AbelianVarieties.Subvariety.Image
import SectionConjecture.AbelianVarieties.Subvariety.Relative
import SectionConjecture.AbelianVarieties.Subvariety.Vertical
import SectionConjecture.Foundations.LogHom
import SectionConjecture.LogBound.Extension.Hom
import SectionConjecture.Phase2.PoincareIdempotent
import SectionConjecture.Standard.DualRestriction
import SectionConjecture.Standard.IsogenyInverse
import SectionConjecture.Standard.LangSerreKummer

/-!
# Auxiliary steps for (eq:lonesep) (layerfinite.tex l.53–60)

The steps of `PartI.exists_kummer_separation` other than Lang–Serre:
* torsion points over an extension of the algebraically closed base are rational over the base,
  and multiplication by `m > 0` is onto on points over an algebraically closed extension;
* a point `P ∈ G(L)` lies in a translate `u + D(L)` of an abelian subvariety of least dimension,
  and then `P - u` lies in no translate of a proper abelian subvariety of `D`;
* if `P = (P₂, P₁)` satisfies no relation `N • P₁ = h(P₂) + c`, the identity component of
  `{a | (0, a) ∈ D}` has positive dimension.
-/

open CategoryTheory AlgebraicGeometry SAV
open scoped MonObj
open OAI.ArithmeticGeometry.OrdinaryLocus.Openness

namespace SectionConjecture.PartI

open AV

noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k]

/-- Torsion points over any field extension `K` of the algebraically closed field `k` are
rational over `k`: the kernel of `m_G` is finite over `k`, so a `K`-point of it lies over a
closed point, whose residue field is `k`. -/
theorem exists_map_eq_of_nsmul_eq_zero {G : AbVar k} {K : Type} [Field K] [Algebra k K]
    {m : ℕ} (hm : 0 < m) {T : G.Point K} (hT : m • T = 0) :
    ∃ x : G.Point k, G.map (Algebra.ofId k K) x = T := by
  sorry

/-- Multiplication by `m > 0` is onto on points over an algebraically closed extension `K` of
`k`: it is a finite surjective morphism, and the fibre over a `K`-point has a `K`-point. -/
theorem nsmul_surjective_extension (G : AbVar k) (K : Type) [Field K] [Algebra k K]
    [IsAlgClosed K] {m : ℕ} (hm : 0 < m) :
    Function.Surjective (fun x : G.Point K => m • x) := by
  have : Smooth G.sch.hom := smooth_of_grpObj G.sch.hom
  have : IsFinite ((𝟙 G.sch) ^ m).left := Standard.isFinite_times G hm
  have hs : Surjective ((𝟙 G.sch) ^ m).left :=
    (FieldMultiplicationFlat.Construction.surjective_flat_multiplication_of_isFinite G.sch m).1
  intro x
  obtain ⟨y, hy⟩ := lift_in_image ((𝟙 G.sch) ^ m) x (hs.surj (image x))
  refine ⟨y, Additive.toMul.injective ?_⟩
  change (Additive.toMul y) ^ m = Additive.toMul x
  rw [← Category.comp_id (Additive.toMul y), ← MonObj.comp_pow]
  exact hy

/-- The embedding of an abelian subvariety commutes with change of the field of values. -/
theorem _root_.SectionConjecture.AV.Subvariety.embed_map {G : AbVar k}
    (D : Subvariety G) {K M : Type} [Field K] [Algebra k K] [Field M] [Algebra k M]
    (e : K →ₐ[k] M) (y : D.variety.Point K) :
    D.embed (D.variety.map e y) = G.map e (D.embed y) := by
  change Additive.ofMul ((specMap e ≫ Additive.toMul y) ≫ D.varietyInclusion) =
    Additive.ofMul (specMap e ≫ Additive.toMul y ≫ D.varietyInclusion)
  rw [Category.assoc]

/-- A point `P ∈ G(L)` lies in a translate `u + D(L)`, `u ∈ G(k)`, of an abelian subvariety `D`
of least dimension (`D = G` is one such). Then `P - u`, as a point of `D`, lies in no translate
of a proper abelian subvariety of `D`, since that would be a smaller translate in `G`. -/
theorem exists_minimal_translate {G : AbVar k} {L : Type} [Field L] [Algebra k L]
    (P : G.Point L) :
    ∃ (D : Subvariety G) (u : G.Point k) (R : D.variety.Point L),
      D.embed R = P - G.map (Algebra.ofId k L) u ∧
      ∀ (B : Subvariety D.variety) (x : D.variety.Point k),
        image (R - D.variety.map (Algebra.ofId k L) x) ∈ B.carrier → D.variety.dim ≤ B.dim := by
  classical
  let S : Set (WithBot ℕ∞) := {e | ∃ (D : Subvariety G) (u : G.Point k)
    (R : D.variety.Point L), D.embed R = P - G.map (Algebra.ofId k L) u ∧ D.dim = e}
  have hS : S.Nonempty := by
    obtain ⟨R, hR⟩ := ((Subvariety.whole G).range_embed P).mpr (Set.mem_univ _)
    exact ⟨_, Subvariety.whole G, 0, R, by rw [hR, map_zero, sub_zero], rfl⟩
  obtain ⟨D, u, R, hR, hdim⟩ := wellFounded_lt.min_mem S hS
  refine ⟨D, u, R, hR, fun B x hB => ?_⟩
  have he : P - G.map (Algebra.ofId k L) (u + D.embed x) =
      D.embed (R - D.variety.map (Algebra.ofId k L) x) := by
    rw [map_sub, D.embed_map, hR, map_add]
    abel
  have hP : image (P - G.map (Algebra.ofId k L) (u + D.embed x)) ∈ (D.push B).carrier := by
    rw [he]
    exact ⟨_, hB, rfl⟩
  obtain ⟨R', hR'⟩ := ((D.push B).range_embed _).mpr hP
  have hmin := wellFounded_lt.not_lt_min S
    (show (D.push B).dim ∈ S from ⟨D.push B, u + D.embed x, R', hR', rfl⟩)
  rw [← hdim, D.push_dim] at hmin
  rw [D.variety_dim]
  exact not_lt.mp hmin

/-- The nonvanishing step of (eq:lonesep) (layerfinite.tex l.53–60). Let `D ⊆ A₂ × A₁` be an
abelian subvariety with `(P₂, P₁) - u ∈ D(L)`, where `P₁` and `P₂` satisfy no relation
`N • P₁ = h(P₂) + c`. Then the identity component of `{a | (0, a) ∈ D}` has positive dimension.
Otherwise the kernel of `pr₁ : D → pr₁(D)` is killed by some `n`. Invert `pr₁` up to `n`
(`Standard.exists_isogeny_inverse`), and project `A₂` onto `pr₁(D)` up to some `M`
(`Phase2.exists_subvariety_idempotent`). This gives a homomorphism `h : A₂ → A₁` with
`n M • a = h(b)` for `(b, a) ∈ D(k)`, hence over `L`, and then `n M • P₁ = h(P₂) + c`. -/
theorem pos_dim_identityComponent_vertical [CharZero k] {A₁ A₂ : AbVar k} {L : Type} [Field L]
    [Algebra k L] (D : Subvariety (A₂.prod A₁)) (u : (A₂.prod A₁).Point k)
    (P₁ : A₁.Point L) (P₂ : A₂.Point L)
    (hD : image (prodPoint P₂ P₁ - (A₂.prod A₁).map (Algebra.ofId k L) u) ∈ D.carrier)
    (hrel : ∀ (N : ℕ) (h : A₂.sch ⟶ A₁.sch) [IsMonHom h] (c : A₁.Point k), 0 < N →
      N • P₁ ≠ homPoint h L P₂ + A₁.map (Algebra.ofId k L) c) :
    0 < (identityComponent D.vertical D.vertical_closed D.vertical_zero D.vertical_sub).dim := by
  sorry

end

end SectionConjecture.PartI
