import SectionConjecture.Phase2.AllHigh.Directions
import SectionConjecture.Phase2.AllHigh.Tangent

/-!
# Uniform tangent positivity

The first part of `prop:tangent` of §3 of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`03-tangent.tex`, lines 388–452). If the limiting homomorphism `Φ = ∑ a, w a • F a` satisfies the
projection exclusion `eq:excluded-tangent-configuration`, then `P_Z(g) > 0` for all real
homomorphisms `g` near `Φ`, all large indices and all subproducts `Z` of the parents through the
marked points. The proof uses the product tangent obstruction and the finite directions.
-/

open SAV CategoryTheory AlgebraicGeometry Module
open Filter (atTop)
open scoped Topology
open SectionConjecture.Phase2.HighProjection (dimN dimN_eq dimN_mono dimN_singleton)

namespace SectionConjecture.Phase2.AllHigh

noncomputable section

open AV

variable {k : Type} [Field k] [IsAlgClosed k] [Algebra k ℂ] {G : AbVar k}

/-- The image of the product direction `∏ range (B j)` under the real matrix `∑ a, w a • F a` of
endomorphisms, computed from the compositions with the `B j`. The Lie algebra of `G` is any complex
vector space `W` with differentials `D` of the represented endomorphisms. -/
def directionImage {W : Type*} [AddCommGroup W] [Module ℂ W]
    (D : ∀ g : G.Point k →+ G.Point k, Represented g → (W →ₗ[ℂ] W)) {s m : ℕ}
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (w : Fin m → ℝ) (B : Fin s → (G.Point k →+ G.Point k)) (hB : ∀ j, Represented (B j)) :
    Submodule ℂ (Fin s → W) :=
  Submodule.span ℂ (Set.range fun x : Fin s → W => fun l : Fin s =>
    ∑ a, ∑ j, (w a : ℂ) • D _ ((hF a l j).comp (hB j)) (x j))

omit [IsAlgClosed k] [Algebra k ℂ] in
/-- `directionImage` is the image of the product of the ranges. -/
theorem map_pi_range_eq_directionImage {W : Type*} [AddCommGroup W] [Module ℂ W]
    (D : ∀ g : G.Point k →+ G.Point k, Represented g → (W →ₗ[ℂ] W))
    (hD : ∀ (f g : G.Point k →+ G.Point k) (hf : Represented f) (hg : Represented g)
      (h : Represented (g.comp f)) (v : W), D _ h v = D _ hg (D _ hf v)) {s m : ℕ}
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (w : Fin m → ℝ) (B : Fin s → (G.Point k →+ G.Point k)) (hB : ∀ j, Represented (B j)) :
    (Submodule.pi Set.univ fun l => LinearMap.range (D _ (hB l))).map
      (matrixMap (fun a l j => D _ (hF a l j)) fun a => (w a : ℂ)) =
      directionImage D F hF w B hB :=
  map_pi_range (fun a l j => D _ (hF a l j)) (fun a => (w a : ℂ)) (fun l => D _ (hB l)) _
    fun x l => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
      congrArg ((w a : ℂ) • ·) (hD _ _ (hB j) (hF a l j) _ (x j))

/-- The projection exclusion `eq:excluded-tangent-configuration` of §3 (`03-tangent.tex`), where the
Lie algebra of `G` is given by `W` and `D` as in `directionImage`. `HighProjectionExcluded` of
`SectionConjecture.Phase2.PrefixSequence` is the case of the tangent space at the origin. The
parameters `W` and `D` allow passing between two descriptions of this space without unfolding
it. -/
def DirectionExclusion {W : Type*} [AddCommGroup W] [Module ℂ W]
    (D : ∀ g : G.Point k →+ G.Point k, Represented g → (W →ₗ[ℂ] W)) {s m : ℕ}
    (Y : Fin s → Set G.sch.left) (y : ℕ → Fin s → G.Point k)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (w : Fin m → ℝ) : Prop :=
  ∀ (C : Fin s → Subvariety G) (B : Fin s → (G.Point k →+ G.Point k))
    (hB : ∀ j, Represented (B j)), (∀ j p, p ∈ (C j).points ↔ ∃ t, B j t = p) →
      (∃ j, B j ≠ 0) → ∀ᶠ i in atTop, ∀ Z : Fin s → Set G.sch.left,
        (∀ l, IsClosed (Z l) ∧ IsIrreducible (Z l) ∧ image (y i l) ∈ Z l ∧
          Z l ⊆ Y l ∩ (shift (y i l)).left ⁻¹' (C l).carrier) →
        (∑ l, topologicalKrullDim (Z l)) <
          (finrank ℂ (directionImage D F hF w B hB) : WithBot ℕ∞)

/-- The matrix `F a` of endomorphisms on the Lie algebra of the product `G ^ s`. -/
def lieSlice {s m : ℕ} (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (a : Fin m) : (Fin s → LieC G) →ₗ[ℂ] (Fin s → LieC G) :=
  LinearMap.pi fun l => ∑ j, lieEntry F hF a l j ∘ₗ LinearMap.proj j

omit [IsAlgClosed k] in
/-- The matrix action is linear in the coefficients. -/
theorem lieMatrix_eq_sum {s m : ℕ} (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (q : Fin m → ℝ) :
    lieMatrix F hF q = ∑ a, (q a : ℂ) • lieSlice F hF a :=
  matrixMap_eq_sum (lieEntry F hF) fun a => (q a : ℂ)

/-- The image of a product direction under `lieMatrix`. -/
theorem map_lieMatrix_pi_range {s m : ℕ} (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (w : Fin m → ℝ)
    (B : Fin s → (G.Point k →+ G.Point k)) (hB : ∀ j, Represented (B j)) :
    (Submodule.pi Set.univ fun l => LinearMap.range (lieMap (hB l))).map (lieMatrix F hF w) =
      directionImage (@lieMap k _ G G _) F hF w B hB :=
  map_pi_range_eq_directionImage (@lieMap k _ G G _)
    (fun _ _ hf hg h v => lieMap_comp_apply hf hg h v) F hF w B hB

/-- A strict lower bound for the rank of the limiting matrix on a product direction persists near
the limit (`03-tangent.tex`, lines 440–449). -/
theorem eventually_sum_dimN_lt {s m : ℕ} (Y : Fin s → Set G.sch.left)
    (y : ℕ → Fin s → G.Point k) (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (w : Fin m → ℝ) (C : Fin s → Subvariety G)
    (B : Fin s → (G.Point k →+ G.Point k)) (hB : ∀ j, Represented (B j))
    (hC : ∀ j p, p ∈ (C j).points ↔ ∃ t, B j t = p) (hne : ∃ j, B j ≠ 0)
    (hexcl : DirectionExclusion (@lieMap k _ G G _) Y y F hF w) :
    ∀ᶠ p : (Fin m → ℝ) × ℕ in 𝓝 w ×ˢ atTop, ∀ Z : Fin s → Set G.sch.left,
      (∀ l, IsClosed (Z l) ∧ IsIrreducible (Z l) ∧ image (y p.2 l) ∈ Z l ∧
        Z l ⊆ Y l ∩ (shift (y p.2 l)).left ⁻¹' (C l).carrier) →
      ∑ l, dimN (Z l) < finrank ℂ ((Submodule.pi Set.univ fun l =>
        LinearMap.range (lieMap (hB l))).map (lieMatrix F hF p.1)) := by
  have h := hexcl C B hB hC hne
  rw [← map_lieMatrix_pi_range] at h
  have h2 := eventually_finrank_map_le (lieSlice F hF)
    (Submodule.pi Set.univ fun l => LinearMap.range (lieMap (hB l))) w
  filter_upwards [h2.prod_mk h] with p hp Z hZ
  have h3 := hp.2 Z hZ
  have h4 := hp.1
  rw [← lieMatrix_eq_sum, ← lieMatrix_eq_sum] at h4
  refine lt_of_lt_of_le ?_ h4
  rw [Finset.sum_congr rfl fun l _ => (dimN_eq (hZ l).2.1).symm] at h3
  exact_mod_cast h3

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- **Uniform tangent positivity**, §3, `prop:tangent`, first part (`03-tangent.tex`, lines
388–452). The hypothesis is the projection exclusion `eq:excluded-tangent-configuration` for the
real matrix `∑ a, w a • F a`. If `P_Z(g) = 0` for some `Z` through the marked points at an index
`i` and a coefficient vector near `w`, the product tangent obstruction gives a direction with large
local fibers, which may be taken from a fixed finite set. For each of these finitely many
directions the exclusion holds for large `i`, and the rank does not drop near `w`. -/
theorem eventually_tangentPositive {s m : ℕ} (Y : Fin s → Set G.sch.left)
    (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l)) (y : ℕ → Fin s → G.Point k)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (w : Fin m → ℝ)
    (hexcl : DirectionExclusion (@lieMap k _ G G _) Y y F hF w) :
    ∀ᶠ p : (Fin m → ℝ) × ℕ in 𝓝 w ×ˢ atTop, TangentPositive Y F hF (y p.2) p.1 := by
  obtain ⟨D, hD, hdir⟩ := exists_finite_directions Y hYc hYi
  choose b hb hbH using fun H : Subvariety G => exists_endomorphism_range H
  let U (H : Fin s → Subvariety G) : Submodule ℂ (Fin s → LieC G) :=
    Submodule.pi Set.univ fun l => LinearMap.range (lieMap (hb (H l)))
  have hgood (H : Fin s → Subvariety G) :
      ∀ᶠ p : (Fin m → ℝ) × ℕ in 𝓝 w ×ˢ atTop, (∃ j, b (H j) ≠ 0) →
        ∀ Z : Fin s → Set G.sch.left,
          (∀ l, IsClosed (Z l) ∧ IsIrreducible (Z l) ∧ image (y p.2 l) ∈ Z l ∧
            Z l ⊆ Y l ∩ (shift (y p.2 l)).left ⁻¹' (H l).carrier) →
          ∑ l, dimN (Z l) < finrank ℂ ((U H).map (lieMatrix F hF p.1)) := by
    by_cases hne : ∃ j, b (H j) ≠ 0
    swap
    · exact Filter.Eventually.of_forall fun _ h => absurd h hne
    filter_upwards [eventually_sum_dimN_lt Y y F hF w H (fun j => b (H j)) (fun j => hb _)
      (fun j => hbH _) hne hexcl] with p hp _ Z hZ
    exact hp Z hZ
  have hfin : (Set.univ.pi D).Finite := Set.Finite.pi' hD |>.subset fun H hH l =>
    hH l (Set.mem_univ l)
  filter_upwards [(Filter.eventually_all_finite hfin).mpr fun H _ => hgood H] with p hp Z hZ
  by_contra hbad
  obtain ⟨C, B, hB, hC, hobs⟩ := exists_product_obstruction Z (fun l => (hZ l).1)
    (fun l => (hZ l).2.1) _ hbad
  obtain ⟨K, hK, hlt⟩ := hobs (y p.2) fun l => (hZ l).2.2.1
  rw [Finset.sum_congr rfl fun l _ => (dimN_eq (hK l).2.1).symm] at hlt
  obtain ⟨H, hHD, K', hK', hlt'⟩ := hdir (lieMatrix F hF p.1) (y p.2) C B hB hC K
    (fun l => ⟨(hK l).1, (hK l).2.1, (hK l).2.2.1, fun x hx =>
      ⟨(hZ l).2.2.2 ((hK l).2.2.2 hx).1, ((hK l).2.2.2 hx).2⟩⟩) (by exact_mod_cast hlt)
  have h5 := hlt' (fun l => b (H l)) (fun l => hb _) fun l => hbH _
  refine absurd (hp H (fun l _ => hHD l) ?_ K' hK') h5.not_gt
  -- A direction with fibers of positive dimension is not zero.
  by_contra hzero
  push Not at hzero
  have h6 : ∑ l, dimN (K' l) = 0 := Finset.sum_eq_zero fun l _ => by
    have hsub : K' l ⊆ {image (y p.2 l)} := closed_subset_of_points (hK' l).1 (isClosed_image _)
      fun x hx => by
        obtain ⟨t, ht⟩ := (hbH (H l) _).mp ((mem_coset_iff _ _ _).mp ((hK' l).2.2.2 hx).2)
        rw [hzero l, AddMonoidHom.zero_apply] at ht
        rw [Set.mem_singleton_iff, sub_eq_zero.mp ht.symm]
    have h7 := dimN_mono (hK' l).2.1 isIrreducible_singleton hsub
    rw [dimN_singleton] at h7
    omega
  omega

end

end SectionConjecture.Phase2.AllHigh
