import SectionConjecture.Standard.OrbitShapiroFinrank
import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation

/-!
# Shapiro's lemma and restriction to a normal subgroup

Let `Y` be the space of functions on a finite `G`-set `I` with values in `X`, with the diagonal
action, and let `ι : N → G` have normal image. The rank of restriction `Hⁿ(G, Y) → Hⁿ(N, Y)` is
the sum over the orbits of `G` on `I` of the ranks of restriction
`Hⁿ(G_x, X) → Hⁿ(N_x, X)` on the stabilizers (`finrank_range_map_eq_sum`). Under Shapiro's
lemma for `G` and for `N` the component of restriction at a point `q x` of the orbit of `x` is
restriction on `G_x` followed by conjugation by `q`, since inner automorphisms act trivially on
`Hⁿ(G, Y)` (`map_eq_id_of_inner`).
-/

noncomputable section

open CategoryTheory ContRepresentation TauCeti

namespace SectionConjecture.Standard

section Inner

open _root_.ContinuousCohomology TauCeti.ContinuousCohomology _root_.TopRep

variable {k : Type} [Ring k] [TopologicalSpace k] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] {X : TopRep k G}

/-- **Inner automorphisms act trivially on continuous cohomology**, for any coefficients. For
`g : G`, the compatible pair of `x ↦ g⁻¹ x g` and the action of `g` on the coefficients induces
the identity of `Hⁿ(G, X)` (J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*,
2nd ed., Prop. 1.6.3). This is TauCeti's `TauCeti.ContinuousCohomology.map_eq_id_of_inner`
without its hypothesis that `X` is smooth discrete, which its proof does not use: the prism
operator of right translation is a homotopy on the coinduced resolution of any `X`. -/
theorem map_eq_id_of_inner (g : G) (φ : G →ₜ* G) (hφ : ∀ x, φ x = g⁻¹ * x * g)
    (f : TopRep.res (φ : G →* G) X ⟶ X) (hf : ∀ v, f.hom v = X.ρ g v) (n : ℕ) :
    map φ f n = 𝟙 (continuousCohomology n X) := by
  classical
  let K := homogeneousCochains X
  let h : ∀ i j, (ComplexShape.up ℕ).Rel j i → (K.X i ⟶ K.X j) := fun i j hij => by
    obtain rfl := hij
    exact TopModuleCat.ofHom ((translateHomotopy X g (j + 1)).restrict
      (fun _ hv => translateHomotopy_mem_invariants X g hv))
  have heq : cochainsMap φ f - 𝟙 K = Homotopy.nullHomotopicMap' h := by
    ext i v : 3
    apply Subtype.ext
    simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f]
    have hs := TopModuleCat.hom_sub k ((cochainsMap φ f).f i) (𝟙 (K.X i))
    dsimp only [TopModuleCat.Hom.hom] at hs
    rw [hs, sub_apply,
      TopModuleCat.hom_id k (K.X i), ContinuousLinearMap.id_apply, Submodule.coe_sub,
      coe_cochainsMap_f_apply,
      resolutionMap_hom_apply_eq_resolutionTranslate g φ hφ f hf,
      (ContRepresentation.mem_invariants _).1 v.2 g]
    have hh (j : ℕ) (w : K.X (j + 1)) :
        (h (j + 1) j (ComplexShape.up_mk _ _ rfl) w).1 = translateHomotopy X g (j + 1) w.1 := rfl
    have hd (j : ℕ) (w : K.X j) :
        (K.d j (j + 1) w).1 = (d X (j + 1)).hom w.1 :=
      homogeneousCochains.d_apply X j w
    cases i with
    | zero =>
      rw [Homotopy.nullHomotopicMap'_f_of_not_rel_right
        (ComplexShape.up_mk 0 1 rfl) (by simp)]
      simp only [ConcreteCategory.comp_apply]
      rw [hh, hd]
      have hid := d_translateHomotopy_add_translateHomotopy_d X g 0 v.1
      simpa only [translateHomotopy_zero, zero_apply, _root_.map_zero, zero_add]
        using hid.symm
    | succ i =>
      rw [Homotopy.nullHomotopicMap'_f
        (ComplexShape.up_mk i (i + 1) rfl)
        (ComplexShape.up_mk (i + 1) (i + 1 + 1) rfl)]
      have ha := TopModuleCat.hom_add k
        (K.d (i + 1) (i + 1 + 1) ≫ h _ _ (ComplexShape.up_mk _ _ rfl))
        (h _ _ (ComplexShape.up_mk _ _ rfl) ≫ K.d i (i + 1))
      dsimp only [TopModuleCat.Hom.hom] at ha
      rw [ha, add_apply, Submodule.coe_add]
      simp only [ConcreteCategory.comp_apply]
      rw [hh, hd, hd, hh]
      exact (d_translateHomotopy_add_translateHomotopy_d X g (i + 1) v.1).symm.trans
        (add_comm _ _)
  have ho : Homotopy (cochainsMap φ f) (𝟙 K) :=
    Homotopy.equivSubZero.symm
      (heq.symm ▸ Homotopy.nullHomotopy' h)
  exact (ho.homologyMap_eq n).trans (HomologicalComplex.homologyMap_id K n)

end Inner

/-- The rank of a block diagonal map is the sum of the ranks of its blocks. -/
theorem LinearMap.finrank_range_piMap {R κ : Type*} [Field R] [Fintype κ] {M M' : κ → Type*}
    [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] [∀ k, AddCommGroup (M' k)]
    [∀ k, Module R (M' k)] [∀ k, FiniteDimensional R (M k)] (f : ∀ k, M k →ₗ[R] M' k) :
    Module.finrank R (LinearMap.range (LinearMap.piMap f)) =
      ∑ k, Module.finrank R (LinearMap.range (f k)) := by
  classical
  have hf : LinearMap.piMap f =
      (LinearMap.piMap fun k ↦ (LinearMap.range (f k)).subtype) ∘ₗ
        LinearMap.piMap fun k ↦ (f k).rangeRestrict := rfl
  have hs : Function.Surjective (LinearMap.piMap fun k ↦ (f k).rangeRestrict) := fun b ↦
    ⟨fun k ↦ ((f k).surjective_rangeRestrict (b k)).choose,
      funext fun k ↦ ((f k).surjective_rangeRestrict (b k)).choose_spec⟩
  have hi : Function.Injective (LinearMap.piMap fun k ↦ (LinearMap.range (f k)).subtype) :=
    fun a b h ↦ funext fun k ↦ Subtype.ext (congrFun h k)
  rw [hf, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hs),
    LinearMap.finrank_range_of_inj hi, Module.finrank_pi_fintype]

namespace OrbitShapiro

open _root_.ContinuousCohomology

/-- Two compatible pairs with equal homomorphisms and pointwise equal coefficient maps induce the
same map on continuous cohomology. -/
theorem map_eq_map {R : Type} [Ring R] [TopologicalSpace R] {H K : Type} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] {A : TopRep R K} {B : TopRep R H} {φ ψ : H →ₜ* K} (h : φ = ψ)
    (f : TopRep.res (φ : H →* K) A ⟶ B) (g : TopRep.res (ψ : H →* K) A ⟶ B)
    (hfg : ∀ v, f.hom v = g.hom v) (n : ℕ) : map φ f n = map ψ g n := by
  subst h
  congr 1
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  exact ContinuousLinearMap.ext hfg

variable {R : Type} [Field R] [TopologicalSpace R]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {I : Type} [MulAction G I] [Finite I] {X Y : TopRep.{0} R G}
  {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [CompactSpace N] [T2Space N] [TotallyDisconnectedSpace N]

/-- **Shapiro's lemma for restriction to a normal subgroup.** Let `ι : N → G` be a continuous
homomorphism with normal image, with conjugation by `q ∈ G` lifted to continuous endomorphisms
`c q` of `N`. For a set of representatives `r` of the orbits of `G` on `I`, with open
stabilizers and finite-dimensional cohomology on them, the rank of restriction
`Hⁿ(G, Y) → Hⁿ(N, Y)` is the sum over the orbits of the ranks of restriction
`Hⁿ(G_{rₖ}, X) → Hⁿ(N_{rₖ}, X)` on the stabilizers, where `N_{rₖ}` is the preimage of `G_{rₖ}`.

By Shapiro's lemma (J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd
ed., Prop. 1.6.4), `Hⁿ(G, Y) ≅ ∏ₖ Hⁿ(G_{rₖ}, X)`, and a class `z` of `Hⁿ(N, Y)` vanishes iff its
evaluations on all the stabilizers `N_y` vanish. For `y = q rₖ` the evaluation at `y` of the
restriction of `a` is the evaluation at `rₖ` conjugated by `q`, since `q` acts trivially on
`Hⁿ(G, Y)` (NSW Prop. 1.6.3, `map_eq_id_of_inner`). So `a` restricts to zero iff each of its
Shapiro components restricts to zero on `N_{rₖ}`, and the rank is the sum. -/
theorem finrank_range_map_eq_sum (d : Coordinates G I X Y) (ι : N →ₜ* G) (c : G → N →ₜ* N)
    (hc : ∀ q x, ι (c q x) = q⁻¹ * ι x * q) {κ : Type} [Fintype κ] (r : κ → I)
    (hopen : ∀ i : I, IsOpen (MulAction.stabilizer G i : Set G))
    (hcover : ∀ i : I, ∃ k, i ∈ MulAction.orbit G (r k))
    (hdisj : ∀ k k', r k ∈ MulAction.orbit G (r k') → k = k')
    (j : ∀ k, (MulAction.stabilizer G (r k)).comap (ι : N →* G) →ₜ* MulAction.stabilizer G (r k))
    (hj : ∀ k x, (j k x : G) = ι x) (n : ℕ)
    (hfin : ∀ k, FiniteDimensional R
      (continuousCohomology n (TopRep.res (MulAction.stabilizer G (r k)).subtype X))) :
    Module.finrank R (LinearMap.range (map ι (X := Y) (𝟙 _) n).hom.toLinearMap) =
      ∑ k, Module.finrank R (LinearMap.range (map (j k)
        (X := TopRep.res (MulAction.stabilizer G (r k)).subtype X) (𝟙 _) n).hom.toLinearMap) := by
  classical
  let _ : MulAction N I := MulAction.compHom I (ι : N →* G)
  let dN : Coordinates N I (TopRep.res (ι : N →* G) X) (TopRep.res (ι : N →* G) Y) :=
    { e := d.e
      comm := fun x i y ↦ d.comm (ι x) i y }
  let res := (map ι (X := Y) (𝟙 _) n).hom.toLinearMap
  let rk := fun k ↦ (map (j k) (X := TopRep.res (MulAction.stabilizer G (r k)).subtype X)
    (𝟙 _) n).hom.toLinearMap
  let Ψ := LinearMap.pi fun k ↦ (sh d (r k) n).hom.toLinearMap
  have hΨ : Function.Bijective Ψ := bijective_pi_sh d r hopen hcover hdisj n
  have hopenN (i : I) : IsOpen (MulAction.stabilizer N i : Set N) :=
    (hopen i).preimage ι.continuous
  -- Evaluation at `rₖ` on the preimage `N_{rₖ}` of the stabilizer.
  let evN (k : κ) : TopRep.res (permRep.subtypeHom
        ((MulAction.stabilizer G (r k)).comap (ι : N →* G)) :
          (MulAction.stabilizer G (r k)).comap (ι : N →* G) →* N)
        (TopRep.res (ι : N →* G) Y) ⟶
      TopRep.res (j k : (MulAction.stabilizer G (r k)).comap (ι : N →* G) →*
          MulAction.stabilizer G (r k))
        (TopRep.res (MulAction.stabilizer G (r k)).subtype X) :=
    TopRep.ofHom
      { toContinuousLinearMap := (ContinuousLinearMap.proj (r k)).comp d.e.toContinuousLinearMap
        isIntertwining' := fun x ↦ ContinuousLinearMap.ext fun y ↦ by
          change d.e (Y.ρ (ι x) y) (r k) = X.ρ (j k x : G) (d.e y (r k))
          have h := d.comm (ι x) (r k) y
          rw [show ι x • r k = r k from x.2.out] at h
          rw [h, hj] }
  -- Shapiro for `G`, then restriction to `N_{rₖ}`, is restriction to `N`, then evaluation.
  have hfact (k : κ) (a : continuousCohomology n Y) : rk k (sh d (r k) n a) =
      map (permRep.subtypeHom ((MulAction.stabilizer G (r k)).comap (ι : N →* G))) (evN k) n
        (res a) := by
    change (map (permRep.subtypeHom _) (eval d (r k)) n ≫ map (j k) (𝟙 _) n) a =
      (map ι (𝟙 _) n ≫ map (permRep.subtypeHom _) (evN k) n) a
    have e1 := map_comp (permRep.subtypeHom (MulAction.stabilizer G (r k))) (j k)
      (eval d (r k)) (𝟙 _) n
    have e2 := map_comp ι (permRep.subtypeHom ((MulAction.stabilizer G (r k)).comap
      (ι : N →* G))) (𝟙 _) (evN k) n
    rw [← e1, ← e2]
    have hφ : (permRep.subtypeHom (MulAction.stabilizer G (r k))).comp (j k) =
        ι.comp (permRep.subtypeHom ((MulAction.stabilizer G (r k)).comap (ι : N →* G))) :=
      ContinuousMonoidHom.ext fun x ↦ hj k x
    congr 2
    exact map_eq_map hφ _ _ (fun _ ↦ rfl) n
  have hker (a : continuousCohomology n Y) : res a = 0 ↔ ∀ k, rk k (sh d (r k) n a) = 0 := by
    constructor
    · intro h k
      rw [hfact, h, map_zero]
    · intro h
      -- `res a` vanishes on every stabilizer of `N`, by conjugating to a representative.
      refine eq_zero_of_onH_proj dN n (res a) fun y ↦ ?_
      refine (sh_surjective_and_proj dN y (hopenN y) n).2 _ ?_
      obtain ⟨k, q, rfl⟩ := hcover y
      have hmem (x : MulAction.stabilizer N (q • r k)) :
          c q x ∈ (MulAction.stabilizer G (r k)).comap (ι : N →* G) := by
        have hx : ι x • q • r k = q • r k := MulAction.mem_stabilizer_iff.mp x.2
        change ι (c q x) • r k = r k
        rw [hc, mul_smul, mul_smul, hx, inv_smul_smul]
      let γ : MulAction.stabilizer N (q • r k) →ₜ*
          (MulAction.stabilizer G (r k)).comap (ι : N →* G) :=
        { toMonoidHom :=
            ((c q : N →* N).comp (MulAction.stabilizer N (q • r k)).subtype).codRestrict _ hmem
          continuous_toFun := ((c q).continuous.comp continuous_subtype_val).subtype_mk _ }
      let ρq : TopRep.res (γ : MulAction.stabilizer N (q • r k) →*
            (MulAction.stabilizer G (r k)).comap (ι : N →* G))
          (TopRep.res (j k : (MulAction.stabilizer G (r k)).comap (ι : N →* G) →*
              MulAction.stabilizer G (r k))
            (TopRep.res (MulAction.stabilizer G (r k)).subtype X)) ⟶
            TopRep.res (MulAction.stabilizer N (q • r k)).subtype (TopRep.res (ι : N →* G) X) :=
        TopRep.ofHom
          { toContinuousLinearMap := X.ρ q
            isIntertwining' := fun x ↦ ContinuousLinearMap.ext fun m ↦ by
              change X.ρ q (X.ρ (j k (γ x) : G) m) = X.ρ (ι x) (X.ρ q m)
              rw [hj, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp,
                ← map_mul]
              change X.ρ (q * ι (c q x)) m = X.ρ (ι x * q) m
              rw [hc]
              group }
      let φq : G →ₜ* G :=
        { toFun := fun x ↦ q⁻¹ * x * q
          map_one' := by group
          map_mul' := fun a b ↦ by group
          continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const }
      let fq : TopRep.res (φq : G →* G) Y ⟶ Y :=
        TopRep.ofHom
          { toContinuousLinearMap := Y.ρ q
            isIntertwining' := fun x ↦ ContinuousLinearMap.ext fun v ↦ by
              change Y.ρ q (Y.ρ (q⁻¹ * x * q) v) = Y.ρ x (Y.ρ q v)
              rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp,
                ← map_mul]
              group }
      have hinner : map φq fq n = 𝟙 _ := map_eq_id_of_inner q φq (fun _ ↦ rfl) fq (fun _ ↦ rfl) n
      have hφ : φq.comp (ι.comp (permRep.subtypeHom (MulAction.stabilizer N (q • r k)))) =
          ((permRep.subtypeHom (MulAction.stabilizer G (r k))).comp (j k)).comp γ :=
        ContinuousMonoidHom.ext fun x ↦ by
          change q⁻¹ * ι x * q = (j k (γ x) : G)
          rw [hj]
          exact (hc q x).symm
      have e1 := map_comp (permRep.subtypeHom (MulAction.stabilizer G (r k))) (j k)
        (eval d (r k)) (𝟙 _) n
      have e3 := map_comp ι (permRep.subtypeHom (MulAction.stabilizer N (q • r k))) (𝟙 _)
        (eval dN (q • r k)) n
      have e4 := map_comp φq (ι.comp (permRep.subtypeHom (MulAction.stabilizer N (q • r k)))) fq
        ((TopRep.resFunctor (permRep.subtypeHom (MulAction.stabilizer N (q • r k)) :
            MulAction.stabilizer N (q • r k) →* N)).map
          (𝟙 (TopRep.res (ι : N →* G) Y)) ≫ eval dN (q • r k)) n
      have e5 := map_comp ((permRep.subtypeHom (MulAction.stabilizer G (r k))).comp (j k)) γ
        ((TopRep.resFunctor (j k : (MulAction.stabilizer G (r k)).comap (ι : N →* G) →*
            MulAction.stabilizer G (r k))).map (eval d (r k)) ≫
          𝟙 (TopRep.res (j k : (MulAction.stabilizer G (r k)).comap (ι : N →* G) →*
            MulAction.stabilizer G (r k)) (TopRep.res (MulAction.stabilizer G (r k)).subtype X)))
        ρq n
      have key : map ι (𝟙 _) n ≫
            map (permRep.subtypeHom (MulAction.stabilizer N (q • r k))) (eval dN (q • r k)) n =
          (map (permRep.subtypeHom (MulAction.stabilizer G (r k))) (eval d (r k)) n ≫
            map (j k) (𝟙 _) n) ≫ map γ ρq n := by
        rw [← e3, ← Category.id_comp
          (map (ι.comp (permRep.subtypeHom (MulAction.stabilizer N (q • r k)))) _ n),
          ← hinner, ← e4, ← e1]
        refine Eq.trans ?_ e5
        refine map_eq_map hφ _ _ (fun v ↦ ?_) n
        change d.e (Y.ρ q v) (q • r k) = X.ρ q (d.e v (r k))
        exact d.comm q (r k) v
      change (map ι (𝟙 _) n ≫ map (permRep.subtypeHom (MulAction.stabilizer N (q • r k)))
        (eval dN (q • r k)) n) a = 0
      rw [key]
      change map γ ρq n (rk k (sh d (r k) n a)) = 0
      rw [h k, map_zero]
  have : ∀ k, FiniteDimensional R
      (continuousCohomology n (TopRep.res (MulAction.stabilizer G (r k)).subtype X)) := hfin
  have : FiniteDimensional R (continuousCohomology n Y) :=
    Module.Finite.equiv (LinearEquiv.ofBijective Ψ hΨ).symm
  have hkerEq : LinearMap.ker res = LinearMap.ker (LinearMap.piMap rk ∘ₗ Ψ) := by
    ext a
    simp only [LinearMap.mem_ker]
    rw [hker a]
    exact ⟨fun h ↦ funext fun k ↦ h k, fun h k ↦ congrFun h k⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker res
  have h2 := LinearMap.finrank_range_add_finrank_ker (LinearMap.piMap rk ∘ₗ Ψ)
  rw [hkerEq] at h1
  have h3 : Module.finrank R (LinearMap.range res) =
      Module.finrank R (LinearMap.range (LinearMap.piMap rk ∘ₗ Ψ)) := by omega
  rw [h3, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hΨ.2)]
  exact LinearMap.finrank_range_piMap rk

end OrbitShapiro

end SectionConjecture.Standard
