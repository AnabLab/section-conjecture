import SectionConjecture.Standard.InflationRestrictionOne
import SectionConjecture.Standard.KernelH1Rep
import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete

/-!
# Degree-one transgression with topological coefficients

The transgression lift of an invariant cocycle is built from a continuous section and a
continuous family of primitives. Its coboundary descends to the quotient. Vanishing of
cohomology in degree two supplies a continuous primitive of the descended coboundary.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti
open Foundations.ContinuousCoinduction

noncomputable section

private theorem exists_section_of_surjective {G Q : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group Q] [TopologicalSpace Q] [T2Space Q] (f : G →ₜ* Q) (hf : Function.Surjective f) :
    ∃ s : Q → G, Continuous s ∧ Function.RightInverse s f ∧ s 1 = 1 := by
  let K := (f : G →* Q).ker
  let q : G ⧸ K ≃ Q := (QuotientGroup.quotientKerEquivOfSurjective (f : G →* Q) hf).toEquiv
  have hq (g : G) : q (QuotientGroup.mk g) = f g := rfl
  have hqc : Continuous q :=
    (QuotientGroup.isQuotientMap_mk K).continuous_iff.2 <| by
      change Continuous fun g : G ↦ q (QuotientGroup.mk g)
      simp only [hq]
      exact f.continuous
  let e : (G ⧸ K) ≃ₜ Q := Continuous.homeoOfEquivCompactToT2 (f := q) hqc
  have he (g : G) : e (QuotientGroup.mk g) = f g := hq g
  have hK : IsClosed (K : Set G) := isClosed_singleton.preimage f.continuous
  obtain ⟨s, hs, hsec, hs₁⟩ := TauCeti.exists_continuous_section K hK
  have hone : e.symm 1 = QuotientGroup.mk 1 := e.symm_apply_eq.2 (by rw [he, map_one])
  refine ⟨s ∘ e.symm, hs.comp e.symm.continuous, fun a ↦ ?_, ?_⟩
  · change f (s (e.symm a)) = a
    rw [← he, hsec, Homeomorph.apply_symm_apply]
  · change s (e.symm 1) = 1
    rwa [hone]

section Conjugation

variable {k G Q N : Type} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group Q] [TopologicalSpace Q]
  [Group N] [TopologicalSpace N] [CompactSpace N]
  (f : G →ₜ* Q) (j : N →ₜ* G) (hj : Function.Injective j)
  (hjf : (j : N →* G).range = (f : G →* Q).ker)

private def kerEquiv : N ≃* (f : G →* Q).ker :=
  MulEquiv.ofBijective ((j : N →* G).codRestrict (f : G →* Q).ker
    (fun n ↦ hjf ▸ MonoidHom.mem_range.mpr ⟨n, rfl⟩))
    ⟨fun _ _ h ↦ hj (congrArg Subtype.val h), fun ⟨g, hg⟩ ↦ by
      rw [← hjf] at hg
      obtain ⟨n, hn⟩ := MonoidHom.mem_range.mp hg
      exact ⟨n, Subtype.ext hn⟩⟩

private def kerHomeomorph : N ≃ₜ (f : G →* Q).ker :=
  Continuous.homeoOfEquivCompactToT2
    (f := (kerEquiv f j hj hjf).toEquiv) (j.continuous.subtype_mk _)

private abbrev kerConj (g : G) : N →ₜ* N :=
  conjKer (j.continuous.isClosedEmbedding hj).isEmbedding hjf g

private theorem coe_kerConj (g : G) (n : N) : j (kerConj f j hj hjf g n) = g⁻¹ * j n * g :=
  conjKer_spec (j.continuous.isClosedEmbedding hj).isEmbedding hjf g n

private theorem continuous_kerConj : Continuous fun z : G × N ↦ kerConj f j hj hjf z.1 z.2 := by
  have he := (kerHomeomorph f j hj hjf).isEmbedding
  apply he.continuous_iff.mpr
  apply Continuous.subtype_mk
  change Continuous fun z : G × N ↦ j (kerConj f j hj hjf z.1 z.2)
  simp only [coe_kerConj]
  exact (continuous_fst.inv.mul (j.continuous.comp continuous_snd)).mul continuous_fst

variable [IsTopologicalGroup N]

private theorem exists_conj_primitives (X : TopRep.{0} k G)
    (hX : Continuous fun z : G × X.V ↦ X.ρ z.1 z.2)
    (hprim : ∀ D : C(G × N, X.V),
      (∀ g : G, ∃ t : X.V, ∀ n : N, D (g, n) = X.ρ (j n) t - t) →
        ∃ A : C(G, X.V), ∀ (g : G) (n : N), D (g, n) = X.ρ (j n) (A g) - A g)
    (hY : Continuous fun z : N × (TopRep.res (j : N →* G) X).V ↦
      (TopRep.res (j : N →* G) X).ρ z.1 z.2)
    (c : contZ1 (TopRep.res (j : N →* G) X))
    (hfix : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g),
      (conjAction j X g α hα 1).hom (cocycleClass hY c) = cocycleClass hY c) :
    ∃ A : C(G, X.V), ∀ (g : G) (n : N),
      X.ρ g ((c : N → X) (kerConj f j hj hjf g n)) - (c : N → X) n = X.ρ (j n) (A g) - A g := by
  let Y := TopRep.res (j : N →* G) X
  let α := kerConj f j hj hjf
  let D : C(G × N, X.V) := ⟨fun z ↦ X.ρ z.1 ((c : N → X) (α z.1 z.2)) - (c : N → X) z.2,
    (hX.comp (continuous_fst.prodMk ((mem_contZ1_iff.mp c.2).1.comp
      (continuous_kerConj f j hj hjf)))).sub ((mem_contZ1_iff.mp c.2).1.comp continuous_snd)⟩
  apply hprim D
  intro g
  let ρ := conjResHom j X g (α g) (coe_kerConj f j hj hjf g)
  let c' : contZ1 Y := ⟨_, comp_mem_contZ1 (α g) ρ c⟩
  have he : cocycleClass hY c' = cocycleClass hY c :=
    (map_cocycleClass (α g) ρ hY hY c).symm.trans
      (hfix g (α g) (coe_kerConj f j hj hjf g))
  have hz : cocycleClass hY (c' - c) = 0 := by rw [map_sub, he, sub_self]
  exact coboundary_of_cocycleClass_eq_zero hY _ hz

end Conjugation

section Lift

open TauCeti.ContCohomology
open Subgroup (inverseConjugationHom inverseConjugationHom_apply)

variable {G Q M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (f : G →ₜ* Q)

private theorem exists_transgressionLift {c : (f : G →* Q).ker → M}
    (hc : c ∈ Z1 (f : G →* Q).ker M)
    (s : Q → G) (hs : Continuous s) (hsec : Function.RightInverse s f)
    (A : C(G, M)) (hA : ∀ g n, g • c (inverseConjugationHom (f : G →* Q).ker g n) - c n =
      d0 (f : G →* Q).ker M (A g) n) :
    ∃ L : G → M, IsTransgressionLift c L ∧ L 1 = 0 := by
  let K := (f : G →* Q).ker
  let r : G → G := s ∘ f
  have hr (g : G) : f (r g) = f g := hsec (f g)
  let a : G → K := fun g ↦ ⟨(r g)⁻¹ * g, by simp [K, MonoidHom.mem_ker, hr]⟩
  have ha (g : G) : r g * (a g : G) = g := by simp [a]
  have hrmul (g : G) (n : K) : r (g * n) = r g := by
    change s (f (g * n)) = s (f g)
    have hn : f n = 1 := n.2
    rw [map_mul, hn, mul_one]
  have hamul (g : G) (n : K) : a (g * n) = a g * n := by
    apply Subtype.ext
    change (r (g * n))⁻¹ * (g * n) = ((r g)⁻¹ * g) * n
    rw [hrmul, mul_assoc]
  let L : G → M := fun g ↦ A (r g) + r g • c (a g)
  have hL : IsTransgressionLift c L := by
    refine ⟨?_, ?_, ?_⟩
    · have hrc : Continuous r := hs.comp f.continuous
      have hac : Continuous a := (hrc.inv.mul continuous_id).subtype_mk _
      exact (A.continuous.comp hrc).add (hrc.smul ((mem_Z1_iff.mp hc).1.comp hac))
    · intro g n
      simp only [L, hrmul, hamul]
      rw [(mem_Z1_iff.mp hc).2 (a g) n, smul_add, Subgroup.smul_def, smul_smul, ha]
      abel
    · intro g n
      let t := r g
      let k := a g
      have hg : t * (k : G) = g := ha g
      have hck : inverseConjugationHom K (t * (k : G)) n =
          k⁻¹ * inverseConjugationHom K t n * k := by
        apply Subtype.ext
        simp [inverseConjugationHom_apply, mul_assoc]
      have ht : t • c (inverseConjugationHom K t n) - c n = (n : G) • A t - A t := hA t n
      have hk : t • ((inverseConjugationHom K t n) • c k) = (n : G) • t • c k := by
        rw [Subgroup.smul_def, smul_smul, smul_smul, inverseConjugationHom_apply]
        congr 1
        group
      have hsmul : t • c (inverseConjugationHom K t n) = c n + ((n : G) • A t - A t) := by
        rw [← ht]
        abel
      change g • c (inverseConjugationHom K g n) - c n =
        (n : G) • (A t + t • c k) - (A t + t • c k)
      rw [← hg, hck, mul_smul, ← Subgroup.smul_def,
        groupCohomology.smul_apply_inv_mul_mul_of_isCocycle₁ (mem_Z1_iff.1 hc).2,
        smul_add, smul_sub, hk, hsmul, smul_add]
      abel
  exact ⟨fun g ↦ L g - L 1, hL.sub_apply_one, sub_self _⟩

end Lift

section DegreeTwo

variable {k Q : Type} [CommRing k] [TopologicalSpace k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {Y : TopRep.{0} k Q}

private def homogeneousTwo (hY : Continuous fun z : Q × Y.V ↦ Y.ρ z.1 z.2)
    (c : Q × Q → Y) (hc : Continuous c) : (TopRep.homogeneousCochains Y).X 2 :=
  (⟨⟨fun g ↦ ContinuousMap.curry
      (⟨fun z : Q × Q ↦ Y.ρ g (c (g⁻¹ * z.1, z.1⁻¹ * z.2)), hY.comp (continuous_const.prodMk (hc.comp
        ((continuous_const.mul continuous_fst).prodMk (continuous_fst.inv.mul continuous_snd))))⟩ :
        C(Q × Q, Y.V)),
      ContinuousMap.continuous_of_continuous_uncurry _ <|
        ContinuousMap.continuous_of_continuous_uncurry _ <| by
          change Continuous fun z : (Q × Q) × Q ↦
            Y.ρ z.1.1 (c (z.1.1⁻¹ * z.1.2, z.1.2⁻¹ * z.2))
          exact hY.comp (continuous_fst.fst.prodMk (hc.comp
            ((continuous_fst.fst.inv.mul continuous_fst.snd).prodMk
              (continuous_fst.snd.inv.mul continuous_snd))))⟩, by
    intro g
    ext a b d
    change Y.ρ g (Y.ρ (g⁻¹ * a) (c ((g⁻¹ * a)⁻¹ * (g⁻¹ * b), (g⁻¹ * b)⁻¹ * (g⁻¹ * d)))) =
      Y.ρ a (c (a⁻¹ * b, b⁻¹ * d))
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    simp [mul_assoc]⟩ : Y.ρ.coind₁.coind₁.coind₁.invariants)

private theorem exists_continuous_coboundary_two (hY : Continuous fun z : Q × Y.V ↦ Y.ρ z.1 z.2)
    (hH : Subsingleton (continuousCohomology 2 Y)) (c : Q × Q → Y) (hc : Continuous c)
    (hz : ∀ a b d : Q, Y.ρ a (c (b, d)) - c (a * b, d) + c (a, b * d) - c (a, b) = 0) :
    ∃ b : C(Q, Y.V), ∀ g h : Q, Y.ρ g (b h) - b (g * h) + b g = c (g, h) := by
  let K := TopRep.homogeneousCochains Y
  let w := homogeneousTwo hY c hc
  have hw : (K.d 2 3).hom w = 0 := by
    apply Subtype.ext
    dsimp only [K]
    rw [TopRep.homogeneousCochains.d_apply]
    ext a b d e
    simp only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom,
      ContIntertwiningMap.sub_apply, ContRepresentation.coind₁ι_toFun,
      ContRepresentation.coind₁Map_toFun, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    change Y.ρ b (c (b⁻¹ * d, d⁻¹ * e)) - (Y.ρ a (c (a⁻¹ * d, d⁻¹ * e)) -
      (Y.ρ a (c (a⁻¹ * b, b⁻¹ * e)) - Y.ρ a (c (a⁻¹ * b, b⁻¹ * d)))) = (0 : Y)
    have he := congrArg (Y.ρ a) (hz (a⁻¹ * b) (b⁻¹ * d) (d⁻¹ * e))
    simp only [map_sub, map_add, map_zero, ← mul_apply_eq_comp, ← map_mul,
      mul_assoc, mul_inv_cancel_left] at he
    linear_combination (norm := abel) he
  let z := K.cyclesMkOfEq w 3 (by simp) hw
  have hzz : K.homologyπ 2 z = 0 := hH.elim _ _
  obtain ⟨v, hv⟩ := (K.homologyπ_eq_zero_iff 2 (m := 1) (by simp)).mp hzz
  have hvw : (K.d 1 2).hom v = w := by
    rw [← HomologicalComplex.iCycles_toCycles_apply, hv]
    exact HomologicalComplex.iCycles_cyclesMkOfEq _ _ _ _ _
  have hequiv (g h : Q) : v.val g (g * h) = Y.ρ g (v.val 1 h) := by
    have he := congr($(v.property g) g (g * h))
    change Y.ρ g (v.val (g⁻¹ * g) (g⁻¹ * (g * h))) = v.val g (g * h) at he
    simpa only [inv_mul_cancel, inv_mul_cancel_left] using he.symm
  refine ⟨v.val 1, fun g h ↦ ?_⟩
  have he := congrArg (fun u : K.X 2 ↦ u.val 1 g (g * h)) hvw
  dsimp only [K] at he
  rw [TopRep.homogeneousCochains.d_apply] at he
  change v.val g (g * h) - (v.val 1 (g * h) - v.val 1 g) =
    Y.ρ 1 (c (1⁻¹ * g, g⁻¹ * (g * h))) at he
  have ho (u : Y) : Y.ρ (1 : Q) u = u := by
    rw [map_one]
    rfl
  rw [hequiv, inv_one, one_mul, inv_mul_cancel_left, ho] at he
  change _ = c (g, h) at he
  linear_combination (norm := abel) he

end DegreeTwo

section Descend

open TauCeti.ContCohomology

variable {k G Q : Type} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
  (f : G →ₜ* Q) (hf : Function.Surjective f) (X : TopRep.{0} k G)
  (hX : Continuous fun z : G × X.V ↦ X.ρ z.1 z.2)

attribute [local instance] TopRep.distribMulAction

include hX in
private theorem exists_cocycle_of_transgressionLift
    (hH : Subsingleton (continuousCohomology 2 (invQ f hf X)))
    (s : Q → G) (hs : Continuous s) (hsec : Function.RightInverse s f)
    {c : (f : G →* Q).ker → X.V} {L : G → X.V} (hL : IsTransgressionLift c L) (hL₁ : L 1 = 0) :
    ∃ y : contZ1 X, ∀ n : (f : G →* Q).ker, (y : G → X) n = c n := by
  let K := (f : G →* Q).ker
  let Z := invQ f hf X
  have hZ := continuous_invQ_action f hf X hX
  let D := d1 G X.V L
  have hD (q r : Q) : D (s q, s r) ∈ (X.ρ.restrict K.subtype).invariants := by
    intro n
    exact hL.smul_d1_apply n (s q) (s r)
  let τ : Q × Q → Z := fun z ↦ ⟨D (s z.1, s z.2), hD z.1 z.2⟩
  have hτ (g h : G) : (τ (f g, f h) : X.V) = D (g, h) := by
    let a (g : G) : K := ⟨(s (f g))⁻¹ * g, by simp [K, MonoidHom.mem_ker, hsec (f g)]⟩
    have ha (g : G) : s (f g) * (a g : G) = g := by simp [a]
    change d1 G X.V L (s (f g), s (f h)) = d1 G X.V L (g, h)
    rw [← hL.d1_apply_mul_left _ _ (a g), ← hL.d1_apply_mul_right _ _ (a h), ha, ha]
  let : ContinuousSMul G X.V := ⟨hX⟩
  have hτc : Continuous τ :=
    ((continuous_d1_apply hL.continuous).comp ((hs.comp continuous_fst).prodMk
      (hs.comp continuous_snd))).subtype_mk _
  have hτz (a b e : Q) : Z.ρ a (τ (b, e)) - τ (a * b, e) + τ (a, b * e) - τ (a, b) = 0 := by
    obtain ⟨g, rfl⟩ := hf a
    obtain ⟨h, rfl⟩ := hf b
    obtain ⟨i, rfl⟩ := hf e
    apply Subtype.ext
    change ((invRep f hf X (f g) (τ (f h, f i)) : Z.V) : X.V) -
      (τ (f g * f h, f i) : X.V) + (τ (f g, f h * f i) : X.V) - (τ (f g, f h) : X.V) = 0
    rw [invRep_apply, ← map_mul, ← map_mul, hτ, hτ, hτ, hτ]
    exact congrFun (d2_comp_d1_apply (G := G) (M := X.V) L) (g, h, i)
  obtain ⟨b, hb⟩ := exists_continuous_coboundary_two hZ hH τ hτc hτz
  have hbd (g h : G) : X.ρ g (b (f h) : X.V) - (b (f (g * h)) : X.V) +
      (b (f g) : X.V) = D (g, h) := by
    have he := congrArg Subtype.val (hb (f g) (f h))
    change ((invRep f hf X (f g) (b (f h)) : Z.V) : X.V) -
      (b (f g * f h) : X.V) + (b (f g) : X.V) = (τ (f g, f h) : X.V) at he
    rwa [invRep_apply, ← map_mul, hτ] at he
  have hb₁ : (b 1 : X.V) = 0 := by
    simpa [D, d1_apply, hL₁] using hbd 1 1
  let y : G → X := fun g ↦ L g - (b (f g) : X.V)
  refine ⟨⟨y, ?_⟩, ?_⟩
  · refine mem_contZ1_iff.mpr ⟨hL.continuous.sub
      (continuous_subtype_val.comp (b.continuous.comp f.continuous)), fun g h ↦ ?_⟩
    dsimp only [y]
    rw [map_sub]
    have he := hbd g h
    change _ = X.ρ g (L h) - L (g * h) + L g at he
    linear_combination (norm := abel) he
  · intro n
    have hn : f n = 1 := n.2
    change y n = c n
    dsimp only [y]
    rw [hn, hb₁, sub_zero, hL.apply_coe, hL₁, zero_add]

end Descend

open TauCeti.ContCohomology

/-- The degree-one Hochschild–Serre restriction map is onto the invariant classes when
`H²(Q, X^N)` vanishes and jointly continuous families of conjugation coboundaries admit continuous
primitives. Construct a transgression lift of a representative and subtract a primitive of its
quotient coboundary. This is the cochain argument of NSW, *Cohomology of Number Fields*, (1.6.7),
for the topological coefficients occurring in the degree-two edge calculation of draft §5. -/
theorem exists_restriction_eq_one_of_subsingleton
    {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G) (hj : Function.Injective j)
    (hjf : (j : N →* G).range = (f : G →* Q).ker) (p : ℕ) [Fact p.Prime]
    (X : TopRep.{0} ℚ_[p] G) (hX : Continuous fun z : G × X.V ↦ X.ρ z.1 z.2)
    (hprim : ∀ D : C(G × N, X.V),
      (∀ g : G, ∃ t : X.V, ∀ n : N, D (g, n) = X.ρ (j n) t - t) →
        ∃ A : C(G, X.V), ∀ (g : G) (n : N), D (g, n) = X.ρ (j n) (A g) - A g)
    (hH : Subsingleton (continuousCohomology 2 (invQ f hf X)))
    (x : continuousCohomology 1 (TopRep.res (j : N →* G) X))
    (hx : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g),
      (conjAction j X g α hα 1).hom x = x) :
    ∃ y : continuousCohomology 1 X,
      (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) X)) 1).hom y = x := by
  let Y := TopRep.res (j : N →* G) X
  let hY : Continuous fun z : N × Y.V ↦ Y.ρ z.1 z.2 :=
    hX.comp ((j.continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨c, rfl⟩ := cocycleClass_surjective hY x
  obtain ⟨A, hA⟩ := exists_conj_primitives f j hj hjf X hX hprim hY c hx
  obtain ⟨s, hs, hsec, _⟩ := exists_section_of_surjective f hf
  let K := (f : G →* Q).ker
  let e := kerEquiv f j hj hjf
  let d : K → X.V := (c : N → X) ∘ e.symm
  let : DistribMulAction G X.V := TopRep.distribMulAction X
  let : ContinuousSMul G X.V := ⟨hX⟩
  have hd : d ∈ Z1 K X.V := by
    refine mem_Z1_iff.mpr ⟨(mem_contZ1_iff.mp c.2).1.comp
      (kerHomeomorph f j hj hjf).symm.continuous, fun a b ↦ ?_⟩
    have he (n : K) : j (e.symm n) = (n : G) := congrArg Subtype.val (e.apply_symm_apply n)
    change (c : N → X) (e.symm (a * b)) = (a : G) • d b + d a
    rw [map_mul, (mem_contZ1_iff.mp c.2).2]
    change d a + X.ρ (j (e.symm a)) (d b) = X.ρ a (d b) + d a
    rw [he, add_comm]
  have hA' (g : G) (n : K) : g • d (Subgroup.inverseConjugationHom K g n) - d n =
      d0 K X.V (A g) n := by
    have he : kerConj f j hj hjf g (e.symm n) = e.symm (Subgroup.inverseConjugationHom K g n) := by
      have hcoe (v : K) : j (e.symm v) = (v : G) := congrArg Subtype.val (e.apply_symm_apply v)
      apply hj
      rw [coe_kerConj, hcoe, hcoe, Subgroup.inverseConjugationHom_apply]
    have h := hA g (e.symm n)
    rw [he] at h
    change _ = X.ρ (j (e.symm n)) (A g) - A g at h
    rw [show j (e.symm n) = (n : G) from congrArg Subtype.val (e.apply_symm_apply n)] at h
    exact h
  obtain ⟨L, hL, hL₁⟩ := exists_transgressionLift f hd s hs hsec A hA'
  obtain ⟨z, hz⟩ := exists_cocycle_of_transgressionLift f hf X hX hH s hs hsec hL hL₁
  refine ⟨cocycleClass hX z, ?_⟩
  change ContinuousCohomology.map j (𝟙 Y) 1 (cocycleClass hX z) = cocycleClass hY c
  rw [map_cocycleClass j (𝟙 Y) hX hY z]
  congr 1
  apply Subtype.ext
  funext n
  have h := hz (e n)
  change (z : G → X) (j n) = (c : N → X) (e.symm (e n)) at h
  change (z : G → X) (j n) = (c : N → X) n
  simpa only [MulEquiv.symm_apply_apply] using h

end
end SectionConjecture.Standard
