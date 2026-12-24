import SectionConjecture.PartI.MetroClassesLocal
import SectionConjecture.PartI.LocalPairing

/-!
# Lemma 5.4: the factorization through the local Kummer image (`lem:splitfactor`)

Draft §5, splitglobal.tex l.500–557, step L5 (#718) of the plan for Theorem 5.1. At the place
`v ∣ p`, with `k = K_v`, the objects `L`, `W`, `T_{b,n}` and `Z_n` of §4 are fixed, and the draft
asserts: "There is a `ℤ_p`-linear map `λ_n : H¹(k, T_pJ'_n) → R_n` such that for `x ∈ M_n`
`λ_n(π_{n,*} loc_v c_{n,x}) = p^{h₀} L_n(x)` and `λ_n ∘ (i_n a_n)_* = p^f λ_n`."

**The group side.** Everything in the lemma comes from the local group `Π_v`: the classes
`π_{n,*} loc_v c_{n,x}` are edge classes of the restriction of `c` to `Π_v`, pushed to the level
`T_{b,n}`, and `λ_n` is made from the class `d` of `eq:pair` by local cup product (l.526–536).
We state the lemma with the objects of step G3 (#704): the domain of `λ_n` is the group of
compatible systems `lim_m H¹(Π_v/Δ, H¹(Δ, ℤ/p^m[T_{b,n}](1)))` (`levelEdgeSystem` for `Π_v` at
the level `T_{b,n}`), which is `H¹(k, T_pJ'_n)` by `eq:metrogeo` for `Z_n` (Shapiro and Kummer,
l.174–176). There `(i_n a_n)_* = p^f E = p^f − N_W` is the coefficient map
`N_W = Σ_{w ∈ W} [p^{b-1} w]`, the pushforward to `T/(p^{b-1}W + p^bL + p^nT)` followed by the
pullback (`twistPermPush ≫ twistPermPull` in `MetroClassesLocal.lean`). The move to
`H¹(k, T_pJ'_n)` is made in the proof of Theorem 5.1 through the local comparison of G3.

* `OuterPullback.comapHom`, `AbelianSplitting.comap`, `gammaComap`: the local group
  `Π_v = OuterPullback ρ_v` for `ρ_v = ρ ∘ ι` (`localOuter`), its splitting, and
  `Γ_v = Gamma ρ_v → Γ`.
* `localPush`: the coefficient map `π_{n,*} : ℤ_p[T_n](1) → ℤ_p[T_{b,n}](1)` from the global
  module restricted to `Π_v` (l.176).
* `levelEdgePushPull`: `N_W` on the coefficients of the edge classes at finite level.
* `dotLevel U x`: the coefficient at `x ∈ Γ/U` of the pairing
  `ℤ_p[Γ_v/U_v](1) × ℤ_p[Γ/U](1) → ℤ_p[Γ/U](2)`, `(δ_α, δ_β) ↦ δ_{α⁻¹β}` (l.414–420).
* `IsPairingMeasure tr d c μ`: `μ ∈ Λ` is the measure of `(d, c)`: its coefficients at finite
  levels are the traces of the cup products (l.421–426).
* `splitfactor` (`sorry`): Lemma 5.4.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre Standard ContRepresentation PartI

open scoped Semidirect

section Comap

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] (ι : H →* G)

variable (ρ) in
/-- The map `Π_v → Π` of the pullback along a continuous `ι : H →* G`, as a continuous
homomorphism. -/
def OuterPullback.comapHom (hι : Continuous ι) : OuterPullback (ρ.comp ι) →ₜ* OuterPullback ρ :=
  { OuterPullback.comap ρ ι with continuous_toFun := OuterPullback.continuous_comap ρ ι hι }

@[simp]
theorem OuterPullback.comapHom_apply (hι : Continuous ι) (x : OuterPullback (ρ.comp ι)) :
    OuterPullback.comapHom ρ ι hι x = OuterPullback.comap ρ ι x :=
  rfl

/-- **The splitting restricted to `Π_v`** (draft §5, splitglobal.tex l.115–116): the splitting
`Π → T ⋊ G` composed with `Π_v → Π`, with second component the projection `Π_v → H`. -/
def AbelianSplitting.comap (s : AbelianSplitting ρ) (hι : Continuous ι) :
    AbelianSplitting (ρ.comp ι) where
  toHom :=
    { toFun := fun x ↦ ⟨(s.toHom (OuterPullback.comap ρ ι x)).left, OuterPullback.proj _ x⟩
      map_one' := by
        refine SemidirectProduct.ext ?_ ?_
        · simp
        · simp
      map_mul' := fun x y ↦ by
        refine SemidirectProduct.ext ?_ ?_
        · simp only [map_mul, SemidirectProduct.mul_left, AbelianSplitting.right_toHom,
            OuterPullback.proj_comap]
          rfl
        · simp }
  continuous_toHom := SemidirectTop.continuous_iff.mpr
    ⟨(SemidirectTop.continuous_left.comp
      (s.continuous_toHom.comp (OuterPullback.continuous_comap ρ ι hι)) :
        Continuous fun x ↦ (s.toHom (OuterPullback.comap ρ ι x)).left),
      OuterPullback.continuous_proj _⟩
  rightHom_comp := rfl
  comp_incl := by
    ext d
    · simp only [MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.coe_comp, Function.comp_apply,
        OuterPullback.comap_incl, AbelianSplitting.toHom_incl, SemidirectProduct.left_inl]
      rfl
    · exact OuterPullback.proj_incl _ d

omit [TopologicalSpace G] [TopologicalSpace H] in
theorem tateImage_comp_le : tateImage (ρ.comp ι) ≤ tateImage ρ := by
  rintro _ ⟨h, rfl⟩
  exact ⟨ι h, rfl⟩

variable (ρ) in
/-- The map `Γ_v = T ⋊ im(H → Aut T) → Γ = T ⋊ im(G → Aut T)`. -/
def gammaComap : Gamma (ρ.comp ι) →* Gamma ρ :=
  SemidirectProduct.map (MonoidHom.id _) (Subgroup.inclusion (tateImage_comp_le ι)) fun _ ↦ rfl

omit [TopologicalSpace G] [TopologicalSpace H] in
@[simp]
theorem gammaComap_left (γ : Gamma (ρ.comp ι)) : (gammaComap ρ ι γ).left = γ.left :=
  rfl

omit [TopologicalSpace G] [TopologicalSpace H] in
theorem continuous_gammaComap : Continuous (gammaComap ρ ι) :=
  SemidirectTop.continuous_iff.mpr ⟨SemidirectTop.continuous_left,
    (continuous_inclusion (tateImage_comp_le ι)).comp SemidirectTop.continuous_right⟩

/-- `Γ_v → Γ` is compatible with the splittings of `Π_v` and `Π`. -/
theorem gammaComap_toGammaHom (s : AbelianSplitting ρ) (hι : Continuous ι)
    (x : OuterPullback (ρ.comp ι)) :
    gammaComap ρ ι (AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) x) =
      AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ι x) := by
  refine SemidirectProduct.ext rfl (Subtype.ext ?_)
  change outerAb D (ρ (ι (OuterPullback.proj _ x))) =
    outerAb D (ρ (s.toHom (OuterPullback.comap ρ ι x)).right)
  rw [AbelianSplitting.right_toHom, OuterPullback.proj_comap]

variable [IsTopologicalGroup G] [IsTopologicalGroup H]

/-- An open normal subgroup `U ≤ Γ` pulled back to `Γ_v`. -/
def openNormalComap (U : OpenNormalSubgroup (Gamma ρ)) : OpenNormalSubgroup (Gamma (ρ.comp ι)) :=
  { U.toOpenSubgroup.comap (gammaComap ρ ι) (continuous_gammaComap ι) with
    isNormal' := haveI := U.isNormal'; Subgroup.normal_comap (gammaComap ρ ι) }

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
theorem mem_openNormalComap (U : OpenNormalSubgroup (Gamma ρ)) (u : Gamma (ρ.comp ι)) :
    u ∈ (openNormalComap ι U).toSubgroup ↔ gammaComap ρ ι u ∈ U.toSubgroup :=
  Iff.rfl

end Comap

section LocalPush

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ι : H →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
/-- `T/p^n` for `Γ_v` maps to `T/p^n` for `Γ`. -/
theorem gammaLevel_le_comap (q : ℕ) :
    gammaLevel (ρ.comp ι) q ≤ (gammaLevel ρ q).comap (gammaComap ρ ι) :=
  fun _ h ↦ h

/-- The map `T/q → T/q` from the cosets of `Γ_v` to those of `Γ`. -/
def gammaQuotMap (q : ℕ) : Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) q → Gamma ρ ⧸ gammaLevel ρ q :=
  Quotient.map' (gammaComap ρ ι) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    rw [← map_inv, ← map_mul]
    exact gammaLevel_le_comap ι q hab

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
theorem gammaQuotMap_mk (q : ℕ) (a : Gamma (ρ.comp ι)) :
    gammaQuotMap ι q (QuotientGroup.mk a) = QuotientGroup.mk (gammaComap ρ ι a) :=
  rfl

/-- The pullback of functions `ℤ_p[T/q](1) → ℤ_p[T/q](1)` from `Γ` to `Γ_v`, as a map of
representations of `Π_v`. Both are functions on `T/q`, so this is the identity on `T/q`. -/
def resLevelPull (q : ℕ) :
    TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
        (twistPermRep p s χ (gammaLevel ρ q)) ⟶
      twistPermRep p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun x ↦
        ContinuousLinearMap.proj (gammaQuotMap ι q x)
      isIntertwining' := fun g ↦ by
        ext φ x
        induction x using QuotientGroup.induction_on with
        | H γ =>
          change ((χ (OuterPullback.proj ρ (OuterPullback.comap ρ ι g)) : ℤ_[p]ˣ) : ℤ_[p]) *
              φ ((AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ι g))⁻¹ •
                (QuotientGroup.mk (gammaComap ρ ι γ) : Gamma ρ ⧸ gammaLevel ρ q)) =
            ((χ (ι (OuterPullback.proj _ g)) : ℤ_[p]ˣ) : ℤ_[p]) *
              φ (QuotientGroup.mk (gammaComap ρ ι
                ((AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) g)⁻¹ * γ)))
          rw [map_mul, map_inv, gammaComap_toGammaHom ι s hι, OuterPullback.proj_comap]
          rfl }

variable {ι p}

/-- **The coefficient map `π_{n,*}`** (draft §5, splitglobal.tex l.176): the pushforward
`ℤ_p[T_n](1) → ℤ_p[T_{b,n}](1)` from the global module restricted to `Π_v` to the local module,
for `L ≤ T` stable under `Γ_v`. -/
def localPush {L : Subgroup (TopologicalAbelianization D)} (hL : IsImageStable (ρ.comp ι) L)
    (b n : ℕ) [Finite (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) (p ^ n))] :
    TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
        (twistPermRep p s χ (gammaLevel ρ (p ^ n))) ⟶
      twistPermRep p (s.comap ι hι) (χ.comp ι) (localLevel (ρ.comp ι) p hL b n) :=
  resLevelPull ι hι p s χ (p ^ n) ≫ twistPermPush p _ _ (gammaLevel_le_localLevel hL b n)

end LocalPush

section PushPull

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (m : ℕ)
  {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H)] [Finite (Gamma ρ ⧸ H')]
  (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))
  (hH' : IsOpen (H' : Set (Gamma ρ)))

/-- **Pullback at finite level** `ℤ/p^m[Γ/H'](1) → ℤ/p^m[Γ/H](1)` for `H ≤ H'`, as a map of
discrete `Π`-modules: `φ ↦ φ ∘ (Γ/H → Γ/H')`. -/
def levelModPullHom : LevelMod p s χ H' m →+[OuterPullback ρ] LevelMod p s χ H m where
  toFun φ := LevelMod.mk p s χ H m fun x ↦
    LevelMod.toFun p s χ H' m φ (Subgroup.quotientMapOfLE h x)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' g φ := funext fun x ↦ by
    change _ * φ ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • Subgroup.quotientMapOfLE h x) =
      _ * φ (Subgroup.quotientMapOfLE h ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • x))
    rw [quotientMapOfLE_smul]
    rfl

/-- The morphism of edge coefficients at level `(H, m)` induced by the pushforward to `Γ/H'`
followed by the pullback: the sum of the translations by `H'/H` when `H = M ⋊ G` and
`H' = A ⋊ G`. -/
def levelEdgeCoeffsPushPull :
    (levelEdgeCoeffs p s χ H m hρ hχ hH).Hom (levelEdgeCoeffs p s χ H m hρ hχ hH) :=
  haveI := LevelMod.continuousSMul p s χ H m hρ hχ hH
  haveI := compactSpace_geomKernel ρ
  EdgeCoefficients.canonicalHom (geomKernel ρ)
    ((levelModPullHom p s χ m h).comp (levelModPushHom p s χ m h))

/-- **`N_W` on the edge classes at finite level**: the map
`H¹(Π/Δ, H¹(Δ, ℤ/p^m[Γ/H](1))) → H¹(Π/Δ, H¹(Δ, ℤ/p^m[Γ/H](1)))` induced by the pushforward to
`Γ/H'` followed by the pullback. For `H = localLevel` and `H' = p^{b-1}W + p^bL + p^nT` this is
`N_W = Σ_{w ∈ W} [p^{b-1} w] = p^f (1 − E)` (eq:smallE). -/
def levelEdgePushPull :
    LevelEdgeH p s χ H hρ hχ hH m →+ LevelEdgeH p s χ H hρ hχ hH m where
  toFun y := TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap (levelEdgeCoeffsPushPull p s χ m h hρ hχ hH).u.toIntLinearMap
      fun g v ↦ (levelEdgeCoeffsPushPull p s χ m h hρ hχ hH).u_smul g v) 1 y
  map_zero' := map_zero _
  map_add' := map_add _

end PushPull

section Pairing

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ι : H →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ)

variable (ρ) in
/-- The representation `ℤ_p(χ^e)` of `Π`. For `e = 2` and the cyclotomic `χ` it is `ℤ_p(2)`. -/
abbrev intTwistRep (e : ℕ) : TopRep ℤ_[p] (OuterPullback ρ) :=
  twistRep ((χ ^ e).comp (OuterPullback.proj ρ)) (trivialRep ℤ_[p] ℤ_[p] (OuterPullback ρ))

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
/-- `Γ_v` acts on `Γ/U` through `Γ_v → Γ`, and `U_v = U ∩ Γ_v` acts trivially. -/
theorem gammaComap_smul_eq (U : OpenNormalSubgroup (Gamma ρ)) (α : Gamma (ρ.comp ι))
    (u : Gamma (ρ.comp ι)) (hu : u ∈ (openNormalComap ι U).toSubgroup)
    (x : Gamma ρ ⧸ U.toSubgroup) :
    gammaComap ρ ι (α * u) • x = gammaComap ρ ι α • x := by
  induction x using QuotientGroup.induction_on with
  | H y =>
    rw [map_mul, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, QuotientGroup.eq]
    have hu' : gammaComap ρ ι u ∈ U.toSubgroup := hu
    have := U.isNormal'.conj_mem _ (inv_mem hu') y⁻¹
    simpa [mul_assoc] using this

/-- `α ⋆ x = ι(α) x` for `α ∈ Γ_v/U_v` and `x ∈ Γ/U`. -/
def gammaComapAct (U : OpenNormalSubgroup (Gamma ρ)) :
    Gamma (ρ.comp ι) ⧸ (openNormalComap ι U).toSubgroup → Gamma ρ ⧸ U.toSubgroup →
      Gamma ρ ⧸ U.toSubgroup :=
  fun α x ↦ Quotient.liftOn' α (fun a ↦ gammaComap ρ ι a • x) fun a a' h ↦ by
    have h' : a⁻¹ * a' ∈ (openNormalComap ι U).toSubgroup := QuotientGroup.leftRel_apply.mp h
    simpa using (gammaComap_smul_eq ι U a (a⁻¹ * a') h' x).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
theorem gammaComapAct_mk (U : OpenNormalSubgroup (Gamma ρ)) (a : Gamma (ρ.comp ι))
    (x : Gamma ρ ⧸ U.toSubgroup) :
    gammaComapAct ι U (QuotientGroup.mk a) x = gammaComap ρ ι a • x :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
theorem gammaComapAct_smul (U : OpenNormalSubgroup (Gamma ρ)) (γ : Gamma (ρ.comp ι))
    (α : Gamma (ρ.comp ι) ⧸ (openNormalComap ι U).toSubgroup) (x : Gamma ρ ⧸ U.toSubgroup) :
    gammaComapAct ι U (γ • α) x = gammaComap ρ ι γ • gammaComapAct ι U α x := by
  induction α using QuotientGroup.induction_on with
  | H a =>
    rw [MulAction.Quotient.smul_mk, gammaComapAct_mk, gammaComapAct_mk, smul_eq_mul, map_mul,
      mul_smul]

variable [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)]

open scoped Classical in
/-- **The coefficient at `x ∈ Γ/U` of the pairing** `ℤ_p[Γ_v/U_v](1) × ℤ_p[Γ/U](1) → ℤ_p[Γ/U](2)`,
`(δ_α, δ_β) ↦ δ_{α⁻¹β}` (draft §5, splitglobal.tex l.414–420), as a pairing of representations
of `Π_v` with values in `ℤ_p(2)`: `(φ, ψ) ↦ ∑_α φ(α) ψ(α x)`. "This is invariant under
simultaneous left translations. The target has trivial action apart from twist `(2)`." -/
def dotLevel (U : OpenNormalSubgroup (Gamma ρ)) (x : Gamma ρ ⧸ U.toSubgroup) :
    TopPairing (twistPermRep p (s.comap ι hι) (χ.comp ι) (openNormalComap ι U).toSubgroup)
      (TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
        (twistPermRep p s χ U.toSubgroup))
      (intTwistRep (ρ.comp ι) p (χ.comp ι) 2) :=
  letI := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ (openNormalComap ι U).toSubgroup)
  { bil := LinearMap.mk₂ ℤ_[p]
      (fun (φ : Gamma (ρ.comp ι) ⧸ (openNormalComap ι U).toSubgroup → ℤ_[p])
        (ψ : Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) ↦ ∑ α, φ α * ψ (gammaComapAct ι U α x))
      (fun φ φ' ψ ↦ by simp [add_mul, Finset.sum_add_distrib])
      (fun c φ ψ ↦ by simp [Finset.mul_sum, mul_assoc])
      (fun φ ψ ψ' ↦ by simp [mul_add, Finset.sum_add_distrib])
      (fun c φ ψ ↦ by simp [Finset.mul_sum, mul_left_comm])
    cont := by
      refine continuous_finsetSum _ fun α _ ↦ ?_
      exact ((continuous_apply α).comp continuous_fst).mul
        ((continuous_apply _).comp continuous_snd)
    equivariant := fun g φ ψ ↦ by
      have hγ := gammaComap_toGammaHom ι s hι g
      change ∑ α, (((χ (ι (OuterPullback.proj (ρ.comp ι) g)) : ℤ_[p]ˣ) : ℤ_[p]) •
            φ ((AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) g)⁻¹ • α)) *
          (((χ (OuterPullback.proj ρ (OuterPullback.comap ρ ι g)) : ℤ_[p]ˣ) : ℤ_[p]) •
            ψ ((AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ι g))⁻¹ •
              gammaComapAct ι U α x)) =
        ((((χ.comp ι) ^ 2) (OuterPullback.proj (ρ.comp ι) g) : ℤ_[p]ˣ) : ℤ_[p]) •
          ∑ α, φ α * ψ (gammaComapAct ι U α x)
      rw [← hγ, OuterPullback.proj_comap, Finset.smul_sum]
      refine Fintype.sum_equiv
        (MulAction.toPerm (AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) g)⁻¹) _ _
        fun α ↦ ?_
      rw [MulAction.toPerm_apply, gammaComapAct_smul, map_inv]
      simp only [smul_eq_mul, MonoidHom.comp_apply, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
      ring }

variable [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]

open scoped Classical in
/-- **The measure `μ` of a local and a global class** (draft §5, splitglobal.tex l.414–426):
`μ ∈ Λ` has, at every open normal `U ≤ Γ` and `x ∈ Γ/U`, the coefficient `tr(d_U ⌣ c_U)`, the
cup product for `dotLevel U x` of the images `d_U ∈ H²(Π_v, ℤ_p[Γ_v/U_v](1))` of
`d ∈ H²(Π_v, Λ_v(1))` and `c_U ∈ H²(Π_v, ℤ_p[Γ/U](1))` of the restriction of
`c ∈ H²(Π, Λ(1))`, followed by a linear map `tr : H⁴(Π_v, ℤ_p(2)) → ℤ_p`. "Take cup product and
trace in each coordinate at finite group-ring levels. Their compatibility gives an integral
measure `μ ∈ Λ`." -/
def IsPairingMeasure
    (tr : continuousCohomology (2 + 2) (intTwistRep (ρ.comp ι) p (χ.comp ι) 2) →ₗ[ℤ_[p]] ℤ_[p])
    (d : metroCohomology p (s.comap ι hι) (χ.comp ι)) (c : metroCohomology p s χ)
    (μ : Lam ρ p) : Prop :=
  ∀ (U : OpenNormalSubgroup (Gamma ρ)) (x : Gamma ρ ⧸ U.toSubgroup),
    (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U μ).coeff x =
      tr ((dotLevel ι hι p s χ U x).cup 2 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _)
          (specH p (s.comap ι hι) (χ.comp ι) (openNormalComap ι U) le_rfl (Pi.single 1 1)) 2 d)
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι) (𝟙 _) 2
          (ContinuousCohomology.map (ContinuousMonoidHom.id _)
            (specH p s χ U le_rfl (Pi.single 1 1)) 2 c)))

end Pairing

section SplitFactor

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (π : GK K F →* G)
  {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- **Lemma 5.4** (draft §5, `lem:splitfactor`, splitglobal.tex l.516–557). Let `F/K` be the
function field of a curve of genus `≥ 2` over a number field, `ρ : G → Out(Δ)` an outer action on
`Δ = GeomProP K F p` through which the outer action of `π₁(X)` descends along `π : G_K → G`, with
`χ ∘ π` the cyclotomic character, and `s` a splitting of `Π`. Let `k` be a finite extension of
`ℚ_p` over `K` with an embedding `ι : K̄ → k̄`, and `ιv = π ∘ decompHom ι : G_k → G`; then
`Π_v = OuterPullback (ρ ∘ ιv)` with the restricted splitting `s_v`, and `Γ_v = Gamma (ρ ∘ ιv)`.
Let `W ≤ L ≤ T` be stable under `Γ_v`, `1 ≤ b ≤ n`, and `T_{b,n} = Γ_v/localLevel`. Let
`N_W` be the sum of the translations by `p^{b-1}W` on `ℤ_p[T_{b,n}]` (the pushforward to
`T/(p^{b-1}W + p^bL + p^nT)` followed by the pullback), and `τ : ℤ_p[T_{b,n}] → R` a linear map
to a finite free `ℤ_p`-module with `τ N_W = 0`. Let `d ∈ H²(Π_v, Λ_v(1))` and
`tr : H⁴(Π_v, ℤ_p(2)) → ℤ_p` linear. Then there is an additive map `λ` from the compatible systems
of edge classes `lim_m H¹(Π_v/Δ, H¹(Δ, ℤ/p^m[T_{b,n}](1)))` to `R` such that
* for every `c ∈ H²(Π, Λ(1))` with measure `μ` (`IsPairingMeasure tr d c μ`) and every
  `z ∈ ℤ_p[T_n]` of augmentation `0`, `λ` maps the edge system of the specialization of `c` at `z`,
  restricted to `Π_v` and pushed to `T_{b,n}` by `π_{n,*}`, to `τ(π_{n,*}(μ z))`;
* `λ ∘ N_W = 0`.

This is the draft's statement through `eq:metrogeo` for `Z_n`, which identifies the domain with
`H¹(k, T_pJ'_n)` (l.174–176). For `x ∈ M_n` and `z = R_ℋ x` the class is `π_{n,*} loc_v c_{n,x}`
and `μ z = ρ_n(μ') x` (`eq:diffprod`), so the first property is
`λ_n(π_{n,*} loc_v c_{n,x}) = τ_n π_{n,*} ρ_n(μ') x = p^{h₀} L_n(x)`. Since
`i_n a_n = p^f E = p^f − N_W` (eq:smallE), the second is `λ_n ∘ (i_n a_n)_* = p^f λ_n`. The
draft's `τ_n : ℤ_p[T_{b,n}] → R_n` (`SplitRank.tau` in coordinates whose first vector reduces into
`W`, layer.tex `eq:tausplit`) kills `N_W`, because the `p`-th roots of unity sum to zero; the proof
uses only this. `λ` is constructed from `d` alone, before `c` is chosen.

Proof sketch (l.525–556). Test by a linear form `φ` on `R`: `φ ∘ τ = ⟨y, ·⟩` for an integral
`y ∈ ℤ_p[T_{b,n}]` with `N_W y = 0`, by self-adjointness of `N_W`. Specialize `d` at `y`
(`specH`); its geometric degree is zero (`resGeom_specH_eq_zero`), so it has an integral edge
class (`localClassSystem`). Pair it with the given system by the local cup product, using the
geometric pairing `H¹(Δ, ℤ_p[T_{b,n}](1)) × H¹(Δ, ℤ_p[T_{b,n}](1)) → H²(Δ, ℤ_p(2))`, the edge
`H²(G_k, H²(Δ, ℤ_p(2))) ≅ H⁴(Π_v, ℤ_p(2))` and `tr`; this is linear in `φ`, which gives `λ` by
double duality over `ℤ_p`. Both degree-two classes have geometric degree zero, so their cup product
in degree four uses only the middle edges (filtration three vanishes). Pairing the coefficient
specializations uses `(α y, π_{n,*}(β z)) = (y, π_{n,*}(α⁻¹ β z))` for `α ∈ Γ_v`, `β ∈ Γ`; by the
definition of `μ` this gives the first property. The second holds because `N_W` is self-adjoint
and `N_W y = 0`. -/
theorem splitfactor (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (ιv : Field.absoluteGaloisGroup k →* G)
    (hιv : ιv = π.comp (Standard.decompHom ι).toMonoidHom) (hιc : Continuous ιv)
    [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
    [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ιv)), Finite (Gamma (ρ.comp ιv) ⧸ U.toSubgroup)]
    [CompactSpace (OuterPullback (ρ.comp ιv))]
    [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))]
    {L W : Subgroup (TopologicalAbelianization (GeomProP K F p))}
    (hL : IsImageStable (ρ.comp ιv) L) (hW : IsImageStable (ρ.comp ιv) W) (hWL : W ≤ L)
    {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    [Finite (Gamma (ρ.comp ιv) ⧸ gammaLevel (ρ.comp ιv) (p ^ n))]
    [Finite (Gamma (ρ.comp ιv) ⧸ localLevel (ρ.comp ιv) p hL b n)]
    [Finite (Gamma (ρ.comp ιv) ⧸
      gammaSubgroup (ρ.comp ιv) (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n))]
    (hH : IsOpen (localLevel (ρ.comp ιv) p hL b n : Set (Gamma (ρ.comp ιv))))
    (R : Type) [AddCommGroup R] [Module ℤ_[p] R] [Module.Free ℤ_[p] R] [Module.Finite ℤ_[p] R]
    (τ : (Gamma (ρ.comp ιv) ⧸ localLevel (ρ.comp ιv) p hL b n → ℤ_[p]) →ₗ[ℤ_[p]] R)
    (hτ : ∀ y, τ ((gammaPull p (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
        (bnSubgroup_le_bnwSubgroup L W b n))).hom.toContinuousLinearMap
      ((gammaPush p (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
        (bnSubgroup_le_bnwSubgroup L W b n))).hom.toContinuousLinearMap y)) = 0)
    (d : metroCohomology p (s.comap ιv hιc) (χ.comp ιv))
    (tr : continuousCohomology (2 + 2) (intTwistRep (ρ.comp ιv) p (χ.comp ιv) 2) →ₗ[ℤ_[p]] ℤ_[p]) :
    ∃ lam : levelEdgeSystem p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
        (hρ.comp hιc) (hχ.comp hιc) hH →+ R,
      (∀ (c : metroCohomology p s χ) (μ : Lam ρ p), IsPairingMeasure ιv hιc p s χ tr d c μ →
        ∀ (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
          (z : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]), ∑ᶠ y, z y = 0 →
        ∀ y : levelEdgeSystem p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
            (hρ.comp hιc) (hχ.comp hιc) hH,
          (∀ m, (y : ∀ m, LevelEdgeH p (s.comap ιv hιc) (χ.comp ιv)
              (localLevel (ρ.comp ιv) p hL b n) (hρ.comp hιc) (hχ.comp hιc) hH m) m =
            levelEdgeMod p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
              (hρ.comp hιc) (hχ.comp hιc) hH m
              (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιc)
                (localPush hιc s χ hL b n) 2
                (ContinuousCohomology.map (ContinuousMonoidHom.id _)
                  (spec p s χ (p ^ n) U hU z) 2 c))) →
          lam y = τ ((localPush hιc s χ hL b n).hom.toContinuousLinearMap (lamAct p U hU μ z))) ∧
      ∀ y y' : levelEdgeSystem p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
          (hρ.comp hιc) (hχ.comp hιc) hH,
        (∀ m, (y' : ∀ m, LevelEdgeH p (s.comap ιv hιc) (χ.comp ιv)
            (localLevel (ρ.comp ιv) p hL b n) (hρ.comp hιc) (hχ.comp hιc) hH m) m =
          levelEdgePushPull p (s.comap ιv hιc) (χ.comp ιv) m
            (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
              (bnSubgroup_le_bnwSubgroup L W b n)) (hρ.comp hιc) (hχ.comp hιc) hH
            ((y : ∀ m, LevelEdgeH p (s.comap ιv hιc) (χ.comp ιv)
              (localLevel (ρ.comp ιv) p hL b n) (hρ.comp hιc) (hχ.comp hιc) hH m) m)) →
        lam y' = 0 := by
  sorry

end SplitFactor

end SectionConjecture

end
