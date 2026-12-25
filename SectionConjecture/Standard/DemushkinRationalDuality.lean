import SectionConjecture.Standard.KernelH1Rep
import SectionConjecture.Standard.PermutationModule
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.QInvariant
import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Character.Image
import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Duality.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Prescription.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Rational duality in degree one for Demushkin groups with `q = 0`

Let `G` be a Demushkin group with `q = 0` (for example a pro-`p` surface group). The cup product
`H¹(G, ℚ_p) × H¹(G, ℚ_p) → H²(G, ℚ_p)`, for the trivial action, has zero left kernel
(`exists_cup_ne_zero_of_isDemushkin`). TauCeti has the duality with coefficients `𝔽_p`
(`IsDemushkin.explicitCup11_mul_bijective`); we pass to `ℚ_p` as follows.

* `exists_continuous_eq_of_cup_cocycleClass_eq_zero`: a vanishing `(1, 1)` cup product of
  continuous cohomology classes is an explicit coboundary of a continuous cochain.
* `exists_padicInt_lift`: characters `G → ℤ/p` lift to `ℤ_p`, since `q = 0` makes the maximal
  abelian quotient of `G` torsion free.
* `explicitCup11_eq_zero_of_eq_coboundary`: an integral coboundary relation for `pᴺ f ⌣ g` gives
  `f̄ ⌣ ḡ = 0` in `H²(G, 𝔽_p)`, by the prescription property of the canonical character, which is
  trivial for `q = 0`.
-/

open CategoryTheory Limits TauCeti TauCeti.ContCohomology

namespace SectionConjecture.Standard

section Cocycle

variable {R G : Type} [CommRing R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {X Y Z : TopRep.{0} R G}

/-- The homogeneous cocycle underlying the image in the cycles of an element of the kernel of the
first differential is that element. -/
theorem iCycles_kerIsoCocycles_hom (k : TopModuleCat.ker ((TopRep.homogeneousCochains X).d 1 2)) :
    (TopRep.homogeneousCochains X).iCycles 1 ((kerIsoCocycles X).hom k) = k.val := by
  have e := ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_hom_comp
    (TopModuleCat.isLimitKer _) ((TopRep.homogeneousCochains X).cyclesIsKernel 1 2 (by simp))
    WalkingParallelPair.zero) k
  simp only [Fork.ofι_π_app, ConcreteCategory.comp_apply] at e
  exact e

/-- **A continuous `(1, 1)` cup product of class zero is an explicit coboundary.** If the cup
product of the classes of continuous one-cocycles `a` and `b` vanishes in degree two, then there is
a continuous `c : G → Z` with `a(g) ⌣ g • b(k) = g • c(k) - c(gk) + c(g)` for all `g, k`. -/
theorem exists_continuous_eq_of_cup_cocycleClass_eq_zero (P : TopPairing X Y Z)
    (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2) (hY : Continuous fun p : G × Y ↦ Y.ρ p.1 p.2)
    (a : contZ1 X) (b : contZ1 Y)
    (h : P.cup 1 1 (cocycleClass hX a) (cocycleClass hY b) = 0) :
    ∃ c : G → Z, Continuous c ∧ ∀ g k,
      P.bil ((a : G → X) g) (Y.ρ g ((b : G → Y) k)) = Z.ρ g (c k) - c (g * k) + c g := by
  rw [cocycleClass_apply, cocycleClass_apply, TopPairing.cup_π] at h
  obtain ⟨C, hC⟩ := ((TopRep.homogeneousCochains Z).homologyπ_eq_zero_iff (1 + 1)
    (m := 1) (by simp)).mp h
  have e := congrArg ((TopRep.homogeneousCochains Z).iCycles (1 + 1)) hC
  rw [TopPairing.iCycles_cupCocycles, iCycles_kerIsoCocycles_hom, iCycles_kerIsoCocycles_hom] at e
  have e2 := ConcreteCategory.congr_hom ((TopRep.homogeneousCochains Z).toCycles_i 1 (1 + 1)) C
  simp only [ConcreteCategory.comp_apply] at e2
  rw [e2] at e
  let F : Z.ρ.coind₁.coind₁.invariants := C
  refine ⟨fun k ↦ F.val 1 k, (F.val 1).continuous, fun g k ↦ ?_⟩
  have e' := congrArg Subtype.val e
  rw [TopRep.homogeneousCochains.d_apply] at e'
  have e3 := congr($(e') 1 g (g * k))
  rw [TopPairing.cupCochain_one_one_apply] at e3
  simp only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom,
    ContIntertwiningMap.sub_apply, ContRepresentation.coind₁ι_toFun,
    ContRepresentation.coind₁Map_toFun, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at e3
  change F.val g (g * k) - (F.val 1 (g * k) - F.val 1 g) =
    P.bil (X.ρ 1 ((a : G → X) (1⁻¹ * g))) (Y.ρ g ((b : G → Y) (g⁻¹ * (g * k)))) at e3
  have he : Z.ρ g (F.val 1 k) = F.val g (g * k) := by
    have e4 := congr($(F.property g) g (g * k))
    change Z.ρ g (F.val (g⁻¹ * g) (g⁻¹ * (g * k))) = F.val g (g * k) at e4
    rwa [inv_mul_cancel, inv_mul_cancel_left] at e4
  rw [inv_one, one_mul, inv_mul_cancel_left] at e3
  have h1 : X.ρ 1 ((a : G → X) g) = (a : G → X) g := by rw [map_one]; rfl
  rw [h1] at e3
  rw [← e3, ← he]
  abel

end Cocycle

section Lift

variable {p : ℕ} [Fact p.Prime]

/-- A continuous additive map `ℤ_p → ℤ/p` is reduction mod `p` times its value at `1`
(`ℕ` is dense in `ℤ_p`). -/
theorem apply_eq_toZMod_mul_apply_one (φ : ℤ_[p] →+ ZMod p) (hφ : Continuous φ) (t : ℤ_[p]) :
    φ t = PadicInt.toZMod t * φ 1 := by
  have h := PadicInt.denseRange_natCast.equalizer (g := φ)
    (h := fun t ↦ PadicInt.toZMod t * φ 1) hφ
    (PadicInt.continuous_toZMod.mul continuous_const) (funext fun n ↦ by
      change φ (n : ℤ_[p]) = PadicInt.toZMod (n : ℤ_[p]) * φ 1
      conv_lhs => rw [← nsmul_one n]
      rw [map_nsmul, map_natCast, nsmul_eq_mul])
  exact congrFun h t

/-- A continuous additive map `ℤ_pᶥ × ℤ_p → ℤ/p` lifts to a continuous additive map to `ℤ_p`:
lift its values on the standard basis. -/
theorem exists_padicInt_lift_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ : (ι → ℤ_[p]) × ℤ_[p] →+ ZMod p) (hθ : Continuous θ) :
    ∃ θ' : (ι → ℤ_[p]) × ℤ_[p] →+ ℤ_[p], Continuous θ' ∧
      ∀ w, PadicInt.toZMod (θ' w) = θ w := by
  let c : ι → ℤ_[p] := fun i ↦ ((θ (Pi.single i 1, 0)).val : ℤ_[p])
  let d : ℤ_[p] := ((θ (0, 1)).val : ℤ_[p])
  let θ' : (ι → ℤ_[p]) × ℤ_[p] →+ ℤ_[p] :=
    { toFun := fun w ↦ ∑ i, w.1 i * c i + w.2 * d
      map_zero' := by simp
      map_add' := fun w w' ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring }
  refine ⟨θ', ?_, fun w ↦ ?_⟩
  · exact (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).mul continuous_const).add
      (continuous_snd.mul continuous_const)
  · obtain ⟨u, t⟩ := w
    have hsplit : θ (u, t) = θ (u, 0) + θ (0, t) := by rw [← map_add]; simp
    have h1 : θ (u, 0) = ∑ i, PadicInt.toZMod (u i) * θ (Pi.single i 1, 0) := by
      have hu : (u, (0 : ℤ_[p])) = ∑ i, (Pi.single i (u i), (0 : ℤ_[p])) := by
        ext j
        · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
      rw [hu, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact apply_eq_toZMod_mul_apply_one (θ.comp ((AddMonoidHom.inl _ _).comp
        (AddMonoidHom.single (fun _ : ι ↦ ℤ_[p]) i))) (by
          change Continuous fun x : ℤ_[p] ↦ θ (Pi.single i x, 0)
          exact hθ.comp ((continuous_single (A := fun _ : ι ↦ ℤ_[p]) i).prodMk continuous_const)) _
    have h2 : θ (0, t) = PadicInt.toZMod t * θ (0, 1) :=
      apply_eq_toZMod_mul_apply_one (θ.comp (AddMonoidHom.inr _ _)) (by
        change Continuous fun x : ℤ_[p] ↦ θ (0, x)
        exact hθ.comp (continuous_const.prodMk continuous_id)) t
    change PadicInt.toZMod (∑ i, u i * c i + t * d) = θ (u, t)
    rw [hsplit, h1, h2]
    simp [c, d, map_sum]

/-- **Characters mod `p` of a Demushkin group with `q = 0` lift to `ℤ_p`.** Every continuous
homomorphism `ψ : G → ℤ/p` is the reduction of a continuous homomorphism `G → ℤ_p`: the maximal
abelian quotient of `G` is `ℤ_pⁿ` (`nonempty_continuousMulEquiv_topologicalAbelianization`). -/
theorem exists_padicInt_lift {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (hG : IsDemushkin p G)
    (hq : demushkinQ hG = 0) (ψ : G → ZMod p) (hψc : Continuous ψ)
    (hψ : ∀ a b, ψ (a * b) = ψ a + ψ b) :
    ∃ g : G → ℤ_[p], Continuous g ∧ (∀ a b, g (a * b) = g a + g b) ∧
      ∀ a, PadicInt.toZMod (g a) = ψ a := by
  classical
  obtain ⟨e⟩ := hG.nonempty_continuousMulEquiv_topologicalAbelianization
  set I : Ideal ℤ_[p] := Ideal.span {(demushkinQ hG : ℤ_[p])} with hIdef
  have hI : I = ⊥ := by rw [hIdef, hq, Nat.cast_zero, Ideal.span_singleton_eq_bot]
  let σ : ℤ_[p] ⧸ I →+* ℤ_[p] := Ideal.Quotient.lift I (RingHom.id _) (fun a ha ↦ by
    rw [hI, Ideal.mem_bot] at ha
    exact ha)
  have hσ (t : ℤ_[p]) : σ (Ideal.Quotient.mk I t) = t := rfl
  have hσc : Continuous σ := isQuotientMap_quot_mk.continuous_iff.mpr continuous_id
  have hmkσ (y : ℤ_[p] ⧸ I) : Ideal.Quotient.mk I (σ y) = y := by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hσ]
  -- `ψ` as a homomorphism, killing the closed commutator subgroup
  let ψh : G →* Multiplicative (ZMod p) :=
    { toFun := fun a ↦ Multiplicative.ofAdd (ψ a)
      map_one' := by
        have h := hψ 1 1
        rw [one_mul] at h
        have h0 : ψ 1 = 0 := by simpa using h
        change Multiplicative.ofAdd (ψ 1) = 1
        rw [h0]; rfl
      map_mul' := fun a b ↦ by rw [hψ]; rfl }
  have hψhc : Continuous ψh := continuous_ofAdd.comp hψc
  have hker : (commutator G).topologicalClosure ≤ ψh.ker := by
    refine Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker ψh) ?_
    exact isClosed_singleton.preimage hψhc
  let ψA : TopologicalAbelianization G →* Multiplicative (ZMod p) :=
    QuotientGroup.lift _ ψh hker
  have hψAc : Continuous ψA :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hψhc
  -- the coordinates `G → ℤ_p^m × ℤ_p`
  let L : G →* Multiplicative ((Fin (demushkinRank hG - 1) → ℤ_[p]) × ℤ_[p]) :=
    { toFun := fun a ↦ Multiplicative.ofAdd ((Multiplicative.toAdd (e (QuotientGroup.mk a))).1,
        σ (Multiplicative.toAdd (e (QuotientGroup.mk a))).2)
      map_one' := by
        simp only [QuotientGroup.mk_one, map_one, toAdd_one, Prod.fst_zero, Prod.snd_zero,
          map_zero, Prod.mk_zero_zero, ofAdd_zero]
      map_mul' := fun a b ↦ by
        simp only [QuotientGroup.mk_mul, map_mul, toAdd_mul, Prod.fst_add, Prod.snd_add, map_add,
          ← ofAdd_add, Prod.mk_add_mk] }
  have hLc : Continuous L := by
    refine continuous_ofAdd.comp ?_
    have h1 : Continuous fun a : G ↦ Multiplicative.toAdd (e (QuotientGroup.mk a)) :=
      continuous_toAdd.comp (e.continuous.comp (QuotientGroup.continuous_mk))
    exact (continuous_fst.comp h1).prodMk (hσc.comp (continuous_snd.comp h1))
  -- `ψ` through the coordinates
  let θ : (Fin (demushkinRank hG - 1) → ℤ_[p]) × ℤ_[p] →+ ZMod p :=
    { toFun := fun w ↦ Multiplicative.toAdd (ψA (e.symm (Multiplicative.ofAdd
        (w.1, Ideal.Quotient.mk I w.2))))
      map_zero' := by
        simp only [Prod.fst_zero, Prod.snd_zero, map_zero, Prod.mk_zero_zero, ofAdd_zero, map_one,
          toAdd_one]
      map_add' := fun w w' ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, ← Prod.mk_add_mk, ofAdd_add, map_mul,
          toAdd_mul] }
  have hθc : Continuous θ := by
    refine continuous_toAdd.comp (hψAc.comp (e.symm.continuous.comp (continuous_ofAdd.comp ?_)))
    exact continuous_fst.prodMk ((continuous_quot_mk).comp continuous_snd)
  have hψθ (a : G) : ψ a = θ (Multiplicative.toAdd (L a)) := by
    change ψ a = Multiplicative.toAdd (ψA (e.symm (Multiplicative.ofAdd
      ((Multiplicative.toAdd (e (QuotientGroup.mk a))).1,
        Ideal.Quotient.mk I (σ (Multiplicative.toAdd (e (QuotientGroup.mk a))).2)))))
    rw [hmkσ, Prod.mk.eta, ofAdd_toAdd, ContinuousMulEquiv.symm_apply_apply]
    rfl
  obtain ⟨θ', hθ'c, hθ'⟩ := exists_padicInt_lift_prod θ hθc
  refine ⟨fun a ↦ θ' (Multiplicative.toAdd (L a)), hθ'c.comp (continuous_toAdd.comp hLc),
    fun a b ↦ ?_, fun a ↦ ?_⟩
  · change θ' (Multiplicative.toAdd (L (a * b))) =
      θ' (Multiplicative.toAdd (L a)) + θ' (Multiplicative.toAdd (L b))
    rw [map_mul, toAdd_mul, map_add]
  · change PadicInt.toZMod (θ' (Multiplicative.toAdd (L a))) = ψ a
    rw [hθ', hψθ]

end Lift

section Prescription

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {χ : G →ₜ* ℤ_[p]ˣ}

/-- Under the prescription property of `χ`, the map `H²(G, I(χ)/p) → H²(G, I(χ)/pᴺ⁺¹)`
induced by multiplication by `pᴺ` is injective: it is a composite of the maps between consecutive
levels (`hasPrescriptionProperty_iff_forall_injective_explicitCoeff2_mulPow`). -/
theorem injective_explicitCoeff2_mulPow (hχ : HasPrescriptionProperty χ) :
    ∀ (N n : ℕ) (h : 1 + N = n), Function.Injective
      (explicitCoeff2 G (ZModTwist χ 1) (ZModTwist.mulPow χ h) continuous_of_discreteTopology)
  | 0, n, h => by
    obtain rfl : n = 1 := by omega
    have hid (x : H2 G (ZModTwist χ 1)) : explicitCoeff2 G (ZModTwist χ 1)
        (ZModTwist.mulPow χ h) continuous_of_discreteTopology x = x := by
      rw [explicitCoeff2_eq_nsmul G _ _ _ (k := 1) (fun m ↦ ?_) x, one_smul]
      rw [one_smul]
      exact DFunLike.congr_fun (ZModTwist.mulPow_zero (χ := χ) (i := 1)) m
    intro x y hxy
    rwa [hid, hid] at hxy
  | N + 1, n, h => by
    have hcons := (hasPrescriptionProperty_iff_forall_injective_explicitCoeff2_mulPow χ).1 hχ
      (1 + N) n (by omega)
    have hcomp : ZModTwist.mulPow χ h = (ZModTwist.mulPow χ (by omega : 1 + N + 1 = n)).comp
        (ZModTwist.mulPow χ (rfl : 1 + N = 1 + N)) :=
      DistribMulActionHom.ext fun x ↦
        (ZModTwist.mulPow_mulPow χ rfl (by omega : 1 + N + 1 = n) h x).symm
    have key : ∀ (f f' : ZModTwist χ 1 →+[G] ZModTwist χ n) (hf : Continuous f)
        (hf' : Continuous f'), f = f' →
        explicitCoeff2 G (ZModTwist χ 1) f hf = explicitCoeff2 G (ZModTwist χ 1) f' hf' := by
      rintro f _ hf hf' rfl
      rfl
    rw [key _ _ _ (continuous_of_discreteTopology.comp continuous_of_discreteTopology) hcomp,
      explicitCoeff2_comp (hf := continuous_of_discreteTopology)
        (hq := continuous_of_discreteTopology)]
    exact hcons.comp (injective_explicitCoeff2_mulPow hχ N (1 + N) rfl)

end Prescription

section Finite

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The mod `p` cup product of reductions of an integral coboundary relation vanishes.** For a
Demushkin group with `q = 0`, if continuous homomorphisms `F, g : G → ℤ_p` satisfy
`pᴺ F(x) g(y) = C(y) - C(xy) + C(x)` for a continuous `C : G → ℤ_p`, then the cup product of the
reductions of `F` and `g` vanishes in `H²(G, 𝔽_p)`: multiplication by `pᴺ` is injective on
`H²(G, 𝔽_p) → H²(G, ℤ/pᴺ⁺¹)` (prescription property of the trivial canonical character). -/
theorem explicitCup11_eq_zero_of_eq_coboundary [DistribMulAction G (ZMod p)]
    [ContinuousSMul G (ZMod p)] (htriv : ∀ (g : G) (m : ZMod p), g • m = m)
    (hG : IsDemushkin p G) (hq : demushkinQ hG = 0) (a b : Z1 G (ZMod p)) (F g : G → ℤ_[p])
    (hF : ∀ x, PadicInt.toZMod (F x) = (a : G → ZMod p) x)
    (hg : ∀ x, PadicInt.toZMod (g x) = (b : G → ZMod p) x) (N : ℕ) (C : G → ℤ_[p])
    (hC : Continuous C) (hrel : ∀ x y, (p : ℤ_[p]) ^ N * (F x * g y) = C y - C (x * y) + C x) :
    explicitCup11 G (ZMod p) (ZMod p) (ZMod p) AddMonoidHom.mul continuous_mul
      (smul_mul_smul_of_smul_eq_self htriv) (a : H1 G (ZMod p)) (b : H1 G (ZMod p)) = 0 := by
  set χ := demushkinCharacter hG
  have hχ1 (x : G) : χ x = 1 := by
    have h := (range_demushkinCharacter_eq_bot_iff hG).2 hq
    have hx : χ x ∈ (↑χ : G →* ℤ_[p]ˣ).range := ⟨x, rfl⟩
    rw [h] at hx
    exact hx
  have htw (i : ℕ) (x : G) (z : ZModTwist χ i) : x • z = z := by
    ext
    rw [ZModTwist.val_smul, charScalar_apply, hχ1, Units.val_one, map_one, one_mul]
  -- `𝔽_p ≅ I(χ)/p`
  have hd1 : p ^ 1 ∣ p := by rw [pow_one]
  have hd2 : p ∣ p ^ 1 := by rw [pow_one]
  let E0 : ZMod p →+* ZMod (p ^ 1) := ZMod.castHom hd1 (ZMod (p ^ 1))
  let E1 : ZMod (p ^ 1) →+* ZMod p := ZMod.castHom hd2 (ZMod p)
  let E : ZMod p →+[G] ZModTwist χ 1 :=
    { toFun := fun y ↦ ⟨E0 y⟩
      map_smul' := fun x y ↦ by rw [htriv, MonoidHom.id_apply, htw]
      map_zero' := by ext; exact map_zero E0
      map_add' := fun y y' ↦ by ext; exact map_add E0 y y' }
  have hEbij : Function.Bijective E := by
    refine ⟨fun y y' hyy' ↦ ?_, fun z ↦ ⟨E1 z.val, ?_⟩⟩
    · have h1 : E1.comp E0 = RingHom.id _ := RingHom.ext_zmod _ _
      have h2 : (E1.comp E0) y = (E1.comp E0) y' :=
        congrArg (fun z : ZModTwist χ 1 ↦ E1 z.val) hyy'
      rwa [h1] at h2
    · have h1 : E0.comp E1 = RingHom.id _ := RingHom.ext_zmod _ _
      ext
      change E0 (E1 z.val) = z.val
      rw [← RingHom.comp_apply, h1, RingHom.id_apply]
  have hle : 1 ≤ N + 1 := by omega
  have hE (t : ℤ_[p]) : E (PadicInt.toZMod t) =
      ZModTwist.reduce χ hle ⟨PadicInt.toZModPow (N + 1) t⟩ := by
    ext
    rw [ZModTwist.val_reduce, ZMod.castHom_apply, PadicInt.cast_toZModPow 1 (N + 1) hle,
      ← PadicInt.cast_toZModPow_eq_toZMod one_ne_zero]
    change (E0.comp E1) (PadicInt.toZModPow 1 t) = _
    rw [show E0.comp E1 = RingHom.id _ from RingHom.ext_zmod _ _, RingHom.id_apply]
  have hN : 1 + N = N + 1 := by omega
  -- the primitive at level `pᴺ⁺¹`
  let hb : G → ZModTwist χ (N + 1) := fun x ↦ ⟨PadicInt.toZModPow (N + 1) (C x)⟩
  have hbc : Continuous hb :=
    continuous_of_discreteTopology.comp ((PadicInt.continuous_toZModPow (N + 1)).comp hC)
  have hz : explicitCoeff2 G (ZModTwist χ 1) (ZModTwist.mulPow χ hN)
      continuous_of_discreteTopology (explicitCoeff2 G (ZMod p) E continuous_of_discreteTopology
        (explicitCup11 G (ZMod p) (ZMod p) (ZMod p) AddMonoidHom.mul continuous_mul
          (smul_mul_smul_of_smul_eq_self htriv) (a : H1 G (ZMod p)) (b : H1 G (ZMod p)))) = 0 := by
    have hcup := explicitCup11_mk G (ZMod p) (ZMod p) (ZMod p) AddMonoidHom.mul continuous_mul
      (smul_mul_smul_of_smul_eq_self htriv) a b
    rw [hcup, explicitCoeff2_mk, explicitCoeff2_mk, H2pi_eq_zero_iff, mem_B2_iff']
    refine ⟨hb, hbc, fun x y ↦ ?_⟩
    change x • hb y - hb (x * y) + hb x =
      ZModTwist.mulPow χ hN (E ((a : G → ZMod p) x * (x • (b : G → ZMod p) y)))
    rw [htw, htriv, ← hF, ← hg, ← map_mul, hE, ZModTwist.mulPow_reduce]
    ext
    have h := congrArg (PadicInt.toZModPow (N + 1)) (hrel x y)
    simp only [map_mul, map_pow, map_natCast, map_sub, map_add] at h
    change PadicInt.toZModPow (N + 1) (C y) - PadicInt.toZModPow (N + 1) (C (x * y)) +
      PadicInt.toZModPow (N + 1) (C x) = p ^ N • PadicInt.toZModPow (N + 1) (F x * g y)
    rw [← h, nsmul_eq_mul, Nat.cast_pow, map_mul]
  have h1 := injective_explicitCoeff2_mulPow (hasPrescriptionProperty_demushkinCharacter hG) N
    (N + 1) hN
  have h2 := (explicitCoeff2_bijective G (ZMod p) (f := E) hEbij).1
  apply h2
  rw [map_zero]
  apply h1
  rw [map_zero]
  exact hz

end Finite

section Rational

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Standard result.** **Rational duality in degree one for Demushkin groups with `q = 0`.**
Let `G` be a Demushkin group with `q = 0`. For every nonzero `x ∈ H¹(G, ℚ_p)`, for the trivial
action, there is `y ∈ H¹(G, ℚ_p)` with `x ⌣ y ≠ 0` in `H²(G, ℚ_p)`, for any pairing that is the
product of `ℚ_p`. Such a `G` is a Poincaré group of dimension `2` at `p` with trivial dualizing
character, and this is the rational form of its duality: J.-P. Serre, *Galois Cohomology*,
Springer, 1997, Ch. I, §4.5; J.-P. Serre, *Structure de certains pro-p-groupes (d'après
Demuškin)*, Séminaire Bourbaki, exp. 252 (1962/63); J. Labute, *Classification of Demushkin
groups*, Canad. J. Math. 19 (1967). Mathlib and TauCeti have only the mod `p` statement
(`IsDemushkin.explicitCup11_mul_bijective`), from which this is derived.

Proof: scale a representing homomorphism `f : G → ℚ_p` of `x` so that it takes values in `ℤ_p`
and is nonzero mod `p`; choose `ḡ` with `f̄ ⌣ ḡ ≠ 0` by the mod `p` duality and lift it to
`g : G → ℤ_p`. If `f ⌣ g = 0` rationally, a primitive with bounded denominators `p^{-N}` gives a
relation mod `pᴺ⁺¹`, and `explicitCup11_eq_zero_of_eq_coboundary` gives `f̄ ⌣ ḡ = 0`. -/
theorem exists_cup_ne_zero_of_isDemushkin (hG : IsDemushkin p G) (hq : demushkinQ hG = 0)
    (P : TopPairing (trivialRep ℚ_[p] ℚ_[p] G) (trivialRep ℚ_[p] ℚ_[p] G)
      (trivialRep ℚ_[p] ℚ_[p] G)) (hP : ∀ a b, P.bil a b = a * b)
    (x : continuousCohomology 1 (trivialRep ℚ_[p] ℚ_[p] G)) (hx : x ≠ 0) :
    ∃ y, P.cup 1 1 x y ≠ 0 := by
  have htX : ∀ g (v : trivialRep ℚ_[p] ℚ_[p] G), (trivialRep ℚ_[p] ℚ_[p] G).ρ g v = v :=
    fun _ _ ↦ rfl
  have hX : Continuous fun q : G × trivialRep ℚ_[p] ℚ_[p] G ↦
      (trivialRep ℚ_[p] ℚ_[p] G).ρ q.1 q.2 := continuous_snd
  obtain ⟨c, hcx⟩ := cocycleClass_surjective hX x
  subst hcx
  have hcm := (mem_contZ1_iff_of_trivial htX).mp c.2
  let f : G → ℚ_[p] := fun a ↦ (c : G → trivialRep ℚ_[p] ℚ_[p] G) a
  have hfc : Continuous f := hcm.1
  have hfadd (a b : G) : f (a * b) = f a + f b := hcm.2 a b
  -- a point where `|f|` is maximal, and `f` is nonzero there
  obtain ⟨a0, -, ha0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hfc.norm.continuousOn
  have hfa0 : f a0 ≠ 0 := by
    intro h0
    apply hx
    have hc : c = 0 := Subtype.ext (funext fun a ↦ by
      have h1 : ‖f a‖ ≤ ‖f a0‖ := ha0 (Set.mem_univ a)
      rw [h0, norm_zero] at h1
      exact norm_le_zero_iff.mp h1)
    rw [hc, map_zero]
  set s : ℚ_[p] := (f a0)⁻¹ with hs
  have hs0 : s ≠ 0 := inv_ne_zero hfa0
  have hsle (a : G) : ‖s * f a‖ ≤ 1 := by
    rw [norm_mul, hs, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 hfa0)]
    exact ha0 (Set.mem_univ a)
  let F : G → ℤ_[p] := fun a ↦ ⟨s * f a, hsle a⟩
  have hFc : Continuous F := (continuous_const.mul hfc).subtype_mk _
  have hFadd (a b : G) : F (a * b) = F a + F b :=
    Subtype.ext (by simp only [F, hfadd, mul_add]; rfl)
  have hFa0 : F a0 = 1 := Subtype.ext (by simp only [F, hs]; exact inv_mul_cancel₀ hfa0)
  -- the mod `p` reduction of `F`
  let : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* (ZMod p)ˣ)
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := fun _ m ↦ one_smul (ZMod p)ˣ m
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd.congr fun q ↦ (htriv q.1 q.2).symm⟩
  let fb : Z1 G (ZMod p) := ⟨fun a ↦ PadicInt.toZMod (F a), mem_Z1_iff.2
    ⟨PadicInt.continuous_toZMod.comp hFc, fun a b ↦ by
      change PadicInt.toZMod (F (a * b)) = a • PadicInt.toZMod (F b) + PadicInt.toZMod (F a)
      rw [htriv, hFadd, map_add, add_comm]⟩⟩
  have hfb : (fb : H1 G (ZMod p)) ≠ 0 := by
    intro h0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      B1_eq_bot_of_smul_eq_self htriv, AddSubgroup.mem_bot] at h0
    have h1 := congrFun h0 a0
    change PadicInt.toZMod (F a0) = 0 at h1
    rw [hFa0, map_one] at h1
    exact one_ne_zero h1
  have hbij := hG.explicitCup11_mul_bijective htriv
  obtain ⟨yb, hyb⟩ : ∃ yb, explicitCup11 G (ZMod p) (ZMod p) (ZMod p) AddMonoidHom.mul
      continuous_mul (smul_mul_smul_of_smul_eq_self htriv) (fb : H1 G (ZMod p)) yb ≠ 0 := by
    by_contra h
    push Not at h
    apply hfb
    apply hbij.1
    rw [map_zero]
    exact AddMonoidHom.ext h
  obtain ⟨gb, rfl⟩ := QuotientAddGroup.mk_surjective yb
  have hgbm := mem_Z1_iff.1 gb.2
  obtain ⟨g', hg'c, hg'add, hg'⟩ := exists_padicInt_lift hG hq (gb : G → ZMod p) hgbm.1
    (fun a b ↦ by rw [hgbm.2 a b, htriv, add_comm])
  -- the rational classes
  let d : contZ1 (trivialRep ℚ_[p] ℚ_[p] G) :=
    ⟨fun a ↦ ((g' a : ℚ_[p]) : trivialRep ℚ_[p] ℚ_[p] G), (mem_contZ1_iff_of_trivial htX).2
    ⟨continuous_subtype_val.comp hg'c, fun a b ↦ by
      change ((g' (a * b) : ℚ_[p])) = (g' a : ℚ_[p]) + (g' b : ℚ_[p])
      rw [hg'add, PadicInt.coe_add]⟩⟩
  refine ⟨cocycleClass hX d, fun h0 ↦ ?_⟩
  have h0' : P.cup 1 1 (cocycleClass hX (s • c)) (cocycleClass hX d) = 0 := by
    rw [cocycleClass_smul, LinearMap.map_smul₂, h0, smul_zero]
  obtain ⟨C, hCc, hCrel⟩ := exists_continuous_eq_of_cup_cocycleClass_eq_zero P hX hX _ _ h0'
  -- bounded denominators of the primitive
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun a ↦ (C a : ℚ_[p]))
    hCc.continuousOn
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt M hp
  have hCle (a : G) : ‖(p : ℚ_[p]) ^ N * (C a : ℚ_[p])‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast,
      inv_mul_le_iff₀ (pow_pos (by linarith) _), mul_one]
    exact (hM a (Set.mem_univ a)).trans hN.le
  let Cz : G → ℤ_[p] := fun a ↦ ⟨(p : ℚ_[p]) ^ N * (C a : ℚ_[p]), hCle a⟩
  have hCzc : Continuous Cz := (continuous_const.mul hCc).subtype_mk _
  have hrel (a b : G) : (p : ℤ_[p]) ^ N * (F a * g' b) = Cz b - Cz (a * b) + Cz a := by
    apply Subtype.ext
    have h := hCrel a b
    rw [hP] at h
    change s * f a * (g' b : ℚ_[p]) = C b - C (a * b) + C a at h
    change (p : ℚ_[p]) ^ N * (s * f a * (g' b : ℚ_[p])) =
      (p : ℚ_[p]) ^ N * C b - (p : ℚ_[p]) ^ N * C (a * b) + (p : ℚ_[p]) ^ N * C a
    rw [h]
    ring
  exact hyb (explicitCup11_eq_zero_of_eq_coboundary htriv hG hq fb gb F g' (fun _ ↦ rfl) hg' N
    Cz hCzc hrel)

end Rational


end SectionConjecture.Standard
