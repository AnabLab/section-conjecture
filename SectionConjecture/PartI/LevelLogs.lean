import SectionConjecture.PartI.JointLogs
import SectionConjecture.PartI.LogConjugates
import SectionConjecture.PartI.EmbCpLogarithm
import SectionConjecture.PartI.Omit
import OAI.NumberTheory.ShaAV.Statement.Points
import SectionConjecture.Foundations.LogHom
import SectionConjecture.AbelianVarieties.GoodReductionHom

/-!
# The logarithm step of draft Theorem 7.5

Steps of the proof of `logInSpan_of_jointLogTest` (`PartI/LevelTuples.lean`; draft Theorem 7.5,
`thm:cutoff`, layerfinite.tex l.240–246, with the trace of cutjoint.tex l.174–178). Here
`B = Res_{E/ℚ} F` and the logarithms of points of `F` at an embedding `τ : E → ℂ_ℓ` are those
of `EmbCp ℓ τ`, which exist on all of `F(ℂ_ℓ)` (`EmbCp.exists_logarithm`).

* `exists_coeff_of_jointLogTest`: the simultaneous logarithm test, after `a : J → F_b`, gives one
  `ℚ_ℓ`-combination of points of `F_b(K)` at every embedding `K → ℂ_ℓ`;
* `passes_of_forall_algHom` (**trace**): summing over the embeddings of `K` above each
  `τ : E → ℂ_ℓ` and dividing by `[K : E]` gives the test (6.1) over `E`
  (`exists_sum_map_algHom_eq_map`: traces of points descend);
* `logInSpan_of_passes` (**Weil restriction**): `B(ℚ) = F(E)` and, over `ℂ_ℓ`,
  `B ≅ ∏_σ F^σ`, so the test over `E` gives (7.lincut) for a point of `B(ℚ_ℓ)` over `ℚ_ℓ`;
* `LogInSpan.baseChange_algebraicClosure`: (7.lincut) over `ℚ_ℓ` gives it after base change to
  `ℚ̄` and `ℚ̄_ℓ`.
-/

noncomputable section

namespace SectionConjecture.PartI

open AV AV.OriginChart SAV
open scoped TensorProduct

section BaseChange

variable {B : AbVar ℚ} {s : ℕ} {P : Fin s → B.Point ℚ} {ℓ : ℕ} [Fact ℓ.Prime]
  {Q : B.Point ℚ_[ℓ]}

/-- **Base change of (7.lincut)** (draft Theorem 7.5, layerfinite.tex l.244–246, `eq:lincut`).
If the logarithm of `Q ∈ B(ℚ_ℓ)` lies in the `ℚ_ℓ`-span of those of the `P i ∈ B(ℚ)`, then the
same holds over `ℚ̄_ℓ` for their images in `B_ℚ̄`: logarithms commute with the continuous map
`ℚ_ℓ → ℚ̄_ℓ` (`OriginChart.HasLog.map`) and with base change of the chart
(`OriginChart.HasLog.baseChange`). -/
theorem LogInSpan.baseChange_algebraicClosure (h : LogInSpan P Q)
    [Algebra (AlgebraicClosure ℚ) (PadicAlgCl ℓ)] :
    LogInSpan (fun i ↦ toBaseChange (k := AlgebraicClosure ℚ) B
        (B.map (Algebra.ofId ℚ (AlgebraicClosure ℚ)) (P i)))
      (toBaseChange (k := AlgebraicClosure ℚ) B
        (B.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).toRatAlgHom Q)) := by
  obtain ⟨O, z, w, hz, hw, hspan⟩ := h
  let ι : ℚ_[ℓ] →ₐ[ℚ] PadicAlgCl ℓ := (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).toRatAlgHom
  have hι : Continuous ι := continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
  have hz' (i : Fin s) : O.HasLog (B.map (Algebra.ofId ℚ (PadicAlgCl ℓ)) (P i)) (ι ∘ z i) := by
    have := (hz i).map ι hι
    rwa [← B.map_comp, Subsingleton.elim (ι.comp (Algebra.ofId ℚ ℚ_[ℓ]))
      (Algebra.ofId ℚ (PadicAlgCl ℓ))] at this
  have hw' : O.HasLog (B.map ι Q) (ι ∘ w) := hw.map ι hι
  refine ⟨O.baseChange, fun i ↦ LinearMap.liftBaseChange _ (hz' i).linear,
    LinearMap.liftBaseChange _ hw'.linear, fun i ↦ ?_, hw'.baseChange, ?_⟩
  · have e : ((Algebra.ofId (AlgebraicClosure ℚ) (PadicAlgCl ℓ)).restrictScalars ℚ).comp
        (Algebra.ofId ℚ (AlgebraicClosure ℚ)) = Algebra.ofId ℚ (PadicAlgCl ℓ) :=
      Subsingleton.elim _ _
    rw [map_toBaseChange, ← B.map_comp, e]
    exact (hz' i).baseChange
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ_[ℓ]).mp hspan
    refine (Submodule.mem_span_range_iff_exists_fun (PadicAlgCl ℓ)).mpr
      ⟨fun i ↦ ι (c i), ?_⟩
    funext x
    induction x using TensorProduct.inductionOn with
    | tmul a r =>
      have hr := congrFun hc r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LinearMap.liftBaseChange_tmul,
        HasLog.linear_apply, Function.comp_apply, ← hr, map_sum, map_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_smul_comm _ _ _
    | add x y hx hy =>
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, mul_add,
        Finset.sum_add_distrib] at hx hy ⊢
      rw [hx, hy]

end BaseChange

section Restriction

open Weil Weil.Restriction CategoryTheory

/-- `Twist σ Ω` with the norm of `Ω`. -/
local instance normedFieldTwist {b E Ω : Type} [Field b] [Field E] [NormedField Ω]
    [Algebra b E] [Algebra b Ω] (σ : E →ₐ[b] Ω) : NormedField (Twist σ Ω) :=
  inferInstanceAs (NormedField Ω)

/-- The component at `σ` of the base change of a point of the Weil restriction over `R`: the
image of its point of `F(E ⊗_k R)` under `e ⊗ x ↦ σ(e) φ(x)` (`eq:big`, layerfinite.tex
l.114–118). For `R = k` this is `conjPointEquiv_rational`. -/
theorem conjPointEquiv_toBaseChange_map {k E Ω R : Type} [Field k] [Field E] [Field Ω]
    [Algebra k E] [Algebra k Ω] [FiniteDimensional k E] [Algebra.IsSeparable k E]
    [IsAlgClosed Ω] [CommRing R] [Algebra k R] {F : AbVar E} (W : Restriction k E F)
    (φ : R →ₐ[k] Ω) (x : W.abVar.Point R) (σ : E →ₐ[k] Ω) :
    conjProdPointEquiv F Ω (W.conjPointEquiv Ω (toBaseChange (k := Ω) W.abVar
        (W.abVar.map φ x))) σ =
      (conjTwistEquiv σ Ω F).symm (F.map (Algebra.TensorProduct.lift
        (Algebra.ofId E (Twist σ Ω)) ((toTwist σ Ω).comp φ) fun _ _ ↦ .all _ _)
          (W.pointEquiv R x)) := by
  simp only [Restriction.conjPointEquiv, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    baseChangePointEquiv_toBaseChange, AddEquiv.piCongrRight_apply]
  rw [pointEquiv_map, piRingPointEquiv_apply]
  congr 1
  change F.map _ (F.map _ (F.map _ (W.pointEquiv R x))) = F.map _ (W.pointEquiv R x)
  rw [← F.map_comp, ← F.map_comp]
  apply congrArg (fun u ↦ F.map u (W.pointEquiv R x))
  apply Algebra.TensorProduct.ext'
  intro a c
  change splitHom (k := k) (Ω := Ω) Ω (a ⊗ₜ[k] φ c) σ = _
  rw [splitHom_tmul, Algebra.TensorProduct.lift_tmul]
  rfl

/-- Logarithms on the product of the conjugates `∏_σ F^σ` encode exactly the linear relations
among the logarithms of the components, for points with arbitrary components (`eq:big`,
layerfinite.tex l.114–118). For rational points this is `exists_hasLog_conjProd`. -/
theorem exists_hasLog_conjProd_of_components {b E Ω M : Type} [Field b] [Field E] [NormedField Ω]
    [Algebra b E] [Algebra b Ω] [FiniteDimensional b E] {F : AbVar E} (O : OriginChart F)
    (x : M → (F.conjProd b Ω).Point Ω) (t : ∀ σ : E →ₐ[b] Ω, M → F.Point (Twist σ Ω))
    (hσ : ∀ a σ, conjProdPointEquiv F Ω (x a) σ = (conjTwistEquiv σ Ω F).symm (t σ a))
    (z : ∀ σ : E →ₐ[b] Ω, M → O.R → Twist σ Ω) (hz : ∀ σ a, O.HasLog (t σ a) (z σ a)) :
    ∃ (D : OriginChart (F.conjProd b Ω)) (w : M → D.R → Ω),
      (∀ a, D.HasLog (x a) (w a)) ∧ ∀ (s : Finset M) (c : M → Ω),
        (∀ r, ∑ a ∈ s, c a * w a r = 0) ↔
          ∀ (σ : E →ₐ[b] Ω) r, ∑ a ∈ s, c a * (show Ω from z σ a r) = 0 := by
  let A (σ : E →ₐ[b] Ω) := F.conj σ
  let C (σ : E →ₐ[b] Ω) := O.conj σ
  let w (σ : E →ₐ[b] Ω) (a : M) : (C σ).R → Ω :=
    let : Algebra E Ω := σ.toRingHom.toAlgebra
    let : IsScalarTower E Ω (Twist σ Ω) := .of_algebraMap_eq fun _ ↦ rfl
    LinearMap.liftBaseChange Ω (hz σ a).linear
  have hw (σ : E →ₐ[b] Ω) (a : M) :
      (C σ).HasLog (piPointEquiv A Ω (x a) σ) (w σ a) := by
    change (C σ).HasLog (conjProdPointEquiv F Ω (x a) σ) (w σ a)
    rw [hσ]
    exact HasLog.conj σ (hz σ a)
  obtain ⟨D, v, hv, hD⟩ := exists_hasLog_pi_iff A C x w hw
  refine ⟨D, v, hv, fun s c ↦ (hD s c).trans ?_⟩
  have he (σ : E →ₐ[b] Ω) :
      (∀ r, ∑ a ∈ s, c a * w σ a r = 0) ↔
        ∀ r, ∑ a ∈ s, c a * (show Ω from z σ a r) = 0 := by
    let : Algebra E Ω := σ.toRingHom.toAlgebra
    let : IsScalarTower E Ω (Twist σ Ω) := .of_algebraMap_eq fun _ ↦ rfl
    exact forall_sum_liftBaseChange_eq_zero_iff (κ := Ω) (fun a ↦ (hz σ a).linear) s c
  exact forall_congr' he

/-- An isomorphism of abelian varieties preserves and reflects the linear relations among the
logarithms of corresponding points (`OriginChart.sum_log_eq_zero_of_hom` both ways). It is used
for `B_Ω ≅ ∏_σ F^σ` (`eq:big`, layerfinite.tex l.114–118). -/
theorem log_relations_of_iso {k M : Type} [NormedField k] {A B : AbVar k}
    (e : A.toTC ≅ B.toTC) (C : OriginChart A) (D : OriginChart B)
    {x : M → A.Point k} {y : M → B.Point k}
    (he : ∀ a, (x a).toMul ≫ TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.hom =
      (y a).toMul)
    {z : M → C.R → k} {w : M → D.R → k}
    (hz : ∀ a, C.HasLog (x a) (z a)) (hw : ∀ a, D.HasLog (y a) (w a))
    (s : Finset M) (c : M → k) :
    (∀ r, ∑ a ∈ s, c a * z a r = 0) ↔ ∀ r, ∑ a ∈ s, c a * w a r = 0 := by
  let f : A.sch ⟶ B.sch := TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.hom
  let g : B.sch ⟶ A.sch := TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.inv
  have hf : IsMonHom f :=
    inferInstanceAs (IsMonHom
      (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.hom))
  have hg : IsMonHom g :=
    inferInstanceAs (IsMonHom
      (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.inv))
  have hxy (a : M) : homPoint f k (x a) = y a :=
    congrArg Additive.ofMul (he a)
  have hyx (a : M) : homPoint g k (y a) = x a := by
    apply Additive.toMul.injective
    change (y a).toMul ≫ TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.inv =
      (x a).toMul
    rw [← he]
    let i : A.sch ≅ B.sch :=
      TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverFunctor.mapIso e
    change ((x a).toMul ≫ i.hom) ≫ i.inv = (x a).toMul
    exact (Category.assoc _ i.hom i.inv).trans
      ((congrArg ((x a).toMul ≫ ·) i.hom_inv_id).trans (Category.comp_id _))
  exact ⟨OriginChart.sum_log_eq_zero_of_hom f C D hz
    (fun a ↦ by rw [hxy]; exact hw a) s c,
    OriginChart.sum_log_eq_zero_of_hom g D C hw
      (fun a ↦ by rw [hyx]; exact hz a) s c⟩

variable {E : Type} [Field E] [NumberField E] {F : AbVar E}

/-- The component at an embedding `σ : E → ℂ_ℓ` of a point of `F(E ⊗_ℚ ℚ_ℓ)`: the map
`E ⊗_ℚ ℚ_ℓ → ℂ_ℓ`, `e ⊗ x ↦ σ(e) x` (layerfinite.tex l.244–245,
`B(ℚ_ℓ) = ∏_{v ∣ ℓ} F_b(K_v)`). -/
def padicComponent (ℓ : ℕ) [Fact ℓ.Prime] (σ : E →+* ℂ_[ℓ]) :
    E ⊗[ℚ] ℚ_[ℓ] →ₐ[E] EmbCp ℓ σ :=
  Algebra.TensorProduct.lift (Algebra.ofId E _) (algebraMap ℚ_[ℓ] (EmbCp ℓ σ)).toRatAlgHom
    fun _ _ ↦ .all _ _

/-- **From points of `F(E)` to generators of `B(ℚ)`.** If a tuple of points at the embeddings
`σ : E → ℂ_ℓ` passes the test (6.1) over `E` (`eq:mv`), its logarithms are one
`ℚ_ℓ`-combination of the logarithms of the images of generators `P i` of `B(ℚ) = F(E)`
(layerfinite.tex l.244–245). -/
theorem exists_coeff_of_passes (W : Restriction ℚ E F) {s : ℕ} (P : Fin s → W.abVar.Point ℚ)
    (hP : Submodule.span ℤ (Set.range P) = ⊤) (ℓ : ℕ) [Fact ℓ.Prime] {O : OriginChart F}
    (u : ∀ σ : E →+* ℂ_[ℓ], O.Logarithm (EmbCp ℓ σ))
    {z : ∀ σ : E →+* ℂ_[ℓ], F.Point (EmbCp ℓ σ)} (h : O.passes u ℓ z) :
    ∃ d : Fin s → ℚ_[ℓ], ∀ σ, (u σ).log (z σ) =
      ∑ i, d i • (u σ).log (F.map (Algebra.ofId E (EmbCp ℓ σ)) (W.rationalEquiv (P i))) := by
  classical
  obtain ⟨c, hc⟩ := (passes_iff u ℓ z).mp h
  have hgen (T : F.Point E) : ∃ m : Fin s → ℤ, ∑ i, m i • P i = W.rationalEquiv.symm T :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hP ▸ Submodule.mem_top)
  choose m hm using hgen
  refine ⟨fun i ↦ c.sum fun T x ↦ x * (m T i : ℚ_[ℓ]), fun σ ↦ ?_⟩
  rw [← hc σ]
  set L : Fin s → O.R → EmbCp ℓ σ := fun i ↦
    (u σ).log (F.map (Algebra.ofId E (EmbCp ℓ σ)) (W.rationalEquiv (P i))) with hL
  have hT (T : F.Point E) :
      (u σ).log (F.map (Algebra.ofId E (EmbCp ℓ σ)) T) = ∑ i, m T i • L i := by
    conv_lhs => rw [← W.rationalEquiv.apply_symm_apply T, ← hm T]
    simp only [hL, map_sum, map_zsmul]
  have hsum : (c.sum fun T x ↦ x • (u σ).log (F.map (Algebra.ofId E (EmbCp ℓ σ)) T)) =
      c.sum fun T x ↦ x • ∑ i, m T i • L i := Finsupp.sum_congr fun T _ ↦ by rw [hT T]
  rw [hsum]
  simp only [Finsupp.sum, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
  rw [mul_smul, Int.cast_smul_eq_zsmul]

/-- **(7.lincut) from the test over `E`** (draft Theorem 7.5, layerfinite.tex l.244–246:
"Under Weil restriction `B(ℚ) = F_b(K)` and `B(ℚ_ℓ) = ∏_{v ∣ ℓ} F_b(K_v)`. Consequently the
image of the tuple under `f` satisfies (7.lincut)"). Let `B = Res_{E/ℚ} F`, let `P` generate
`B(ℚ)`, and let `Q₀ ∈ B(ℚ_ℓ)`. If the components of `Q₀` at the embeddings `σ : E → ℂ_ℓ` pass
the test (6.1) over `E` (`eq:mv`), the logarithm of `Q₀` lies in the `ℚ_ℓ`-span of those of
the `P i`.

Proof. Over `ℂ_ℓ`, `B ≅ ∏_σ F^σ` (`exists_baseChange_iso_with_points`), so a linear relation
among logarithms of points of `B` is the same relation at every `σ`
(`log_relations_of_iso`, `exists_hasLog_conjProd_of_components`). The test gives one at every
`σ` (`exists_coeff_of_passes`). In the base change of a chart over `ℚ`, the logarithms over
`ℂ_ℓ` are the scalar extensions of those over `ℚ_ℓ` (`HasLog.baseChange`), so the relation
already holds over `ℚ_ℓ`. -/
theorem logInSpan_of_passes (W : Restriction ℚ E F) {s : ℕ} (P : Fin s → W.abVar.Point ℚ)
    (hP : Submodule.span ℤ (Set.range P) = ⊤) (ℓ : ℕ) [Fact ℓ.Prime]
    (Q₀ : W.abVar.Point ℚ_[ℓ]) {O : OriginChart F}
    (u : ∀ σ : E →+* ℂ_[ℓ], O.Logarithm (EmbCp ℓ σ))
    (h : O.passes u ℓ fun σ ↦ F.map (padicComponent ℓ σ) (W.pointEquiv ℚ_[ℓ] Q₀)) :
    LogInSpan P Q₀ := by
  classical
  obtain ⟨d, hd⟩ := exists_coeff_of_passes W P hP ℓ u h
  have hp := (Fact.out : ℓ.Prime)
  have hv : ‖(ℓ : ℚ_[ℓ])‖ < 1 := Padic.norm_p_lt_one
  obtain ⟨O₀⟩ := originChart_nonempty W.abVar
  obtain ⟨w₀, hw₀⟩ := O₀.exists_hasLog hp hv Q₀
  choose z₀ hz₀ using fun i ↦
    O₀.exists_hasLog hp hv (W.abVar.map (Algebra.ofId ℚ ℚ_[ℓ]) (P i))
  suffices hrel : ∀ r, w₀ r = ∑ i, d i * z₀ i r by
    refine ⟨O₀, z₀, w₀, hz₀, hw₀, (Submodule.mem_span_range_iff_exists_fun ℚ_[ℓ]).mpr ⟨d, ?_⟩⟩
    funext r
    simp [Finset.sum_apply, hrel r]
  -- Logarithms over `ℂ_ℓ` in the base-changed chart.
  let ι : ℚ_[ℓ] →ₐ[ℚ] ℂ_[ℓ] := (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toRatAlgHom
  have hι : Continuous ι := continuous_algebraMap ℚ_[ℓ] ℂ_[ℓ]
  have hwC : O₀.HasLog (W.abVar.map ι Q₀) (ι ∘ w₀) := hw₀.map ι hι
  have hzC (i : Fin s) :
      O₀.HasLog (W.abVar.map (Algebra.ofId ℚ ℂ_[ℓ]) (P i)) (ι ∘ z₀ i) := by
    have := (hz₀ i).map ι hι
    rwa [← W.abVar.map_comp, Subsingleton.elim (ι.comp (Algebra.ofId ℚ ℚ_[ℓ]))
      (Algebra.ofId ℚ ℂ_[ℓ])] at this
  let x : Option (Fin s) → (W.abVar.baseChange ℂ_[ℓ]).Point ℂ_[ℓ] := fun a ↦
    a.elim (toBaseChange W.abVar (W.abVar.map ι Q₀))
      fun i ↦ toBaseChange W.abVar (W.abVar.map (Algebra.ofId ℚ ℂ_[ℓ]) (P i))
  let zl : Option (Fin s) → O₀.R →ₗ[ℚ] ℂ_[ℓ] := fun a ↦
    a.elim hwC.linear fun i ↦ (hzC i).linear
  have hx (a : Option (Fin s)) :
      (O₀.baseChange (k := ℂ_[ℓ])).HasLog (x a) (LinearMap.liftBaseChange ℂ_[ℓ] (zl a)) := by
    cases a with
    | none => exact hwC.baseChange
    | some i => exact (hzC i).baseChange
  -- The product of the conjugates.
  obtain ⟨e, he⟩ := W.exists_baseChange_iso_with_points (Ω := ℂ_[ℓ])
  let y (a : Option (Fin s)) := W.conjPointEquiv (Ω := ℂ_[ℓ]) ℂ_[ℓ] (x a)
  have he' (a : Option (Fin s)) : (x a).toMul ≫
      TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.hom = (y a).toMul :=
    he ℂ_[ℓ] (x a).toMul
  let t (σ : E →ₐ[ℚ] ℂ_[ℓ]) (a : Option (Fin s)) : F.Point (Twist σ ℂ_[ℓ]) :=
    a.elim (F.map (Algebra.TensorProduct.lift (Algebra.ofId E (Twist σ ℂ_[ℓ]))
        ((toTwist σ ℂ_[ℓ]).comp ι) fun _ _ ↦ .all _ _) (W.pointEquiv ℚ_[ℓ] Q₀))
      fun i ↦ F.map (Algebra.ofId E (Twist σ ℂ_[ℓ])) (W.rationalEquiv (P i))
  have hσ (a : Option (Fin s)) (σ : E →ₐ[ℚ] ℂ_[ℓ]) :
      conjProdPointEquiv F ℂ_[ℓ] (y a) σ = (conjTwistEquiv σ ℂ_[ℓ] F).symm (t σ a) := by
    cases a with
    | none => exact conjPointEquiv_toBaseChange_map W ι Q₀ σ
    | some i => exact W.conjPointEquiv_rational (P i) σ
  let v (σ : E →ₐ[ℚ] ℂ_[ℓ]) (a : Option (Fin s)) : O.R → Twist σ ℂ_[ℓ] :=
    (u σ.toRingHom).log (t σ a)
  have hv' (σ : E →ₐ[ℚ] ℂ_[ℓ]) (a : Option (Fin s)) : O.HasLog (t σ a) (v σ a) :=
    (u σ.toRingHom).spec _
  obtain ⟨D, wD, hwD, hD⟩ := exists_hasLog_conjProd_of_components O y t hσ v hv'
  -- The relation at every embedding, then over `ℚ_ℓ`.
  let c : Option (Fin s) → ℂ_[ℓ] := fun a ↦ a.elim 1 fun i ↦ -ι (d i)
  have hrelσ (σ : E →ₐ[ℚ] ℂ_[ℓ]) (r : O.R) :
      ∑ a ∈ Finset.univ, c a * (show ℂ_[ℓ] from v σ a r) = 0 := by
    have h1 := congrFun (hd σ.toRingHom) r
    simp only [Finset.sum_apply, Pi.smul_apply] at h1
    simp only [Algebra.smul_def] at h1
    have key : (1 : EmbCp ℓ σ.toRingHom) * (u σ.toRingHom).log
          (F.map (padicComponent ℓ σ.toRingHom) (W.pointEquiv ℚ_[ℓ] Q₀)) r +
        ∑ i, -algebraMap ℚ_[ℓ] (EmbCp ℓ σ.toRingHom) (d i) * (u σ.toRingHom).log
          (F.map (Algebra.ofId E (EmbCp ℓ σ.toRingHom)) (W.rationalEquiv (P i))) r = 0 := by
      rw [h1, one_mul]
      simp only [neg_mul, Finset.sum_neg_distrib]
      exact add_neg_cancel _
    rw [Fintype.sum_option]
    exact key
  have hrelD := (hD Finset.univ c).mpr hrelσ
  have hrelC := (log_relations_of_iso e _ D he' hx hwD Finset.univ c).mpr hrelD
  have hrel0 := (forall_sum_liftBaseChange_eq_zero_iff (κ := ℂ_[ℓ]) zl Finset.univ c).mp hrelC
  intro r
  have h3 := hrel0 r
  simp only [Fintype.sum_option, c, zl, Option.elim, one_mul, neg_mul, Finset.sum_neg_distrib,
    HasLog.linear_apply, Function.comp_apply] at h3
  have h4 : ι (w₀ r) = ∑ x, ι (d x) * ι (z₀ x r) := add_neg_eq_zero.mp h3
  apply ι.toRingHom.injective
  change ι (w₀ r) = ι (∑ i, d i * z₀ i r)
  rw [map_sum]
  simpa only [map_mul] using h4

end Restriction

section Trace

/-- **Traces of points descend** (draft §2, `intnorms.tex` l.35–36: "Use `Tr` also for addition
of conjugates in an abelian variety"). For a finite extension `L/k` in characteristic zero and
`P ∈ B(L)`, the sum of the conjugates of `P` over the `k`-embeddings of `L` into an algebraically
closed field `Ω` is the image of one point of `B(k)`, the same for every `Ω`. For subfields of
`ℂ_p` this is `CpExt.exists_pointTrace_eq_map`. -/
theorem exists_sum_map_algHom_eq_map {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    [FiniteDimensional k L] (B : AbVar k) (P : B.Point L) :
    ∃ Q : B.Point k, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω],
      ∑ σ : L →ₐ[k] Ω, B.map σ P = B.map (Algebra.ofId k Ω) Q := by
  -- The sum of the conjugates over an algebraic closure is Galois invariant, so it descends.
  let T := ∑ σ : L →ₐ[k] AlgebraicClosure k, B.map σ P
  have hfixed (g : SAV.GK k) : B.act g T = T := by
    unfold T
    rw [SAV.AbVar.act, map_sum]
    exact Fintype.sum_equiv (AlgEquiv.arrowCongr .refl g) _ _ fun σ ↦
      (B.map_comp g.toAlgHom σ P).symm
  obtain ⟨Q, hQ⟩ := B.descent T hfixed
  refine ⟨Q, fun Ω _ _ _ ↦ ?_⟩
  -- Every embedding of `L` into `Ω` factors uniquely through `j`.
  let j : AlgebraicClosure k →ₐ[k] Ω := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure k) Ω := j.toRingHom.toAlgebra
  let : IsScalarTower k (AlgebraicClosure k) Ω := .of_algHom j
  let e : (L →ₐ[k] AlgebraicClosure k) ≃ (L →ₐ[k] Ω) :=
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits Ω (AlgebraicClosure k)
      fun _ ↦ IsAlgClosed.splits _
  have hT : B.map j T = ∑ σ : L →ₐ[k] Ω, B.map σ P := by
    unfold T
    rw [map_sum]
    exact Fintype.sum_equiv e _ _ fun σ ↦ (B.map_comp j σ P).symm
  have hj : j.comp (SAV.toClosure k k) = Algebra.ofId k Ω := Subsingleton.elim _ _
  rw [← hT, ← hQ, ← B.map_comp, hj]

variable {E : Type} [Field E] [NumberField E] {F : AbVar E}

/-- **The trace step** (draft Lemma 8.2, `lem:graph`, cutjoint.tex l.174–178: "In (eq:mv) apply
the sum over embeddings over `F` to the logarithms. On points over `K` this is the logarithm of
the trace to `F`, and on the lifted marks it gives `[K:F]` times the corresponding vector over
`F`. Dividing by this integer proves the second test over `F`"). Let `K/E` be finite. If at
every embedding `τ : E → ℂ_ℓ` and every `E`-embedding `h : K → ℂ_ℓ` above it the logarithm of
`z_τ` is one `ℚ_ℓ`-combination of the logarithms of points of `F(K)`, then `z` passes the test
(6.1) over `E` (`eq:mv`). -/
theorem passes_of_forall_algHom {K : Type} [Field K] [Algebra E K] [FiniteDimensional E K]
    {O : OriginChart F} (ℓ : ℕ) [Fact ℓ.Prime] (u : ∀ τ : E →+* ℂ_[ℓ], O.Logarithm (EmbCp ℓ τ))
    (z : ∀ τ : E →+* ℂ_[ℓ], F.Point (EmbCp ℓ τ)) (c : F.Point K →₀ ℚ_[ℓ])
    (hc : ∀ (τ : E →+* ℂ_[ℓ]) (h : K →ₐ[E] EmbCp ℓ τ),
      (u τ).log (z τ) = c.sum fun R x ↦ x • (u τ).log (F.map h R)) :
    O.passes u ℓ z := by
  classical
  choose Q hQ using fun R : F.Point K ↦ exists_sum_map_algHom_eq_map F R
  set n := Module.finrank E K with hn
  have hn0 : (n : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  refine (passes_iff u ℓ z).mpr ⟨(n : ℚ_[ℓ])⁻¹ • c.mapDomain Q, fun τ ↦ ?_⟩
  have : IsAlgClosed (EmbCp ℓ τ) := inferInstanceAs (IsAlgClosed ℂ_[ℓ])
  -- Sum the relation over the `E`-embeddings `h : K → ℂ_ℓ` above `τ`.
  have key : (n : ℚ_[ℓ]) • (u τ).log (z τ) =
      c.sum fun R x ↦ x • (u τ).log (F.map (Algebra.ofId E (EmbCp ℓ τ)) (Q R)) := by
    have h1 : ∑ _h : K →ₐ[E] EmbCp ℓ τ, (u τ).log (z τ) = (n : ℚ_[ℓ]) • (u τ).log (z τ) := by
      rw [Finset.sum_const, Finset.card_univ, AlgHom.card, Nat.cast_smul_eq_nsmul]
    have h2 : ∑ h : K →ₐ[E] EmbCp ℓ τ, (u τ).log (z τ) =
        ∑ h : K →ₐ[E] EmbCp ℓ τ, c.sum fun R x ↦ x • (u τ).log (F.map h R) :=
      Finset.sum_congr rfl fun h _ ↦ hc τ h
    rw [← h1, h2]
    simp only [Finsupp.sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [← Finset.smul_sum, ← map_sum, ← hQ R (EmbCp ℓ τ)]
  rw [Finsupp.sum_smul_index' (fun T ↦ by rw [zero_smul]),
    Finsupp.sum_mapDomain_index (fun T ↦ by rw [smul_zero, zero_smul])
      (fun T a b ↦ by rw [smul_add, add_smul])]
  simp only [smul_assoc]
  rw [← Finsupp.smul_sum, ← key, inv_smul_smul₀ hn0]

end Trace

section Test

open IsDedekindDomain TauCeti.AlgebraicGeometry
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {E : IntermediateField ℚ K}

/-- **The test after `a`, at the embeddings into `ℂ_ℓ`** (draft Theorem 7.5, layerfinite.tex
l.240–242: "the logarithm condition passes down [...] through the factor projection by
functoriality"; the second test of Criterion 6.1, `crit:sc`, `eq:mv`). Let `J' = J_K`, let the
local points `y w ∈ J'(K_w)` pass the simultaneous logarithm test at `ℓ`, let `a : J → F_b`, and
let `Z ∈ F_b(E ⊗ ℚ_ℓ)` have image `a(y w)` in `F_b(K_w)` for every `w ∣ ℓ`. Then one
`ℚ_ℓ`-combination `c` of points of `F_b(K)` works at every embedding `τ : E → ℂ_ℓ` and every
`E`-embedding `h : K → ℂ_ℓ` above `τ`: the logarithm of the component of `Z` at `τ` is the
combination by `c` of the logarithms of the points `h(R)`.

Proof. Let `w` be the place of `K` below `h` (`cpPlace`), with the continuous embedding
`K_w → ℂ_ℓ` extending `h` (`adicCompletionToCp`). The test gives `log y w = Σ_P c_P log P` in
`J'(K_w)`, with `c_P` independent of `w`; a continuous ring map `ℚ_ℓ → ℂ_ℓ` is the inclusion.
Map this relation to `ℂ_ℓ` (`OriginChart.HasLog.map`), pass from `J' = J_K` to `J`
(`baseChangePointEquiv`, `OriginChart.HasLog.baseChange`) and apply `a`
(`OriginChart.sum_log_eq_zero_of_hom`); take `c = a_* c`.

This needs further decomposition. -/
theorem exists_coeff_of_jointLogTest {J' : AbVar K}
    (y : ∀ w : HeightOneSpectrum (𝓞 K), J'.Point (Place.finite w).Completion)
    {J : AbelianVariety E} (hJ : J' = (ofTC J).baseChange K) {Fb : AbelianVariety E}
    (a : J ⟶ Fb) (ℓ : ℕ) [Fact ℓ.Prime] (htest : JointLogTest J' y ℓ)
    (Z : (ofTC Fb).Point (E ⊗[ℚ] ℚ_[ℓ]))
    (hZ : ∀ w : HeightOneSpectrum (𝓞 K), ‖(ℓ : (Place.finite w).Completion)‖ < 1 →
      ∀ ι : ℚ_[ℓ] →+* (Place.finite w).Completion, Continuous ι →
        (ofTC Fb).map (Algebra.TensorProduct.lift (Algebra.ofId E _) ι.toRatAlgHom
            fun _ _ ↦ .all _ _) Z =
          homPoint (ofTCHom a) _ (baseChangePointEquiv (ofTC J) _ (hJ ▸ y w)))
    (O : OriginChart (ofTC Fb)) (u : ∀ τ : E →+* ℂ_[ℓ], O.Logarithm (EmbCp ℓ τ)) :
    ∃ c : (ofTC Fb).Point K →₀ ℚ_[ℓ], ∀ (τ : E →+* ℂ_[ℓ]) (h : K →ₐ[E] EmbCp ℓ τ),
      (u τ).log ((ofTC Fb).map (padicComponent ℓ τ) Z) =
        c.sum fun R x ↦ x • (u τ).log ((ofTC Fb).map h R) := by
  sorry

end Test

end SectionConjecture.PartI
