import SectionConjecture.PartI.LogConjugates

/-!
# The defect of a Weil restriction (`eq:big`, layerfinite.tex l.114–118)

"By compatibility of Weil restriction with the simultaneous logarithm, we have
`δ_p(B_n^glob/ℚ) = δ_p(F_n/K)`." Here `B_n^glob = Res_{K/ℚ} F_n`. In the proof of Theorem 7.5
(`thm:cutoff`, layerfinite.tex l.228–238) this turns the defect bound of Theorem 5.1 over the
number field into the hypothesis of Proposition 7.4 (`prop:omit`) over `ℚ`, which
`logRankLE_of_defect` and `lt_dim_of_defect` (`PartI/DefectRank.lean`) state for abelian
varieties over `ℚ`. The proof of #595 (`exists_omissionLevels_of_nondegenerate`) uses it in this
way, over the field `E` of Lemma 8.2.
-/

noncomputable section

namespace SectionConjecture

open AV Weil CategoryTheory
open scoped ENat MonObj
open TauCeti.AlgebraicGeometry (AbelianVariety)

variable (p : ℕ) [Fact p.Prime]

private theorem finrank_span_eq_of_relations {k X Y U V : Type} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (e : X ≃ Y) (f : X → U) (g : Y → V)
    (h : ∀ s : Finset X, ∀ c : X → k, (∑ x ∈ s, c x • f x) = 0 ↔
      (∑ x ∈ s, c x • g (e x)) = 0) :
    Module.finrank k (Submodule.span k (Set.range f)) =
      Module.finrank k (Submodule.span k (Set.range g)) := by
  let a := Finsupp.linearCombination k f
  let b := Finsupp.linearCombination k (g ∘ e)
  have he : a.ker = b.ker := by
    ext c
    simp only [LinearMap.mem_ker, a, b, Finsupp.linearCombination_apply, Finsupp.sum,
      Function.comp_apply]
    exact h c.support c
  rw [← Finsupp.range_linearCombination, ← e.surjective.range_comp g,
    ← Finsupp.range_linearCombination]
  change Module.finrank k a.range = Module.finrank k b.range
  rw [← a.quotKerEquivRange.finrank_eq, ← b.quotKerEquivRange.finrank_eq, he]

variable {E : Type} [Field E] [NumberField E] {F : SAV.AbVar E} (W : Restriction ℚ E F)

private theorem restriction_dimNat :
    W.abVar.dimNat = Module.finrank ℚ E * F.dimNat := by
  obtain ⟨e⟩ := W.nonempty_baseChange_iso (Ω := AlgebraicClosure ℚ)
  have h : (W.abVar.baseChange (AlgebraicClosure ℚ)).dim =
      (F.conjProd ℚ (AlgebraicClosure ℚ)).dim :=
    TauCeti.AlgebraicGeometry.AbelianVariety.dim_eq_of_iso e
  rw [baseChange_dim, conjProd_dim_eq_finrank] at h
  let n := Module.finrank E F.toTC.TangentSpace
  have hn : F.dim = ((n : ℕ∞) : WithBot ℕ∞) :=
    (TauCeti.AlgebraicGeometry.AbelianVariety.finrank_tangentSpace_eq_dim F.toTC).symm
  have hn' : Module.finrank ℚ E • ((n : ℕ∞) : WithBot ℕ∞) =
      (((Module.finrank ℚ E * n : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [← WithBot.coe_nsmul, nsmul_eq_mul, Nat.cast_mul]
  unfold SAV.AbVar.dimNat
  rw [h, hn, hn']
  simp only [WithBot.unbotD_coe, ENat.toNat_natCast]

private theorem logTuple_sum_eq_zero_iff {K : Type} [Field K] {A : SAV.AbVar K}
    {O : OriginChart A} (u : ∀ σ : K →+* ℂ_[p], O.Logarithm (EmbCp p σ)) {M : Type}
    (x : M → A.Point K) (s : Finset M) (c : M → ℚ_[p]) :
    (∑ a ∈ s, c a • OriginChart.logTuple u (x a)) = 0 ↔
      ∀ (σ : K →+* ℂ_[p]) (r : O.R), (∑ a ∈ s, algebraMap ℚ_[p] ℂ_[p] (c a) *
        (show ℂ_[p] from OriginChart.logTuple u (x a) σ r)) = 0 := by
  constructor
  · intro h σ r
    have hh := congrFun (congrFun h σ) r
    simp only [Finset.sum_apply, Pi.zero_apply, Algebra.smul_def] at hh
    exact hh
  · intro h
    funext σ r
    simp only [Finset.sum_apply, Pi.zero_apply, Algebra.smul_def]
    exact h σ r

private theorem log_relations_iso {k : Type} [NormedField k] {A B : SAV.AbVar k}
    (e : A.toTC ≅ B.toTC) (C : OriginChart A) (D : OriginChart B)
    {M : Type} {x : M → A.Point k} {y : M → B.Point k}
    (he : ∀ a, (x a).toMul ≫ AbelianVariety.Hom.toOverHom e.hom = (y a).toMul)
    {z : M → C.R → k} {w : M → D.R → k}
    (hz : ∀ a, C.HasLog (x a) (z a)) (hw : ∀ a, D.HasLog (y a) (w a))
    (s : Finset M) (c : M → k) :
    (∀ r, ∑ a ∈ s, c a * z a r = 0) ↔ ∀ r, ∑ a ∈ s, c a * w a r = 0 := by
  let f : A.sch ⟶ B.sch := AbelianVariety.Hom.toOverHom e.hom
  let g : B.sch ⟶ A.sch := AbelianVariety.Hom.toOverHom e.inv
  have hf : IsMonHom f := inferInstanceAs (IsMonHom (AbelianVariety.Hom.toOverHom e.hom))
  have hg : IsMonHom g := inferInstanceAs (IsMonHom (AbelianVariety.Hom.toOverHom e.inv))
  have hxy (a : M) : homPoint f k (x a) = y a :=
    congrArg Additive.ofMul (he a)
  have hyx (a : M) : homPoint g k (y a) = x a := by
    apply Additive.toMul.injective
    change (y a).toMul ≫ AbelianVariety.Hom.toOverHom e.inv = (x a).toMul
    rw [← he]
    let i : A.sch ≅ B.sch := AbelianVariety.Hom.toOverFunctor.mapIso e
    change ((x a).toMul ≫ i.hom) ≫ i.inv = (x a).toMul
    exact (Category.assoc _ i.hom i.inv).trans
      ((congrArg ((x a).toMul ≫ ·) i.hom_inv_id).trans (Category.comp_id _))
  exact ⟨OriginChart.sum_log_eq_zero_of_hom f C D hz
    (fun a ↦ by rw [hxy]; exact hw a) s c,
    OriginChart.sum_log_eq_zero_of_hom g D C hw
      (fun a ↦ by rw [hyx]; exact hz a) s c⟩

private theorem log_relations_rat (B : SAV.AbVar ℚ) (O : OriginChart B)
    (u : ∀ σ : ℚ →+* ℂ_[p], O.Logarithm (EmbCp p σ)) :
    ∃ (C : OriginChart (B.baseChange ℂ_[p])) (z : B.Point ℚ → C.R → ℂ_[p]),
      (∀ a, C.HasLog (toBaseChange B (B.map (Algebra.ofId ℚ ℂ_[p]) a)) (z a)) ∧
      ∀ (s : Finset (B.Point ℚ)) (c : B.Point ℚ → ℂ_[p]),
        (∀ r, ∑ a ∈ s, c a * z a r = 0) ↔
          ∀ (σ : ℚ →+* ℂ_[p]) (r : O.R), ∑ a ∈ s, c a *
            (show ℂ_[p] from OriginChart.logTuple u a σ r) = 0 := by
  let σ₀ := algebraMap ℚ ℂ_[p]
  let z₀ (a : B.Point ℚ) (r : O.R) : ℂ_[p] := OriginChart.logTuple u a σ₀ r
  have hz (a : B.Point ℚ) : O.HasLog (B.map (Algebra.ofId ℚ ℂ_[p]) a) (z₀ a) :=
    (u σ₀).spec _
  refine ⟨O.baseChange, fun a ↦ (hz a).linear.liftBaseChange ℂ_[p],
    fun a ↦ (hz a).baseChange, fun s c ↦ ?_⟩
  rw [OriginChart.forall_sum_liftBaseChange_eq_zero_iff (fun a ↦ (hz a).linear)]
  constructor
  · intro h σ
    rw [Subsingleton.elim σ σ₀]
    exact h
  · exact fun h ↦ h σ₀

/-- **The defect of a Weil restriction** (`eq:big`, layerfinite.tex l.114–118). For an abelian
variety `F` over a number field `E` and its Weil restriction `B = Res_{E/ℚ} F`,
`δ_p(B/ℚ) = δ_p(F/E)`, for any origin charts and local logarithms.

Proof. `dim B = [E:ℚ] dim F`. By `Restriction.pointEquiv`, `B(ℂ_p) ≃ F(E ⊗_ℚ ℂ_p)`, and
`E ⊗_ℚ ℂ_p ≅ ∏_σ ℂ_p` over the embeddings `σ : E → ℂ_p`. So `B_{ℂ_p} ≅ ∏_σ F ⊗_{E,σ} ℂ_p`. For each chart,
the logarithms before and after this isomorphism satisfy the same finite linear relations,
by functoriality in both directions and the product and base change formulas. Rational points correspond by
`Restriction.rationalEquiv`. Hence `ℒ_p(B/ℚ) ≅ ℒ_p(F/E)` over `ℚ_p`. -/
theorem defect_restriction {E : Type} [Field E] [NumberField E] (F : SAV.AbVar E)
    (W : Restriction ℚ E F) (O₀ : OriginChart W.abVar)
    (u₀ : ∀ σ : ℚ →+* ℂ_[p], O₀.Logarithm (EmbCp p σ)) (O : OriginChart F)
    (u : ∀ σ : E →+* ℂ_[p], O.Logarithm (EmbCp p σ)) :
    defect p W.abVar O₀ u₀ = defect p F O u := by
  let x (a : W.abVar.Point ℚ) :=
    toBaseChange (k := ℂ_[p]) W.abVar (W.abVar.map (Algebra.ofId ℚ ℂ_[p]) a)
  let y (a : W.abVar.Point ℚ) := W.conjPointEquiv (Ω := ℂ_[p]) ℂ_[p] (x a)
  obtain ⟨e, he⟩ := W.exists_baseChange_iso_with_points (Ω := ℂ_[p])
  have he' (a : W.abVar.Point ℚ) :
      (x a).toMul ≫ AbelianVariety.Hom.toOverHom e.hom = (y a).toMul :=
    he ℂ_[p] (x a).toMul
  obtain ⟨C, z, hz, hC⟩ := log_relations_rat p W.abVar O₀ u₀
  obtain ⟨D, w, hw, hD⟩ := OriginChart.exists_hasLog_conjProd p O u y W.rationalEquiv
    (fun a σ ↦ W.conjPointEquiv_rational a σ)
  have hd : Module.finrank ℚ_[p] (defectLogSpace p W.abVar O₀ u₀) =
      Module.finrank ℚ_[p] (defectLogSpace p F O u) := by
    unfold defectLogSpace OriginChart.logSpace
    rw [MordellWeil.range_extend, MordellWeil.range_extend]
    apply finrank_span_eq_of_relations W.rationalEquiv.toEquiv
    intro s c
    let d (a : W.abVar.Point ℚ) := algebraMap ℚ_[p] ℂ_[p] (c a)
    exact (logTuple_sum_eq_zero_iff p u₀ id s c).trans <|
      (hC s d).symm.trans <| (log_relations_iso e C D he' hz hw s d).trans <|
        (hD s d).trans (logTuple_sum_eq_zero_iff p u W.rationalEquiv s c).symm
  unfold defect
  rw [Module.finrank_self, one_mul, restriction_dimNat, hd]

end SectionConjecture

end
