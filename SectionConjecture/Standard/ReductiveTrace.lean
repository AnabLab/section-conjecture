import SectionConjecture.LogBound.Projection.Endomorphisms
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# Scalars in a semisimple linear Lie algebra (for (11.4), `eq:matrix`)

Let `W` be a Lie algebra of endomorphisms acting semisimply in characteristic zero.
Then `W` is the sum of its centre and its commutators. Hence `1 ∈ W` as soon as every
endomorphism commuting with `W` and orthogonal to it for the trace has trace zero.
Complete reducibility of the conjugation action is not assumed.
-/

noncomputable section
open Module
open LinearMap (trace)
open scoped TensorProduct DirectSum

namespace SectionConjecture.Standard.LieTrace

section Commutator
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The commutator map `Y ↦ D * Y - Y * D`. -/
def br (D : Module.End K V) : Module.End K (Module.End K V) :=
  LinearMap.mulLeft K D - LinearMap.mulRight K D

/-- Evaluate the adjoint action on an endomorphism. -/
theorem br_apply (D Y : Module.End K V) : br D Y = D * Y - Y * D := rfl

/-- The commutator is skew-symmetric. -/
theorem br_swap (X Y : Module.End K V) : br X Y = -br Y X := by
  rw [br_apply, br_apply, neg_sub]

/-- The bracket vanishes precisely for commuting endomorphisms. -/
theorem br_eq_zero_iff {X Y : Module.End K V} : br X Y = 0 ↔ X * Y = Y * X := by
  rw [br_apply, sub_eq_zero]

/-- Trace is invariant under cyclic permutation of two factors. -/
theorem trace_comm' (A B : Module.End K V) : trace K V (A * B) = trace K V (B * A) :=
  LinearMap.trace_mul_comm K A B

/-- The trace pairing is invariant under the adjoint action. -/
theorem trace_br (X Y Z : Module.End K V) :
    trace K V (br X Y * Z) = trace K V (X * br Y Z) := by
  rw [br_apply, br_apply, sub_mul, mul_sub, map_sub, map_sub, mul_assoc X Y Z,
    mul_assoc Y X Z, trace_comm' Y (X * Z), mul_assoc X Z Y]

/-- Move the adjoint action to the other factor in the trace pairing. -/
theorem trace_br' (T X Y : Module.End K V) :
    trace K V (T * br X Y) = -trace K V (X * br T Y) := by
  rw [← trace_br T X Y, ← trace_br X T Y, br_swap T X, neg_mul, map_neg]

end Commutator

section Closed

attribute [local instance 100] LieRing.ofAssociativeRing

open Algebra LieAlgebra Module.End Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem ad_eq_br (D : End K V) : ad K _ D = br D := rfl

variable [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]

/-- The trace test in Cartan's criterion with the commutator range on `W`.
The adjoint of the interpolating operator is a polynomial in `br D` with zero constant term. -/
private theorem isNilpotent_of_trace (D : End K V) (W : Submodule K (End K V))
    (hW : ∀ Y ∈ W, br D Y ∈ W)
    (ht : ∀ T : End K V, (∀ Y ∈ W, br T Y ∈ W.map (br D)) → trace K V (T * D) = 0) :
    IsNilpotent D := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [Subsingleton.elim D 0]
    exact ⟨1, pow_one _⟩
  obtain ⟨n, hn, s, hs, hnil, hss, hD⟩ := D.exists_isNilpotent_isSemisimple
  have hns : Commute n s :=
    commute_of_mem_adjoin_singleton_of_commute hs (commute_of_mem_adjoin_self hn).symm
  suffices h : s = 0 by rwa [hD, h, add_zero]
  classical
  let E := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    s.eigenspaces_iSupIndep hss.iSup_eigenspace_eq_top
  let I := (μ : K) × Fin (finrank K (s.eigenspace μ))
  let v : Basis I K V := E.collectedBasis fun μ ↦ finBasis K (s.eigenspace μ)
  let : Fintype I := FiniteDimensional.fintypeBasisIndex v
  let μ : I → K := Sigma.fst
  have hsv (i : I) : s (v i) = μ i • v i :=
    mem_eigenspace_iff.mp (E.collectedBasis_mem _ i)
  suffices hμ : ∀ i, μ i = 0 by
    apply v.ext
    intro i
    rw [hsv, hμ, zero_smul, LinearMap.zero_apply]
  intro i
  refine (Module.forall_dual_apply_eq_zero_iff ℚ (μ i)).mp fun φ ↦ ?_
  let ψ : K →+ K := (algebraMap ℚ K).toAddMonoidHom.comp φ.toAddMonoidHom
  let a : I → K := ψ ∘ μ
  let T : End K V := (Matrix.diagonal a).toLin v v
  have hTv (j : I) : T (v j) = a j • v j :=
    mem_eigenspace_iff.mp (hasEigenvector_toLin_diagonal a j v).1
  have hq : ∃ q : K[X], q.aeval (ad K _ D) = ad K _ T := by
    obtain ⟨r, hr⟩ : ∃ r : K[X], r.aeval (ad K _ s) = ad K _ T := by
      let difference (ij : I × I) := μ ij.1 - μ ij.2
      obtain ⟨r, hr⟩ := (Polynomial.exists_eval_eq_iff difference (ψ ∘ difference)).mpr
        (fun _ _ h ↦ congrArg ψ h)
      refine ⟨r, v.end.ext fun ⟨j, l⟩ ↦ ?_⟩
      have h₁ : ⁅s, v.end (j, l)⁆ = (μ j - μ l) • v.end (j, l) := by
        rw [instLieRingModule_eq, v.lie_end_of_apply_eq_smul μ s hsv]
      have h₂ : ⁅T, v.end (j, l)⁆ = (a j - a l) • v.end (j, l) := by
        rw [instLieRingModule_eq, v.lie_end_of_apply_eq_smul a T hTv]
      rw [ad_apply, ← instLieRingModule_eq, aeval_apply_of_mem_apply_eq_smul h₁, hr (j, l), h₂]
      simp only [Function.comp_apply, difference, map_sub, a]
    obtain ⟨p, hp⟩ := adjoin_mem_exists_aeval K (ad K _ D) (by
      rw [hD]
      exact ad_mem_adjoin_of_isSemisimple hns hnil hss)
    exact ⟨r.comp p, by rw [aeval_comp, hp, hr]⟩
  obtain ⟨q, hq⟩ := hq
  rw [ad_eq_br, ad_eq_br] at hq
  have hq₀ : q.coeff 0 = 0 := by
    have h := aeval_apply_of_mem_apply_eq_smul (p := q) (f := br D) (x := 1) (μ := 0)
      (by rw [br_apply, mul_one, one_mul, sub_self, zero_smul])
    rw [hq, br_apply, mul_one, one_mul, sub_self] at h
    rw [coeff_zero_eq_eval_zero]
    exact (smul_eq_zero.mp h.symm).resolve_right one_ne_zero
  obtain ⟨q', hq'⟩ := X_dvd_iff.mpr hq₀
  have htr := ht T fun Y hY ↦ by
    use q'.aeval (br D) Y, q'.aeval_apply_smul_mem_of_le_comap hY (br D) hW
    rw [hq', map_mul, aeval_X] at hq
    exact LinearMap.congr_fun hq Y
  rw [trace_comm' T D] at htr
  have hnT : Commute n T := by
    suffices hT : T ∈ K[s] from commute_of_mem_adjoin_singleton_of_commute hT hns
    rw [adjoin_singleton_eq_range_aeval]
    obtain ⟨p, hp⟩ := (Polynomial.exists_eval_eq_iff μ a).mpr (fun _ _ h ↦ congrArg ψ h)
    refine ⟨p, v.ext fun j ↦ ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_apply_of_mem_apply_eq_smul (hsv j), hp, hTv]
  have htr_n : trace K V (n * T) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent (hnT.isNilpotent_mul_right hnil)).eq_zero
  have htr_s : trace K V (s * T) = ∑ j, a j * μ j := by
    rw [LinearMap.trace_eq_matrix_trace _ v, Matrix.trace]
    exact Finset.sum_congr rfl <| by simp [LinearMap.toMatrix_apply, hTv, hsv]
  rw [hD, add_mul, map_add, htr_n, htr_s, zero_add] at htr
  have hterm (j : I) : φ (a j * μ j) = φ (μ j) ^ 2 := by
    change φ (algebraMap ℚ K (φ (μ j)) * μ j) = _
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, sq]
  have hsum : ∑ j, φ (μ j) ^ 2 = 0 := by
    have h := congrArg φ htr
    simp only [map_sum, map_zero, hterm] at h
    exact h
  exact eq_zero_of_pow_eq_zero <|
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ _)

end Closed

section BaseChange
variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

private theorem isNilpotent_of_mem_span_aux (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K]
    (W N : Submodule k (Module.End k V)) (D : Module.End k V)
    (hDW : ∀ Y ∈ W, br D Y ∈ W)
    (hN : ∀ X ∈ N, ∀ Y ∈ W, trace k V (X * br D Y) = 0)
    (hD : D ∈ Submodule.span k {Z | ∃ X ∈ N, ∃ Y ∈ W, br X Y = Z}) : IsNilpotent D := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let β := Module.End.baseChangeHom k K V
  have hβ : Function.Injective β := LinearMap.baseChangeHom_injective ..
  have htr (X : Module.End k V) :
      trace K (K ⊗[k] V) (β X) = algebraMap k K (trace k V X) := X.trace_baseChange K
  have hbr (X Y : Module.End k V) : β (br X Y) = br (β X) (β Y) := by
    rw [br_apply, br_apply, map_sub, map_mul, map_mul]
  let W' : Submodule K (Module.End K (K ⊗[k] V)) :=
    Submodule.span K (β '' (W : Set (Module.End k V)))
  have hW' : W' ≤ W'.comap (br (β D)) := Submodule.span_le.mpr (by
    rintro _ ⟨Y, hY, rfl⟩
    change br (β D) (β Y) ∈ W'
    rw [← hbr]
    exact Submodule.subset_span ⟨br D Y, hDW Y hY, rfl⟩)
  have hX (X : Module.End k V) (hXN : X ∈ N) : W' ≤ LinearMap.ker
      (trace K (K ⊗[k] V) ∘ₗ LinearMap.mulLeft K (β X) ∘ₗ br (β D)) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨Y, hY, rfl⟩
      change trace K (K ⊗[k] V) (β X * br (β D) (β Y)) = 0
      rw [← hbr, ← map_mul, htr, hN X hXN Y hY, map_zero])
  have hnil : IsNilpotent (β D) := by
    refine isNilpotent_of_trace (β D) W' (fun Y hY => hW' hY) fun T hT => ?_
    suffices h : ∀ Z ∈ Submodule.span k {Z | ∃ X ∈ N, ∃ Y ∈ W, br X Y = Z},
        trace K (K ⊗[k] V) (T * β Z) = 0 from h D hD
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨X, hXN, Y, hY, rfl⟩ := h
      obtain ⟨Z', hZ', he⟩ := hT (β Y) (Submodule.subset_span ⟨Y, hY, rfl⟩)
      have he' : br (β D) Z' = br T (β Y) := he
      have h0 : trace K (K ⊗[k] V) (β X * br (β D) Z') = 0 :=
        LinearMap.mem_ker.mp (hX X hXN hZ')
      rw [hbr, trace_br', ← he', h0, neg_zero]
    | zero => rw [map_zero, mul_zero, map_zero]
    | add _ _ _ _ hx hy => rw [map_add, mul_add, map_add, hx, hy, add_zero]
    | smul c _ _ hx =>
      rw [map_smul, mul_smul_comm, LinearMap.map_smul_of_tower, hx, smul_zero]
  obtain ⟨n, hn⟩ := hnil
  exact ⟨n, hβ (by rw [map_pow, hn, map_zero])⟩

/-- A relative form of Cartan’s nilpotence test for an element in the span of commutators. -/
theorem isNilpotent_of_mem_span (W N : Submodule k (Module.End k V)) (D : Module.End k V)
    (hDW : ∀ Y ∈ W, br D Y ∈ W)
    (hN : ∀ X ∈ N, ∀ Y ∈ W, trace k V (X * br D Y) = 0)
    (hD : D ∈ Submodule.span k {Z | ∃ X ∈ N, ∃ Y ∈ W, br X Y = Z}) : IsNilpotent D :=
  isNilpotent_of_mem_span_aux (AlgebraicClosure k) W N D hDW hN hD
end BaseChange

section Engel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- On every nonzero stable subspace for a Lie algebra of nilpotent endomorphisms,
Engel's theorem supplies a common nonzero vector in their kernels. -/
theorem exists_killed (R : Submodule k (Module.End k V))
    (hbr : ∀ X ∈ R, ∀ Y ∈ R, br X Y ∈ R) (hnil : ∀ X ∈ R, IsNilpotent X)
    (U : Submodule k V) (hU : ∀ X ∈ R, ∀ v ∈ U, X v ∈ U) (hne : U ≠ ⊥) :
    ∃ v ∈ U, v ≠ 0 ∧ ∀ X ∈ R, X v = 0 := by
  let L : LieSubalgebra k (Module.End k V) :=
    { R with lie_mem' := fun {X Y} hX hY ↦ hbr X hX Y hY }
  let := LieRingModule.compLieHom V L.incl
  let := LieModule.compLieHom V L.incl
  have : LieModule.IsNilpotent L V := (LieModule.isNilpotent_iff_forall' (R := k)).mpr
    fun x ↦ hnil x.val x.property
  let M : LieSubmodule k L V :=
    { U with lie_mem := fun {x v} hv ↦ hU x.val x.property v hv }
  have : Nontrivial M := (LieSubmodule.nontrivial_iff_ne_bot (N := M)).mpr
    fun h ↦ hne (congrArg LieSubmodule.toSubmodule h)
  have : LieModule.IsNilpotent L M :=
    (show Function.Injective M.incl.toLinearMap from M.injective_incl).lieModuleIsNilpotent
      (f := LieHom.id) fun _ _ ↦ rfl
  let T := LieModule.maxTrivSubmodule k L M
  have : Nontrivial T := LieModule.nontrivial_max_triv_of_isNilpotent k L M
  obtain ⟨v, hv⟩ := exists_ne (0 : T)
  refine ⟨v.val.val, v.val.property, fun h ↦ hv (Subtype.ext (Subtype.ext h)), ?_⟩
  intro X hX
  have hz := (LieModule.mem_maxTrivSubmodule k L M v.val).mp v.property ⟨X, hX⟩
  exact congrArg Subtype.val hz

/-- An ideal of a completely reducible Lie algebra of endomorphisms is zero if
each endomorphism in the ideal is nilpotent. -/
theorem eq_zero_of_nilpotent_ideal (W R : Submodule k (Module.End k V))
    (hRid : ∀ D ∈ R, ∀ Y ∈ W, br D Y ∈ R) (hRW : R ≤ W) (hnil : ∀ D ∈ R, IsNilpotent D)
    (hc : ∀ U : Submodule k V, (∀ Y ∈ W, ∀ v ∈ U, Y v ∈ U) →
      ∃ U' : Submodule k V, IsCompl U U' ∧ ∀ Y ∈ W, ∀ v ∈ U', Y v ∈ U') :
    ∀ D ∈ R, D = 0 := by
  let U : Submodule k V :=
    { carrier := {v | ∀ D ∈ R, D v = 0}
      zero_mem' := fun D _ ↦ map_zero D
      add_mem' := fun {v w} hv hw D hD ↦ by rw [map_add, hv D hD, hw D hD, add_zero]
      smul_mem' := fun c v hv D hD ↦ by rw [map_smul, hv D hD, smul_zero] }
  have hU : ∀ Y ∈ W, ∀ v ∈ U, Y v ∈ U := by
    intro Y hY v hv
    change ∀ D ∈ R, D (Y v) = 0
    intro D hD
    have hv' : ∀ D ∈ R, D v = 0 := hv
    have h1 : D (Y v) = (br D Y) v + Y (D v) := by
      change D (Y v) = (D (Y v) - Y (D v)) + Y (D v)
      rw [sub_add_cancel]
    rw [h1, hv' _ (hRid D hD Y hY), hv' D hD, map_zero, add_zero]
  obtain ⟨U', hUU', hU'⟩ := hc U hU
  have hbot : U' = ⊥ := by
    by_contra hne
    obtain ⟨v, hv, hv0, hk⟩ := exists_killed R (fun X hX Y hY ↦ hRid X hX Y (hRW hY)) hnil
      U' (fun X hX v hv ↦ hU' X (hRW hX) v hv) hne
    exact hv0 (Submodule.disjoint_def.mp hUU'.disjoint v hk hv)
  have htop : U = ⊤ := by simpa only [hbot, sup_bot_eq] using hUU'.sup_eq_top
  intro D hD
  apply LinearMap.ext
  intro v
  have hv : v ∈ U := by rw [htop]; exact Submodule.mem_top
  exact hv D hD

end Engel

section Reductive
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

/-- The span of the commutators. -/
def derived (W : Submodule k (Module.End k V)) : Submodule k (Module.End k V) :=
  Submodule.span k {Z | ∃ X ∈ W, ∃ Y ∈ W, br X Y = Z}

/-- The annihilator for the trace pairing. -/
def orth (P : Submodule k (Module.End k V)) : Submodule k (Module.End k V) where
  carrier := {X | ∀ Z ∈ P, trace k V (X * Z) = 0}
  zero_mem' := fun Z _ => by rw [zero_mul, map_zero]
  add_mem' := fun {X Y} hX hY Z hZ => by rw [add_mul, map_add, hX Z hZ, hY Z hZ, add_zero]
  smul_mem' := fun c X hX Z hZ => by rw [smul_mul_assoc, map_smul, hX Z hZ, smul_zero]

/-- The elements of `W` orthogonal to its commutators; they turn out to be central. -/
def centralPart (W : Submodule k (Module.End k V)) : Submodule k (Module.End k V) :=
  W ⊓ orth (derived W)

/-- Membership in the orthogonal complement of the derived algebra inside the Lie algebra. -/
theorem mem_centralPart {W : Submodule k (Module.End k V)} {X : Module.End k V} :
    X ∈ centralPart W ↔ X ∈ W ∧ ∀ Z ∈ derived W, trace k V (X * Z) = 0 := Iff.rfl

/-- An endomorphism commuting with the generators commutes with the algebra. -/
theorem commute_adjoin {S : Set (Module.End k V)} {f : Module.End k V}
    (h : ∀ X ∈ S, f * X = X * f) : ∀ a ∈ Algebra.adjoin k S, f * a = a * f := by
  have hle : Algebra.adjoin k S ≤ Subalgebra.centralizer k {f} :=
    Algebra.adjoin_le fun X hX => (Subalgebra.mem_centralizer_iff k).mpr (by
      rintro _ rfl; exact h X hX)
  exact fun a ha => (Subalgebra.mem_centralizer_iff k).mp (hle ha) f (Set.mem_singleton f)

/-- Semisimplicity of the generated algebra supplies invariant complements. -/
theorem exists_stable_compl {W : Submodule k (Module.End k V)}
    {A : Subalgebra k (Module.End k V)}
    (hA : Algebra.adjoin k (W : Set (Module.End k V)) = A) (hs : IsSemisimpleModule A V)
    (U : Submodule k V) (hU : ∀ Y ∈ W, ∀ v ∈ U, Y v ∈ U) :
    ∃ U' : Submodule k V, IsCompl U U' ∧ ∀ Y ∈ W, ∀ v ∈ U', Y v ∈ U' := by
  subst hA
  have hst (a : Module.End k V)
      (ha : a ∈ Algebra.adjoin k (W : Set (Module.End k V))) : ∀ v ∈ U, a v ∈ U := by
    refine Algebra.adjoin_induction (p := fun f _ ↦ ∀ v ∈ U, f v ∈ U) ?_ ?_ ?_ ?_ ha
    · exact fun f hf v hv => hU f hf v hv
    · intro a v hv
      rw [Module.algebraMap_end_apply]
      exact U.smul_mem a hv
    · intro f g _ _ hf hg v hv
      exact U.add_mem (hf v hv) (hg v hv)
    · intro f g _ _ hf hg v hv
      exact hf (g v) (hg v hv)
  let U₀ : Submodule (Algebra.adjoin k (W : Set (Module.End k V))) V :=
    { carrier := U
      zero_mem' := U.zero_mem
      add_mem' := U.add_mem
      smul_mem' := fun f v hv ↦ hst f.val f.property v hv }
  rw [isSemisimpleModule_iff, complementedLattice_iff] at hs
  obtain ⟨Q, hQ⟩ := hs U₀
  refine ⟨Q.restrictScalars k, ?_,
    fun Y hY v hv => Q.smul_mem ⟨Y, Algebra.subset_adjoin hY⟩ hv⟩
  have h := (Submodule.isCompl_restrictScalars_iff k).mpr hQ
  exact h

/-- The commutant is orthogonal to the span of all brackets. -/
theorem trace_mul_derived {W : Submodule k (Module.End k V)} {f : Module.End k V}
    (hf : ∀ X ∈ W, f * X = X * f) : ∀ Z ∈ derived W, trace k V (f * Z) = 0 := by
  have h : derived W ≤ LinearMap.ker (trace k V ∘ₗ LinearMap.mulLeft k f) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨X, hX, Y, hY, rfl⟩
      change trace k V (f * br X Y) = 0
      rw [← trace_br, br_eq_zero_iff.mpr (hf X hX), zero_mul, map_zero])
  exact fun Z hZ => LinearMap.mem_ker.mp (h hZ)

variable [FiniteDimensional k V]

/-- A subspace with nondegenerate trace pairing splits off its orthogonal complement. -/
theorem le_sup_of_disjoint (W P : Submodule k (Module.End k V)) (hP : P ≤ W)
    (h : ∀ Z ∈ W ⊓ orth P, Z ∈ P → Z = 0) : W ≤ (W ⊓ orth P) ⊔ P := by
  let φ : W →ₗ[k] Module.Dual k P :=
    LinearMap.mk₂ k (fun (X : W) (Z : P) => trace k V (X.val * Z.val))
      (fun X Y Z => by
        change trace k V ((X.val + Y.val) * Z.val) = _; rw [add_mul, map_add])
      (fun c X Z => by
        change trace k V ((c • X.val) * Z.val) = _; rw [smul_mul_assoc, map_smul])
      (fun X Y Z => by
        change trace k V (X.val * (Y.val + Z.val)) = _; rw [mul_add, map_add])
      (fun c X Z => by
        change trace k V (X.val * (c • Z.val)) = _; rw [mul_smul_comm, map_smul])
  have h1 := φ.finrank_range_add_finrank_ker
  have h2 : finrank k (LinearMap.range φ) ≤ finrank k P :=
    (Submodule.finrank_le _).trans (Subspace.dual_finrank_eq (K := k) (V := P)).le
  have h3 : finrank k (LinearMap.ker φ) ≤
      finrank k (W ⊓ orth P : Submodule k (Module.End k V)) := by
    rw [(Submodule.equivMapOfInjective W.subtype W.subtype_injective
      (LinearMap.ker φ)).finrank_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨X, hX, rfl⟩
    exact Submodule.mem_inf.mpr ⟨X.property, fun Z hZ =>
      LinearMap.congr_fun (LinearMap.mem_ker.mp hX) ⟨Z, hZ⟩⟩
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ orth P) P
  have h5 : (W ⊓ orth P) ⊓ P = ⊥ := (Submodule.eq_bot_iff _).mpr fun Z hZ =>
    h Z (Submodule.mem_inf.mp hZ).1 (Submodule.mem_inf.mp hZ).2
  rw [h5, finrank_bot, add_zero] at h4
  exact (Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left hP) (by omega)).ge

variable [CharZero k]

open LogBound.Kummer.Regular (average partner trace_average detect)

/-- Right multiplication by a commuting endomorphism passes through averaging. -/
theorem average_mul {ι : Type} [Fintype ι] {A : Subalgebra k (Module.End k V)}
    [IsSemisimpleRing A] (b : Basis ι k A) (Y Z : Module.End k V)
    (hZ : ∀ a : A, A.val a * Z = Z * A.val a) :
    average b A.val (Y * Z) = average b A.val Y * Z := by
  unfold average
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_assoc _ Z, ← hZ (partner k b i), ← mul_assoc]

/-- The elements of `W` orthogonal to the commutators are central. -/
theorem br_centralPart {W : Submodule k (Module.End k V)}
    (hbr : ∀ X ∈ W, ∀ Y ∈ W, br X Y ∈ W) {A : Subalgebra k (Module.End k V)}
    (hA : Algebra.adjoin k (W : Set (Module.End k V)) = A) (hs : IsSemisimpleModule A V) :
    ∀ X ∈ centralPart W, ∀ Y ∈ W, br X Y = 0 := by
  have hPW : derived W ≤ W := Submodule.span_le.mpr (by
    rintro _ ⟨X, hX, Y, hY, rfl⟩; exact hbr X hX Y hY)
  have hbrP : ∀ X ∈ W, ∀ Y ∈ W, br X Y ∈ derived W := fun X hX Y hY =>
    Submodule.subset_span ⟨X, hX, Y, hY, rfl⟩
  have hNid : ∀ X ∈ centralPart W, ∀ Y ∈ W, br X Y ∈ centralPart W := fun X hX Y hY =>
    mem_centralPart.mpr ⟨hbr X (mem_centralPart.mp hX).1 Y hY, fun Z hZ => by
      rw [trace_br]; exact (mem_centralPart.mp hX).2 _ (hbrP Y hY Z (hPW hZ))⟩
  let R : Submodule k (Module.End k V) :=
    Submodule.span k {Z | ∃ X ∈ centralPart W, ∃ Y ∈ W, br X Y = Z}
  have hRN : R ≤ centralPart W := Submodule.span_le.mpr (by
    rintro _ ⟨X, hX, Y, hY, rfl⟩; exact hNid X hX Y hY)
  have hNW : centralPart W ≤ W := inf_le_left
  have hRid : ∀ D ∈ R, ∀ Y ∈ W, br D Y ∈ R := fun D hD Y hY =>
    Submodule.subset_span ⟨D, hRN hD, Y, hY, rfl⟩
  have hnil : ∀ D ∈ R, IsNilpotent D := fun D hD =>
    isNilpotent_of_mem_span W (centralPart W) D (fun Y hY => hbr D (hNW (hRN hD)) Y hY)
      (fun X hX Y hY => (mem_centralPart.mp hX).2 _ (hbrP D (hNW (hRN hD)) Y hY)) hD
  intro X hX Y hY
  exact eq_zero_of_nilpotent_ideal W R hRid (hRN.trans hNW) hnil
    (exists_stable_compl hA hs) _ (Submodule.subset_span ⟨X, hX, Y, hY, rfl⟩)

omit [CharZero k] in
/-- Every linear form on `End V` is a trace pairing. -/
theorem exists_trace_repr (φ : Module.Dual k (Module.End k V)) :
    ∃ Y : Module.End k V, ∀ X, φ X = trace k V (X * Y) := by
  let e : Module.End k V →ₗ[k] Module.Dual k (Module.End k V) :=
    (LinearMap.mul k (Module.End k V)).flip.compr₂ (trace k V)
  have hi : Function.Injective e := (injective_iff_map_eq_zero _).mpr fun Y hY =>
    detect fun X => LinearMap.congr_fun hY X
  let E := LinearEquiv.ofInjectiveOfFinrankEq e hi
    (Subspace.dual_finrank_eq (K := k) (V := Module.End k V)).symm
  exact ⟨E.symm φ, fun X => (LinearMap.congr_fun (E.apply_symm_apply φ) X).symm⟩

/-- The Lie-theoretic step for (11.4) (`eq:matrix`): a Lie algebra `W` acting
semisimply contains `1` if every `f` commuting with `W` and orthogonal to it has
trace zero. -/
theorem one_mem_of_trace (W : Submodule k (Module.End k V))
    (hbr : ∀ X ∈ W, ∀ Y ∈ W, br X Y ∈ W) (A : Subalgebra k (Module.End k V))
    (hA : Algebra.adjoin k (W : Set (Module.End k V)) = A) (hs : IsSemisimpleModule A V)
    (ht : ∀ f : Module.End k V, (∀ X ∈ W, f * X = X * f) →
      (∀ X ∈ W, trace k V (f * X) = 0) → trace k V f = 0) :
    (1 : Module.End k V) ∈ W := by
  have hring : IsSemisimpleRing A := LogBound.Kummer.Two.semisimple_of_action A hs
  let b := Module.finBasis k A
  have hz := br_centralPart hbr hA hs
  have hzA (Z : Module.End k V) (hZ : Z ∈ centralPart W) (a : A) :
      A.val a * Z = Z * A.val a :=
    (commute_adjoin (S := (W : Set (Module.End k V)))
      (fun X hX => br_eq_zero_iff.mp (hz Z hZ X hX)) a.val
      (by rw [hA]; exact a.property)).symm
  have havg (Y : Module.End k V) : ∀ X ∈ W,
      average b A.val Y * X = X * average b A.val Y := fun X hX =>
    (LogBound.Kummer.Regular.commute b A.val Y
      ⟨X, by rw [← hA]; exact Algebra.subset_adjoin hX⟩).symm
  have hPW : derived W ≤ W := Submodule.span_le.mpr (by
    rintro _ ⟨X, hX, Y, hY, rfl⟩; exact hbr X hX Y hY)
  have hW : W ≤ centralPart W ⊔ derived W :=
    le_sup_of_disjoint W (derived W) hPW fun Z hZ hZP => detect fun X => by
      rw [← trace_average b A.val (X * Z), average_mul b X Z (hzA Z hZ)]
      exact trace_mul_derived (havg X) Z hZP
  have hY0 (Y : Module.End k V) (hY : ∀ X ∈ W, trace k V (X * Y) = 0) :
      trace k V Y = 0 := by
    rw [← trace_average b A.val Y]
    refine ht _ (havg Y) fun X hX => ?_
    obtain ⟨Z, hZ, D, hD, rfl⟩ := Submodule.mem_sup.mp (hW hX)
    rw [mul_add, map_add, trace_mul_derived (havg Y) D hD, add_zero,
      ← average_mul b Y Z (hzA Z hZ), trace_average, trace_comm']
    exact hY Z (mem_centralPart.mp hZ).1
  refine (Submodule.Quotient.mk_eq_zero W).mp
    ((Module.forall_dual_apply_eq_zero_iff k _).mp fun ψ => ?_)
  obtain ⟨Y, hY⟩ := exists_trace_repr (ψ ∘ₗ W.mkQ)
  have h1 : ψ (Submodule.Quotient.mk (1 : Module.End k V)) = trace k V (1 * Y) := hY 1
  have hYW : ∀ X ∈ W, trace k V (X * Y) = 0 := fun X hX => by
    rw [← hY X]
    change ψ (W.mkQ X) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hX, map_zero]
  exact h1.trans (by rw [one_mul]; exact hY0 Y hYW)

/-- Form for a Galois image: `ℒ g` is the logarithm of `ρ g`, for `g` in a small open
subgroup `Γ`. Faltings over the corresponding finite extension gives `hs`. -/
theorem one_mem_span_of_family {Γ : Type*} (ρ ℒ : Γ → Module.End k V)
    (hadj : ∀ g, Algebra.adjoin k {ℒ g} = Algebra.adjoin k {ρ g})
    (hs : IsSemisimpleModule (Algebra.adjoin k (Set.range ρ)) V)
    (hbr : ∀ g h, br (ℒ g) (ℒ h) ∈ Submodule.span k (Set.range ℒ))
    (ht : ∀ f : Module.End k V, (∀ g, ρ g * f = f * ρ g) →
      (∀ g, trace k V (f * ℒ g) = 0) → trace k V f = 0) :
    (1 : Module.End k V) ∈ Submodule.span k (Set.range ℒ) := by
  let W := Submodule.span k (Set.range ℒ)
  have h1 (g : Γ) : W ≤ W.comap (br (ℒ g)) := Submodule.span_le.mpr (by
    rintro _ ⟨h, rfl⟩; exact hbr g h)
  have hW : ∀ X ∈ W, ∀ Y ∈ W, br X Y ∈ W := by
    intro X hX Y hY
    have h2 : W ≤ W.comap (br Y) := Submodule.span_le.mpr (by
      rintro _ ⟨g, rfl⟩
      change br Y (ℒ g) ∈ W
      rw [br_swap]
      exact W.neg_mem (h1 g hY))
    rw [br_swap]
    exact W.neg_mem (h2 hX)
  have hA : Algebra.adjoin k (W : Set (Module.End k V)) = Algebra.adjoin k (Set.range ρ) := by
    change Algebra.adjoin k
      (Submodule.span k (Set.range ℒ) : Set (Module.End k V)) = _
    rw [Algebra.adjoin_span]
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨g, rfl⟩
      have h : ℒ g ∈ Algebra.adjoin k {ρ g} := by
        rw [← hadj g]; exact Algebra.subset_adjoin (Set.mem_singleton _)
      exact Algebra.adjoin_mono (show ({ρ g} : Set (Module.End k V)) ⊆ Set.range ρ from
        Set.singleton_subset_iff.mpr (Set.mem_range_self g)) h
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨g, rfl⟩
      have h : ρ g ∈ Algebra.adjoin k {ℒ g} := by
        rw [hadj g]; exact Algebra.subset_adjoin (Set.mem_singleton _)
      exact Algebra.adjoin_mono (show ({ℒ g} : Set (Module.End k V)) ⊆ Set.range ℒ from
        Set.singleton_subset_iff.mpr (Set.mem_range_self g)) h
  refine one_mem_of_trace W hW _ hA hs fun f hf hf0 =>
    ht f (fun g => ?_) (fun g => hf0 _ (Submodule.subset_span ⟨g, rfl⟩))
  exact (commute_adjoin (S := (W : Set (Module.End k V))) hf (ρ g)
    (by rw [hA]; exact Algebra.subset_adjoin ⟨g, rfl⟩)).symm
end Reductive

end SectionConjecture.Standard.LieTrace
