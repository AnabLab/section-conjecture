import SectionConjecture.Masser.S8.General
import SectionConjecture.Standard.NeronTateLimit
import SectionConjecture.Standard.Projective
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper
import OAI.NumberTheory.Transcendence.Geo.Proj.Equations
import SectionConjecture.Masser.S9.Bridge.Irreducible

/-!
# S9a, M1–M3: the model, the embedding of its complex points, closed irreducible image
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence
open SectionConjecture MvPolynomial

namespace SectionConjecture.Masser.Bridge

/-! ## Projective space: local API -/

section PSAPI

variable {σ : Type}

/-- A point of an open set lies in a basic open `D(p)` inside it. -/
theorem ps_exists_basic {U : Set (PS σ)} (hU : IsOpen U) {x : PS σ} (hx : x ∈ U) :
    ∃ (p : MvPolynomial σ ℂ) (n : ℕ), p.IsHomogeneous n ∧ eval x.rep p ≠ 0 ∧
      {y : PS σ | eval y.rep p ≠ 0} ⊆ U := by
  induction hU generalizing x with
  | basic U hU =>
    obtain ⟨p, n, hp, rfl⟩ := hU
    exact ⟨p, n, hp, hx, le_rfl⟩
  | univ => exact ⟨1, 0, isHomogeneous_one σ ℂ, by simp, Set.subset_univ _⟩
  | inter U V _ _ hU hV =>
    obtain ⟨p, m, hp, hpx, hpU⟩ := hU hx.1
    obtain ⟨q, n, hq, hqx, hqV⟩ := hV hx.2
    refine ⟨p * q, m + n, hp.mul hq, by rw [map_mul]; exact mul_ne_zero hpx hqx,
      fun y hy => ?_⟩
    simp only [Set.mem_ofPred_eq, map_mul] at hy
    exact ⟨hpU (left_ne_zero_of_mul hy), hqV (right_ne_zero_of_mul hy)⟩
  | sUnion 𝒰 _ h =>
    obtain ⟨U, hU𝒰, hxU⟩ := hx
    obtain ⟨p, n, hp, hpx, hpU⟩ := h U hU𝒰 hxU
    exact ⟨p, n, hp, hpx, hpU.trans (Set.subset_sUnion_of_mem hU𝒰)⟩

/-- Preirreducibility from simultaneous nonvanishing of forms. -/
theorem ps_isPreirreducible {R : Set (PS σ)}
    (h : ∀ (p q : MvPolynomial σ ℂ) (m n : ℕ), p.IsHomogeneous m → q.IsHomogeneous n →
      (∃ x ∈ R, eval x.rep p ≠ 0) → (∃ y ∈ R, eval y.rep q ≠ 0) →
        ∃ z ∈ R, eval z.rep p ≠ 0 ∧ eval z.rep q ≠ 0) :
    IsPreirreducible R := by
  rintro u v hu hv ⟨a, haR, hau⟩ ⟨b, hbR, hbv⟩
  obtain ⟨p, m, hp, hpa, hpu⟩ := ps_exists_basic hu hau
  obtain ⟨q, n, hq, hqb, hqv⟩ := ps_exists_basic hv hbv
  obtain ⟨z, hzR, hzp, hzq⟩ := h p q m n hp hq ⟨a, haR, hpa⟩ ⟨b, hbR, hqb⟩
  exact ⟨z, hzR, hpu hzp, hqv hzq⟩

end PSAPI

/-! ## The model -/

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]}

local notation "F̄" => algebraicClosure F ℂ_[p]

variable (A : AbVar F)

scoped instance isSFT_sch : IsSFT A.sch.hom where

scoped instance isCommMonObj_sch : IsCommMonObj A.sch := inferInstance

/-- The abelian variety as a separated scheme of finite type over `F`. -/
noncomputable abbrev sft : SchFT F := ⟨A.sch.left, A.sch.hom⟩

/-- The model: the group scheme `A` as an OAI `AGp`. -/
noncomputable abbrev model : AGp (Sp F) := AGp.fromCommOver A.sch

theorem model_abVar : (model A).AbVar :=
  (AGp.abVar_iff_of_field _).mpr ⟨inferInstanceAs (IsProper A.sch.hom),
    inferInstanceAs (GeometricallyIntegral A.sch.hom)⟩

variable [FiniteDimensional ℚ F]

scoped instance isAlgebraic_qbar : Algebra.IsAlgebraic ℚ F̄ := Algebra.IsAlgebraic.trans ℚ F F̄

variable (F) in
/-- A field embedding `F̄ → ℂ`. -/
noncomputable def embed : F̄ →+* ℂ := (IsAlgClosed.lift : F̄ →ₐ[ℚ] ℂ).toRingHom

variable (F) in
/-- The induced embedding of `F`. -/
noncomputable abbrev φ₀ : F →+* ℂ := (embed F).comp (algebraMap F F̄)

variable (F) in
/-- The complex base point. -/
noncomputable abbrev s₀ : (Sp F).pt ℂ := Sp.pt (φ₀ F)

/-- The complex points of `A` (over `s₀`). -/
abbrev CPt : Type := (model A).pt (s₀ F)

variable {A} {σ : Type} {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}

/-- The underlying point of `A` of a complex point. -/
noncomputable def pv (x : CPt A) : A.sch.left.pt ℂ := x.val

theorem pv_property (x : CPt A) : A.sch.hom.pt (pv x) = s₀ F := x.property

theorem pv_injective : Function.Injective (pv (A := A)) := fun _ _ h => AGp.pt.ext h

/-- A complex point from a point of `A` over `s₀`. -/
noncomputable def ofPv (z : A.sch.left.pt ℂ) (hz : A.sch.hom.pt z = s₀ F) : CPt A :=
  (model A).mkPt z hz

theorem pv_ofPv (z : A.sch.left.pt ℂ) (hz : A.sch.hom.pt z = s₀ F) : pv (ofPv z hz) = z := rfl

omit [FiniteDimensional ℚ F] in
theorem coords_ne_zero (hs : L.Generates s) {K : Type} [Field K] (x : A.sch.left.pt K) :
    (fun i => x.eval (s i)) ≠ 0 := by
  obtain ⟨i, hi⟩ := hs.exists_isUnit x.support
  refine Function.ne_iff.mpr ⟨i, ?_⟩
  rw [Scheme.pt.eval_def]
  exact (hi.map x.evalOs).ne_zero

/-- The embedding of the complex points into `ℙ^σ(ℂ)`. -/
noncomputable def embedPt (hs : L.Generates s) (x : CPt A) : PS σ :=
  PS.mk (fun i => (pv x).eval (s i)) (coords_ne_zero hs (pv x))

omit [FiniteDimensional ℚ F] in
theorem pt_eq_of_lift (hs : L.Generates s)
    (hi : IsClosedImmersion (prod.lift A.sch.hom hs.hom)) {K : Type} [CommRing K]
    {z w : A.sch.left.pt K} (h₁ : A.sch.hom.pt z = A.sch.hom.pt w)
    (h₂ : hs.hom.pt z = hs.hom.pt w) : z = w := by
  have e' : (prod.lift A.sch.hom hs.hom).pt z = (prod.lift A.sch.hom hs.hom).pt w := by
    refine Scheme.pt.ext (prod.hom_ext ?_ ?_)
    · rw [Scheme.pt.hom_pt, Scheme.pt.hom_pt, Category.assoc, Category.assoc, prod.lift_fst]
      exact congrArg Scheme.pt.hom h₁
    · rw [Scheme.pt.hom_pt, Scheme.pt.hom_pt, Category.assoc, Category.assoc, prod.lift_snd]
      exact congrArg Scheme.pt.hom h₂
  exact Scheme.Hom.pt_injective _ e'

theorem embedPt_injective (hs : L.Generates s)
    (hi : IsClosedImmersion (prod.lift A.sch.hom hs.hom)) :
    Function.Injective (embedPt hs) := by
  intro x y h
  obtain ⟨a, ha⟩ := (PS.mk_eq_mk_iff _ _).mp h
  have hx := hs.hasCoords.rep (pv x)
  have hy : PSpace.Rep (hs.hom.pt (pv y)) (fun i => (pv x).eval (s i)) :=
    ha ▸ (hs.hasCoords.rep (pv y)).unit_smul a
  have e : hs.hom.pt (pv x) = hs.hom.pt (pv y) := hx.unique hy
  exact pv_injective (pt_eq_of_lift hs hi ((pv_property x).trans (pv_property y).symm) e)

theorem eval_embedPt_rep (hs : L.Generates s) {P : MvPolynomial σ ℂ} {n : ℕ}
    (hP : P.IsHomogeneous n) (x : CPt A) :
    eval (embedPt hs x).rep P = 0 ↔ eval (fun i => (pv x).eval (s i)) P = 0 :=
  PS.eval_rep_eq_zero_iff hP rfl

/-- The equations of the image, over `ℂ`. -/
noncomputable def eqns (hs : L.Generates s) : Set (MvPolynomial σ ℂ) :=
  MvPolynomial.map (φ₀ F) '' PSpace.polys (prod.lift A.sch.hom hs.hom)

theorem eqns_homogeneous (hs : L.Generates s) : ∀ q ∈ eqns hs, ∃ n, q.IsHomogeneous n := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨n, hn⟩ := hq.1
  exact ⟨n, hn.map _⟩

theorem range_embedPt [Finite σ] (hs : L.Generates s)
    (hi : IsClosedImmersion (prod.lift A.sch.hom hs.hom)) :
    Set.range (embedPt hs) = PS.zeroLocus (eqns hs) := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨n, hn⟩ := hq.1
    rw [eval_embedPt_rep hs (hn.map _), MvPolynomial.eval_map]
    have := (PSpace.Rep.exists_lift_iff A.sch.hom hs.hom (s₀ F)
      (hs.hasCoords.rep (pv x))).mp ⟨pv x, pv_property x, rfl⟩ q hq
    rwa [Sp.toRingHom_pt] at this
  · intro hw
    have hv := PS.rep_ne_zero w
    obtain ⟨i, hi'⟩ := Function.ne_iff.mp hv
    have hu : PSpace.Unimod w.rep := PSpace.unimod_of_isUnit (isUnit_iff_ne_zero.mpr hi')
    obtain ⟨z, hz, hzy⟩ := (PSpace.Rep.exists_lift_iff A.sch.hom hs.hom (s₀ F)
      (PSpace.rep_ofVec _ hu)).mpr fun q hq => by
        rw [Sp.toRingHom_pt, coe_eval₂Hom, ← MvPolynomial.eval_map]
        exact hw _ ⟨q, hq, rfl⟩
    refine ⟨ofPv z hz, ?_⟩
    have hz' := hs.hasCoords.rep z
    rw [hzy] at hz'
    obtain ⟨a, ha⟩ := (PSpace.rep_ofVec _ hu).exists_unit_smul hz'
    change PS.mk _ _ = w
    rw [← PS.mk_rep w]
    exact (PS.mk_eq_mk_iff _ _).mpr ⟨a, ha⟩

theorem isClosed_range_embedPt [Finite σ] (hs : L.Generates s)
    (hi : IsClosedImmersion (prod.lift A.sch.hom hs.hom)) :
    IsClosed (Set.range (embedPt hs)) := by
  rw [range_embedPt hs hi]
  exact PS.isClosed_zeroLocus (eqns_homogeneous hs)

theorem isIrreducible_range_embedPt (hs : L.Generates s) :
    IsIrreducible (Set.range (embedPt hs)) := by
  refine ⟨Set.range_nonempty_iff_nonempty.mpr ⟨0⟩, ps_isPreirreducible ?_⟩
  rintro P Q m n hP hQ ⟨_, ⟨x, rfl⟩, hx⟩ ⟨_, ⟨y, rfl⟩, hy⟩
  rw [Ne, eval_embedPt_rep hs hP] at hx
  rw [Ne, eval_embedPt_rep hs hQ] at hy
  obtain ⟨z, hzP, hzQ⟩ := exists_eval_ne_zero_and (sft A) (φ₀ F) hs hP hQ ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨embedPt hs (ofPv z.val z.property), ⟨_, rfl⟩, ?_, ?_⟩
  · rw [Ne, eval_embedPt_rep hs hP]
    exact hzP
  · rw [Ne, eval_embedPt_rep hs hQ]
    exact hzQ

/-- Hilbert basis: finitely many of the equations cut out the same locus. -/
theorem exists_finset_eqns [Finite σ] (hs : L.Generates s) :
    ∃ T : Finset (MvPolynomial σ ℂ), (T : Set _) ⊆ eqns hs ∧
      PS.zeroLocus (T : Set _) = PS.zeroLocus (eqns hs) := by
  classical
  obtain ⟨_, ⟨T, hT, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    {I | ∃ T : Finset (MvPolynomial σ ℂ), (T : Set _) ⊆ eqns hs ∧ I = Ideal.span T}
    ⟨_, ∅, by simp, rfl⟩
  refine ⟨T, hT, le_antisymm (fun x hx q hq => ?_) fun x hx q hq => hx q (hT hq)⟩
  have hspan : q ∈ Ideal.span (T : Set (MvPolynomial σ ℂ)) := by
    by_contra hn
    refine hmax _ ⟨insert q T, by simpa [Set.insert_subset_iff] using ⟨hq, hT⟩, rfl⟩
      (lt_of_le_of_ne (Ideal.span_mono (by simp [Set.subset_insert])) fun he => hn ?_)
    rw [he]
    exact Ideal.subset_span (by simp)
  have : Ideal.span (T : Set (MvPolynomial σ ℂ)) ≤ RingHom.ker (eval x.rep) :=
    Ideal.span_le.mpr fun r hr => hx r hr
  exact this hspan

end SectionConjecture.Masser.Bridge
