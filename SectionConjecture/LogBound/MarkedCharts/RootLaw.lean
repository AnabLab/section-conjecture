import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.InertiaCriterion
import OAI.NumberTheory.Transcendence.Geo.An.InvariantCover
import OAI.NumberTheory.Transcendence.Curves.Taylor.Lift
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFibers
import Mathlib.Data.Finsupp.Encodable

/-!
# The root extension law of openai/math

openai/math proves its height principle for marked Puiseux series
(`PuiseuxBounds.Principle.of_prerequisites`) from the class
`Puiseux.RootLaw`, which collects the algebraic facts about a chart `D`
of the affine line over a smooth `ℚ`-algebra: regularity, generic complex
points, Abhyankar's lemma for inertia along `w = 0`, and healing of the
normalization across `w = 0`. We prove it here.

Five fields are proved in openai/math (`Puiseux/InertiaCriterion.lean`).
The other four follow from:
* Hensel uniqueness for formally unramified algebras over `ℂ⟦X⟧`
  (`Curves.Taylor.ext`): formal solutions over an arc that extends across
  the puncture are power series in `X^n`, hence fixed by the turn
  `X ↦ e^{2πi/n} X` (`rescale_sol`);
* the transitive action of the group on formal solutions of a torsor
  (`exists_pushSol`), so that the turn acts through an element of the
  group;
* lying over for the integral closure, and faithfulness of a torsor
  pulled back to the punctured chart.

This is used for the frame functions of §20.1 (`trmark.tex` §mark5).
-/

namespace SectionConjecture.LogBound.MarkedCharts

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems Puiseux PeriodSystems.FilteredComparison

variable {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]

/-- A torsor pulled back to the punctured chart is faithful. -/
theorem pull_injective (D : Tab A) {B : Type} [CommRing B] (f : B →+* D.L)
    {G : Type} [Group G] (F : Torsor B G) :
    Function.Injective (algebraMap D.L (D.Pull f F)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have : IsReduced D.L := isReduced_of_smooth ℚ D.L
  apply IsNilpotent.eq_zero
  change a ∈ (⊥ : Ideal D.L).radical
  rw [← Ideal.sInf_minimalPrimes]
  refine Ideal.mem_sInf.mpr fun p hp => ?_
  have : p.IsPrime := hp.1.1
  obtain ⟨σ, hw⟩ := exists_wide (algebraMap ℚ ℂ)
  obtain ⟨y, hy⟩ := hw.exists_ker (A := D.L) p
  obtain ⟨s⟩ := F.nonempty (y.toRingHom.comp f)
  let u := (D.pullSol f F y.toRingHom).symm s
  rw [← hy, RingHom.mem_ker]
  have h := congrArg u.toRingHom ha
  rw [map_zero, u.commutes'] at h
  exact h

/-- The normalization of a torsor across the puncture has points over every
complex point of the chart (lying over). -/
theorem cap_torsor_sol (D : Tab A) {B : Type} [CommRing B] (f : B →+* D.L)
    {G : Type} [Group G] [Finite G] (F : Torsor B G) (x : D.R →+* ℂ) :
    Nonempty (Sol x (D.Cap f F)) := by
  have hinj : Function.Injective (algebraMap D.R (D.Cap f F)) := by
    intro a b hab
    apply D.injective
    apply pull_injective D f F
    exact congrArg Subtype.val hab
  obtain ⟨y, hy⟩ := lift_algClosed_of_integral (f := algebraMap D.R (D.Cap f F))
    (fun c => Algebra.IsIntegral.isIntegral c) x
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  exact ⟨⟨y, fun r => by rw [← hy]; rfl⟩⟩

omit [Algebra ℚ A] [Algebra.Smooth ℚ A] in
/-- Turning the parameter of the arc `w ↦ X^n` once around fixes the arc. -/
theorem rescale_jet (D : Tab A) (x : A →+* ℂ) (n : ℕ+) :
    (PowerSeries.rescale ((qUnit ((((1 : ℕ+) : ℕ) : ℂ) / ((n : ℕ) : ℂ)) : ℂˣ) : ℂ)).comp
      (D.jet x n) = D.jet x n := by
  refine D.extR (fun a => ?_) ?_
  · rw [RingHom.comp_apply, Tab.jet_base]
    ext k
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with hk
    · rw [hk, pow_zero, one_mul]
    · rw [mul_zero]
  · have h : (qUnit ((((1 : ℕ+) : ℕ) : ℂ) / ((n : ℕ) : ℂ)) : ℂ) ^ (n : ℕ) = 1 := by
      change q _ ^ _ = 1
      rw [PNat.one_coe, Nat.cast_one, q_div_pow, q_one]
    rw [RingHom.comp_apply, Tab.jet_w, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow, h,
      map_one, one_mul]

omit [Algebra ℚ A] [Algebra.Smooth ℚ A] in
/-- Formal solutions of an integral, formally unramified algebra over a
map defined across the puncture are fixed by turning the parameter once
around: they are power series in `X^n` (Hensel uniqueness). -/
theorem rescale_sol (D : Tab A) {B : Type} [CommRing B] (φ : B →+* D.R)
    (C : Type) [CommRing C] [Algebra B C] [Algebra.IsIntegral B C]
    [Algebra.FormallyUnramified B C] (x : A →+* ℂ) (n : ℕ+)
    (u : Sol ((D.mer x n).comp ((algebraMap D.R D.L).comp φ)) C) (c : C) :
    LaurentSeries.rescale (qUnit ((((1 : ℕ+) : ℕ) : ℂ) / ((n : ℕ) : ℂ))) (u c) = u c := by
  set ζ := qUnit ((((1 : ℕ+) : ℕ) : ℂ) / ((n : ℕ) : ℂ))
  have inj := IsFractionRing.injective (PowerSeries ℂ) (LaurentSeries ℂ)
  have hR (b : B) : u (algebraMap B C b) =
      algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (D.jet x n (φ b)) := by
    rw [u.commutes, RingHom.comp_apply, RingHom.comp_apply, Tab.mer_R]
  have hint (c : C) : IsIntegral (PowerSeries ℂ) (u c) :=
    IsIntegral.map_of_comp_eq ((D.jet x n).comp φ) u.toRingHom
      (RingHom.ext fun b => (hR b).symm) (Algebra.IsIntegral.isIntegral c)
  choose g hg using fun c => IsIntegrallyClosed.isIntegral_iff.mp (hint c)
  let G : C →+* PowerSeries ℂ :=
    { toFun := g
      map_one' := inj (by rw [hg, map_one, map_one])
      map_mul' := fun a b => inj (by rw [map_mul, hg, hg, hg, map_mul])
      map_zero' := inj (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [map_add, hg, hg, hg, map_add]) }
  have hG (b : B) : G (algebraMap B C b) = D.jet x n (φ b) := inj (by
    change algebraMap _ _ (g _) = _
    rw [hg, hR])
  have key : (PowerSeries.rescale (ζ : ℂ)).comp G = G := by
    refine Curves.Taylor.ext B (fun b => ?_) (fun a => ?_)
    · rw [RingHom.comp_apply, hG]
      exact RingHom.congr_fun (rescale_jet D x n) (φ b)
    · rw [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
        one_mul]
  rw [← hg c, LaurentSeries.coe_algebraMap, LaurentSeries.rescale_coe]
  exact congrArg _ (RingHom.congr_fun key c)

omit [Algebra ℚ A] [Algebra.Smooth ℚ A] in
/-- Across the puncture, formal solutions of a finite étale algebra are fixed by the turn. -/
theorem mildAt_smooth (D : Tab A) {B : Type} [CommRing B] (f : B →+* D.R)
    (F : Type) [CommRing F] [Algebra B F] [Module.Finite B F] [Algebra.Etale B F]
    (x : A →+* ℂ) : D.HasInertiaBoundAt ((algebraMap D.R D.L).comp f) F x 1 :=
  fun n u a => rescale_sol D f F x n u a

/-- If the map to the base is defined across the puncture, inertia is
trivial. -/
theorem mild_smooth (D : Tab A) {B : Type} [CommRing B] (f : B →+* D.R)
    (F : Type) [CommRing F] [Algebra B F] [Module.Finite B F] [Algebra.Etale B F] :
    D.Mild ((algebraMap D.R D.L).comp f) F 1 := fun p hp => by
  obtain ⟨x, hx⟩ := Tab.generic p hp
  exact ⟨x, hx, mildAt_smooth D f F x⟩

/-- After the inertia is killed generically, it is killed at every point:
the normalization is finite étale (`Tab.heal`), and formal solutions of a
finite étale algebra across the puncture are fixed by the turn. -/
theorem mild_every (D : Tab A) {B : Type} [CommRing B] (f : B →+* D.L)
    (F : Type) [CommRing F] [Algebra B F] [Module.Finite B F] [Algebra.Etale B F]
    (h : D.Mild f F 1) (x : A →+* ℂ) : D.HasInertiaBoundAt f F x 1 := by
  have hh := Tab.heal D f F h
  have := hh.etale
  intro n u a
  let u' := (D.pullSol f F (D.mer x n)).symm u
  have hu : u a = u' (D.inc f F a) := by
    rw [← D.pullSol_apply f F (D.mer x n) u', Equiv.apply_symm_apply]
  let v : Sol ((D.mer x n).comp ((algebraMap D.R D.L).comp (RingHom.id D.R))) (D.Cap f F) :=
    ⟨u'.toRingHom.comp (algebraMap (D.Cap f F) (D.Pull f F)),
      fun r => u'.commutes' (algebraMap D.R D.L r)⟩
  have hv (c : D.Cap f F) : v c = u' (algebraMap (D.Cap f F) (D.Pull f F) c) := rfl
  obtain ⟨⟨c, _, ⟨k, rfl⟩⟩, hc⟩ :=
    IsLocalization.surj (Submonoid.powers (algebraMap D.R (D.Cap f F) D.w)) (D.inc f F a)
  have hc' := congrArg u'.toRingHom hc
  simp only [map_mul] at hc'
  change u' (D.inc f F a) * v _ = v c at hc'
  have hw : v (algebraMap D.R (D.Cap f F) D.w ^ k) ≠ 0 := by
    rw [map_pow, v.commutes, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
    change (D.mer x n D.z) ^ k ≠ 0
    rw [Tab.mer_z]
    refine pow_ne_zero _ (pow_ne_zero _ ?_)
    rw [Ne, ← map_zero (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)),
      (IsFractionRing.injective (PowerSeries ℂ) (LaurentSeries ℂ)).eq_iff]
    exact PowerSeries.X_ne_zero
  rw [hu]
  refine mul_right_cancel₀ hw ?_
  have hW := rescale_sol D (RingHom.id D.R) (D.Cap f F) x n v (algebraMap D.R (D.Cap f F) D.w ^ k)
  have hC := rescale_sol D (RingHom.id D.R) (D.Cap f F) x n v c
  rw [← hW, ← map_mul, hc', hC, ← hc', hW]

/-- A finitely generated `ℚ`-algebra is countable. -/
theorem countable_of_finiteType (R : Type) [CommRing R] [Algebra ℚ R] [Algebra.FiniteType ℚ R] :
    Countable R := by
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹_›
  have : Countable (MvPolynomial (Fin n) ℚ) := AddMonoidAlgebra.coeffEquiv.injective.countable
  exact hg.countable

/-- Any two formal solutions of a torsor differ by an element of the group. -/
theorem exists_pushSol (D : Tab A) {B : Type} [CommRing B] (f : B →+* D.L)
    {G : Type} [Group G] (F : Torsor B G) (x : A →+* ℂ)
    (p r : formalFiber ((D.mer x 1).comp f) F) : ∃ g : G, F.pushSol g p = r := by
  have := countable_of_finiteType D.L
  let := f.toAlgebra
  let b : D.L →+* Series ℂ := (Series.send 1).comp (D.mer x 1)
  let e : Sol b (F.baseChange D.L) ≃ formalFiber ((D.mer x 1).comp f) F := Sol.tensorEquiv
  obtain ⟨g, hg, -⟩ := (F.baseChange D.L).unique_pushSol b (e.symm p) (e.symm r)
  refine ⟨g, ?_⟩
  have key : e ((F.baseChange D.L).pushSol g (e.symm p)) = F.pushSol g p := by
    have := Torsor.tensorEquiv_baseAct (T := F) (B := D.L) (x := b) g⁻¹ (e.symm p)
    change e _ = (e (e.symm p)).comp _ at this
    rw [e.apply_symm_apply] at this
    exact this
  rw [← key, hg, e.apply_symm_apply]

/-- For a torsor, any exponent killing the group kills the inertia. -/
theorem mild_torsor (D : Tab A) {B : Type} [CommRing B] (f : B →+* D.L)
    {G : Type} [Group G] [Finite G] (F : Torsor B G) (e : ℕ+)
    (h : ∀ g : G, g ^ (e : ℕ) = 1) : D.Mild f F e := fun p hp => by
  obtain ⟨x, hx⟩ := Tab.generic p hp
  refine ⟨x, hx, (D.mildAt_iff f F x e).mpr ?_⟩
  rw [← map_pow]
  refine Equiv.ext fun y => ?_
  obtain ⟨g, hg⟩ := exists_pushSol D f F x y (spin ((D.mer x 1).comp f) F wheel y)
  have comm (g : G) (r) (y) : spin ((D.mer x 1).comp f) F r (F.pushSol g y) =
      F.pushSol g (spin ((D.mer x 1).comp f) F r y) := Sol.ext fun _ => rfl
  have eq (n : ℕ) : F.pushSol (g ^ n) y = spin ((D.mer x 1).comp f) F (wheel ^ n) y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ', map_mul, Equiv.Perm.mul_apply, F.pushSol_mul, ← ih, comm, hg]
  rw [← eq, h, F.pushSol_one]
  rfl

/-- **The root extension law** of openai/math holds. Five fields are proved in
openai/math (`Puiseux/InertiaCriterion.lean`); the other four are proved above. -/
theorem rootLaw : Puiseux.RootLaw where
  regular D := Tab.regular D
  generic p hp := Tab.generic p hp
  exists_mild D _ _ f F _ _ _ _ := Tab.exists_mild D f F
  root D _ _ f F _ _ _ _ e h := (Tab.root_iff D f F e).mpr h
  heal D _ _ f F _ _ _ _ h := Tab.heal D f F h
  mild_every D _ _ f F _ _ _ _ h x := mild_every D f F h x
  mild_torsor D _ _ f _ _ _ F e h := mild_torsor D f F e h
  cap_torsor_sol D _ _ f _ _ _ F x := cap_torsor_sol D f F x
  mild_smooth D _ _ f F _ _ _ _ := mild_smooth D f F

end

end SectionConjecture.LogBound.MarkedCharts
