import SectionConjecture.Ported.TauCeti.Euler.Discrete
import SectionConjecture.Standard.ClassFormation.ScalarZero
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Unit
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Coinduced

/-! # The finite-level comparison for cup product with a class of degree two -/

noncomputable section

namespace SectionConjecture.Standard.FiniteComparison

open CategoryTheory CategoryTheory.Limits TopRep

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]

local notation "U" => forget₂ (TopModuleCat k) (ModuleCat k)

private abbrev continuousMap {X Y : TopRep.{u} k G} (f : X ⟶ Y) :
    homogeneousCochains X ⟶ homogeneousCochains Y :=
  _root_.ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) f

private abbrev contFunctor (k G : Type u) [CommRing k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    TopRep.{u} k G ⥤ CochainComplex (ModuleCat.{u} k) ℕ :=
  TauCeti.ContinuousCohomology.continuousCochainsFunctor k G ⋙
    (forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex (ComplexShape.up ℕ)

local notation "Φ" => contFunctor k G

section Cup

open TauCeti
open TauCeti.ContinuousCohomology (degreeZeroClass degreeZeroCocycle)

variable [DiscreteTopology k]

private def forgottenCohomologyIso (X : TopRep.{u} k G) (n : ℕ) :
    ((Φ).obj X).homology n ≅ (U).obj (continuousCohomology n X) :=
  ((homogeneousCochains X).sc n).mapHomologyIso U

omit [DiscreteTopology G] [DiscreteTopology k] in
private theorem forgottenCohomologyIso_class (X : TopRep.{u} k G) (n : ℕ)
    (z : _root_.ContinuousCohomology.cocycles X n) (hz) :
    (forgottenCohomologyIso X n).hom (((Φ).obj X).homologyπ n
      (((Φ).obj X).cyclesMk ((homogeneousCochains X).iCycles n z) (n + 1) (by simp) hz)) =
      _root_.ContinuousCohomology.π X n z := by
  let K := homogeneousCochains X
  have heq : ((Φ).obj X).cyclesMk (K.iCycles n z) (n + 1) (by simp) hz =
      ((K.sc n).mapCyclesIso U).inv z :=
    (ModuleCat.mono_iff_injective (((Φ).obj X).iCycles n)).1 inferInstance <|
      (((Φ).obj X).i_cyclesMk _ _ _ _).trans (ConcreteCategory.congr_hom
        ((K.sc n).mapCyclesIso_inv_comp_iCycles U) z).symm
  rw [heq]
  exact (ConcreteCategory.congr_hom ((K.sc n).homologyπ_comp_mapHomologyIso_hom U)
    (((K.sc n).mapCyclesIso U).inv z)).trans <|
      congrArg ((U).map (K.sc n).homologyπ).hom (Iso.inv_hom_id_apply ((K.sc n).mapCyclesIso U) z)

variable {S : ShortComplex (TopRep.{u} k G)}

/-- Connecting map on the underlying modules of continuous cohomology. -/
private def connecting (hS : (S.map (Φ)).ShortExact) (n : ℕ) :
    continuousCohomology n S.X₃ →ₗ[k] continuousCohomology (n + 1) S.X₁ :=
  ((forgottenCohomologyIso S.X₃ n).inv ≫ hS.δ n (n + 1) rfl ≫
    (forgottenCohomologyIso S.X₁ (n + 1)).hom).hom

omit [DiscreteTopology G] [DiscreteTopology k] in
private theorem connecting_class (hS : (S.map (Φ)).ShortExact) (n : ℕ)
    (z₃ : _root_.ContinuousCohomology.cocycles S.X₃ n) (y : (homogeneousCochains S.X₂).X n)
    (hy : (continuousMap S.g).f n y = (homogeneousCochains S.X₃).iCycles n z₃)
    (z₁ : _root_.ContinuousCohomology.cocycles S.X₁ (n + 1))
    (hz₁ : (continuousMap S.f).f (n + 1) ((homogeneousCochains S.X₁).iCycles (n + 1) z₁) =
      (homogeneousCochains S.X₂).d n (n + 1) y) :
    connecting hS n (_root_.ContinuousCohomology.π S.X₃ n z₃) =
      _root_.ContinuousCohomology.π S.X₁ (n + 1) z₁ := by
  have hz₃ : (homogeneousCochains S.X₃).d n (n + 1)
      ((homogeneousCochains S.X₃).iCycles n z₃) = 0 :=
    ConcreteCategory.congr_hom ((homogeneousCochains S.X₃).iCycles_d n (n + 1)) z₃
  have hδ := hS.δ_apply n (n + 1) rfl _ hz₃ y hy _ hz₁ (n + 2) (by simp)
  have hc := forgottenCohomologyIso_class S.X₃ n z₃ hz₃
  have ha := forgottenCohomologyIso_class S.X₁ (n + 1) z₁
    (hS.d_eq_zero_of_f_eq_d_apply n (n + 1) y _ hz₁ (n + 2))
  change (forgottenCohomologyIso S.X₁ (n + 1)).hom
    (hS.δ n (n + 1) rfl ((forgottenCohomologyIso S.X₃ n).inv
      (_root_.ContinuousCohomology.π S.X₃ n z₃))) = _
  have hinv := (congrArg (fun q => (forgottenCohomologyIso S.X₃ n).inv q) hc.symm).trans
    (Iso.hom_inv_id_apply (forgottenCohomologyIso S.X₃ n) _)
  exact (congrArg (fun q => (forgottenCohomologyIso S.X₁ (n + 1)).hom (hS.δ n (n + 1) rfl q))
    hinv).trans ((congrArg (fun q => (forgottenCohomologyIso S.X₁ (n + 1)).hom q) hδ).trans ha)

omit [DiscreteTopology G] in
private theorem scalarCup_cochainsMap {X Y : TopRep.{u} k G} (f : X ⟶ Y)
    (m n : ℕ) (a : (homogeneousCochains
      (TopRep.of (ContRepresentation.trivial k G k))).X m)
    (b : (homogeneousCochains X).X n) :
    (continuousMap f).f (m + n) ((scalarPairing X).cupCochain m n a b) =
      (scalarPairing Y).cupCochain m n a ((continuousMap f).f n b) := by
  have h := (scalarPairing X).cupCochain_cochainsMap (scalarPairing Y)
    (ContinuousMonoidHom.id G) (𝟙 (TopRep.of (ContRepresentation.trivial k G k))) f f
    (fun r x => (map_smul f.hom r x)) m n a b
  rw [_root_.ContinuousCohomology.cochainsMap_id] at h
  exact h

omit [DiscreteTopology G] in
private theorem connecting_scalarCup (hS : (S.map (Φ)).ShortExact) (m n : ℕ)
    (a : continuousCohomology m (TopRep.of (ContRepresentation.trivial k G k)))
    (b : continuousCohomology n S.X₃) :
    connecting hS (m + n) ((scalarPairing S.X₃).cup m n a b) =
      (-1 : k) ^ m • (scalarPairing S.X₁).cup m (n + 1) a (connecting hS n b) := by
  let T := TopRep.of (ContRepresentation.trivial k G k)
  obtain ⟨a, rfl⟩ := (homogeneousCochains T).homologyπ_surjective m a
  obtain ⟨b, rfl⟩ := (homogeneousCochains S.X₃).homologyπ_surjective n b
  let M := S.map (Φ)
  have hM := (HomologicalComplex.shortExact_iff_degreewise_shortExact M).1 hS
  have hsurj := (ModuleCat.epi_iff_surjective (M.g.f n)).1 (hM n).epi_g
  obtain ⟨y, hy⟩ : ∃ y : (homogeneousCochains S.X₂).X n,
      M.g.f n y = (homogeneousCochains S.X₃).iCycles n b :=
    hsurj ((homogeneousCochains S.X₃).iCycles n b)
  have hy' : (continuousMap S.g).f n y = (homogeneousCochains S.X₃).iCycles n b := hy
  have hzero : (M.g.f (n + 1)) (M.X₂.d n (n + 1) y) = 0 := by
    have hd : M.X₃.d n (n + 1) (M.g.f n y) = 0 :=
      (congrArg (fun z => M.X₃.d n (n + 1) z) hy).trans
        (ConcreteCategory.congr_hom ((homogeneousCochains S.X₃).iCycles_d n (n + 1)) b)
    exact (ConcreteCategory.congr_hom (M.g.comm n (n + 1)) y).symm.trans hd
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hM (n+1)).exact
  obtain ⟨x, hx⟩ := (hex _).1 hzero
  have hx' : (continuousMap S.f).f (n + 1) x = (homogeneousCochains S.X₂).d n (n + 1) y := hx
  let c := (homogeneousCochains S.X₁).cyclesMkOfEq x (n + 2) (by simp)
    (hS.d_eq_zero_of_f_eq_d_apply n (n + 1) y x hx (n + 2))
  have hc : (homogeneousCochains S.X₁).iCycles (n + 1) c = x :=
    (homogeneousCochains S.X₁).iCycles_cyclesMkOfEq x _ _ _
  rw [connecting_class hS n b y hy' c (by rw [hc]; exact hx'),
    TopPairing.cup_π, TopPairing.cup_π]
  let a' : (homogeneousCochains (TopRep.of (ContRepresentation.trivial k G k))).X m :=
    (homogeneousCochains T).iCycles m a
  have ha : ((homogeneousCochains (TopRep.of (ContRepresentation.trivial k G k))).d m (m + 1)).hom a' = 0 :=
    ConcreteCategory.congr_hom ((homogeneousCochains T).iCycles_d m (m + 1)) a
  have hproj : (continuousMap S.g).f (m + n) ((scalarPairing S.X₂).cupCochain m n a' y) =
      (homogeneousCochains S.X₃).iCycles (m + n) ((scalarPairing S.X₃).cupCocycles m n a b) := by
    exact (scalarCup_cochainsMap S.g m n a' y).trans <|
      (congrArg ((scalarPairing S.X₃).cupCochain m n a') hy').trans
        ((scalarPairing S.X₃).iCycles_cupCocycles m n a b).symm
  have hincl : (continuousMap S.f).f (m + n + 1)
      ((homogeneousCochains S.X₁).iCycles (m + n + 1)
        ((-1 : k) ^ m • (scalarPairing S.X₁).cupCocycles m (n + 1) a c)) =
      (homogeneousCochains S.X₂).d (m + n) (m + n + 1) ((scalarPairing S.X₂).cupCochain m n a' y) := by
    have hleib := (scalarPairing S.X₂).cupCochain_leibniz m n a' y
    rw [ha, LinearMap.map_zero₂, map_zero, zero_add] at hleib
    rw [map_smul, map_smul]
    have hi := (scalarPairing S.X₁).iCycles_cupCocycles m (n + 1) a c
    have hg := congrArg (fun z => (continuousMap S.f).f (m + n + 1) z) hi
    have he := scalarCup_cochainsMap S.f m (n + 1) a'
      ((homogeneousCochains S.X₁).iCycles (n + 1) c)
    have hx'' := (congrArg (fun z => (continuousMap S.f).f (n + 1) z) hc).trans hx'
    exact (congrArg (fun z => (-1 : k) ^ m • z)
      (hg.trans (he.trans (congrArg ((scalarPairing S.X₂).cupCochain m (n + 1) a') hx'')))).trans
        hleib.symm
  rw [connecting_class hS _ _ _ hproj _ hincl, map_smul]
  rfl

end Cup

section Shift

open TauCeti
open TauCeti.ContinuousCohomology (coeffMap degreeZeroClass)

variable [DiscreteTopology k]

private def cohomologyIso (X : TopRep.{u} k G) (n : ℕ) :
    (U).obj (continuousCohomology n X) ≅ groupCohomology (underlyingRep X) n :=
  (forgottenCohomologyIso X n).symm ≪≫ HomologicalComplex.homologyMapIso (compareCochains X) n

omit [DiscreteTopology k] in
private theorem cohomologyIso_natural {X Y : TopRep.{u} k G} (f : X ⟶ Y) (n : ℕ) :
    (U).map (coeffMap f n) ≫ (cohomologyIso Y n).hom =
      (cohomologyIso X n).hom ≫ (groupCohomology.functor k G n).map (underlyingMap f) := by
  have h := congrArg (fun e => HomologicalComplex.homologyMap e n)
    (compareCochains_natural f)
  simp only [HomologicalComplex.homologyMap_comp] at h
  change (U).map (HomologicalComplex.homologyMap (continuousMap f) n) ≫
    ((((homogeneousCochains Y).sc n).mapHomologyIso U).inv ≫
      HomologicalComplex.homologyMap (compareCochains Y).hom n) =
    ((((homogeneousCochains X).sc n).mapHomologyIso U).inv ≫
      HomologicalComplex.homologyMap (compareCochains X).hom n) ≫
      (groupCohomology.functor k G n).map (underlyingMap f)
  have hn := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map (continuousMap f)) U
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ HomologicalComplex.homologyMap (compareCochains Y).hom n) hn).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm

omit [DiscreteTopology k] in
private theorem bijective_coeffMap_of_tate [Fintype G] {X Y : TopRep.{u} k G}
    (f : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (h : Function.Bijective ((tateCohomologyFunctor (m : ℤ)).map (underlyingMap f))) :
    Function.Bijective (coeffMap f m) := by
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let e := _root_.TateCohomology.isoGroupCohomology (R := k) (G := G) m
  have he := e.hom.naturality (underlyingMap f)
  have he' : (e.hom.app (underlyingRep Y)) ∘ ((tateCohomologyFunctor (m : ℤ)).map (underlyingMap f)) =
      ((groupCohomology.functor k G m).map (underlyingMap f)) ∘ (e.hom.app (underlyingRep X)) :=
    funext (ConcreteCategory.congr_hom he)
  have hb : Function.Bijective ((groupCohomology.functor k G m).map (underlyingMap f)) :=
    (Function.Bijective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso
      (e.hom.app (underlyingRep X)))).mp <|
      he' ▸ (ConcreteCategory.bijective_of_isIso (e.hom.app (underlyingRep Y))).comp h
  have hc' : (cohomologyIso Y m).hom ∘ (coeffMap f m) =
      ((groupCohomology.functor k G m).map (underlyingMap f)) ∘ (cohomologyIso X m).hom :=
    funext (ConcreteCategory.congr_hom (cohomologyIso_natural f m))
  exact (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso
    (cohomologyIso Y m).hom) _).1 <|
      hc' ▸ hb.comp (ConcreteCategory.bijective_of_isIso (cohomologyIso X m).hom)

private abbrev disc (A : Rep.{u} k G) : TopRep.{u} k G := discreteTopRep k G A

private def shiftSES (A : Rep.{u} k G) : ShortComplex (TopRep.{u} k G) :=
  (Rep.dimensionShiftUpSES A).map (discreteTopRepFunctor k G)

private theorem shiftSES_exact (A : Rep.{u} k G) :
    ((shiftSES A).map (Φ)).ShortExact := by
  let S := Rep.dimensionShiftUpSES A
  let D := discreteTopRepFunctor k G
  let e : (S.map D).map (Φ) ≅ S.map (groupCohomology.cochainsFunctor k G) :=
    ShortComplex.isoMk (compareCochains (disc S.X₁))
      (compareCochains (disc S.X₂)) (compareCochains (disc S.X₃))
      (by
        have h := compareCochains_natural (D.map S.f)
        rw [show underlyingMap (D.map S.f) = S.f from rfl] at h
        exact h.symm)
      (by
        have h := compareCochains_natural (D.map S.g)
        rw [show underlyingMap (D.map S.g) = S.g from rfl] at h
        exact h.symm)
  exact ShortComplex.shortExact_of_iso e.symm
    (groupCohomology.map_cochainsFunctor_shortExact (Rep.dimensionShiftUpSES_shortExact A))

private theorem shiftSES_middle_zero (A : Rep.{u} k G) (n : ℕ) :
    IsZero ((((shiftSES A).map (Φ)).X₂).homology (n + 1)) :=
  (groupCohomology.isZero_coindBot_succ (k := k) (G := G) A.V n).of_iso
    (HomologicalComplex.homologyMapIso
      (compareCochains (disc (Rep.coindBot k G A.V))) (n + 1))

private theorem bijective_connecting_shift (A : Rep.{u} k G) (m : ℕ) (hm : 0 < m) :
    Function.Bijective (connecting (shiftSES_exact A) m) := by
  let hS := shiftSES_exact A
  have : IsIso (hS.δ m (m + 1) rfl) := hS.isIso_δ m (m + 1) rfl
    (by simpa only [Nat.sub_add_cancel hm] using shiftSES_middle_zero A (m - 1))
    (shiftSES_middle_zero A m)
  exact ConcreteCategory.bijective_of_isIso
    ((forgottenCohomologyIso (shiftSES A).X₃ m).inv ≫ hS.δ m (m + 1) rfl ≫
      (forgottenCohomologyIso (shiftSES A).X₁ (m + 1)).hom)

private abbrev triv : TopRep.{u} k G := TopRep.of (ContRepresentation.trivial k G k)

private def shift (A : Rep.{u} k G) (n : ℕ) :
    (continuousCohomology n (discreteTopRep.{u,u,u} k G (Rep.dimensionShiftUp A))).toModuleCat →ₗ[k]
      (continuousCohomology (n + 1) (discreteTopRep.{u,u,u} k G A)).toModuleCat :=
  connecting (S := shiftSES A) (shiftSES_exact A) n

private abbrev scalarCup (Y : TopRep.{u} k G) (m n : ℕ) :=
  TauCeti.TopPairing.cup.{u,u,u} (scalarPairing Y) m n

private theorem shift_scalarCup (A : Rep.{u} k G) (m n : ℕ)
    (a : continuousCohomology m (TopRep.of (ContRepresentation.trivial k G k)))
    (b : continuousCohomology n (discreteTopRep.{u,u,u} k G (Rep.dimensionShiftUp A))) :
    shift A (m + n) (scalarCup (discreteTopRep.{u,u,u} k G (Rep.dimensionShiftUp A)) m n a b) =
      (-1 : k) ^ m • scalarCup (discreteTopRep.{u,u,u} k G A) m (n + 1) a (shift A n b) :=
  connecting_scalarCup (shiftSES_exact A) m n a b

private theorem shift_bijective (A : Rep.{u} k G) (n : ℕ) (hn : 0 < n) :
    Function.Bijective (shift A n) :=
  bijective_connecting_shift A n hn

set_option maxHeartbeats 400000 in
/-- A bijective Tate cup in positive bidegree `(m, 2)` yields a continuous cup isomorphism
on a finite discrete group by shifting the right coefficient twice. -/
theorem exists_bijective_scalarCup_two_of_rep [Fintype G] (A : Rep.{u} k G) (m : ℕ) (hm : 0 < m)
    (t : tateCohomology A 2)
    (hTate : Function.Bijective (fun x : tateCohomology (Rep.trivial k G k) (m : ℤ) =>
      TauCeti.TateCohomology.cup (Rep.trivial k G k) A (m : ℤ) 2 ((m : ℤ) + 2) rfl x t)) :
    ∃ b : continuousCohomology 2 (discreteTopRep k G A),
      Function.Bijective (fun x : continuousCohomology m
        (TopRep.of (ContRepresentation.trivial k G k)) =>
        TauCeti.TopPairing.cup.{u,u,u} (scalarPairing (discreteTopRep k G A)) m 2 x b) := by
  obtain ⟨a, f, hf, hb⟩ := exists_invariant_shift_map_bijective A (m : ℤ) t hTate
  let B : Rep.{u} k G := Rep.dimensionShiftUp A
  let C : Rep.{u} k G := Rep.dimensionShiftUp B
  let j : (triv : TopRep k G) ⟶ disc C :=
    { hom' := {
        toContinuousLinearMap := { toLinearMap := f.hom.toLinearMap
                                   cont := continuous_of_discreteTopology }
        isIntertwining' := fun g => ContinuousLinearMap.ext fun r => Rep.hom_comm_apply f g r } }
  have hj : ∀ r : k, j.hom r = r • a.val := hf
  have hju : underlyingMap j = f := rfl
  have hjb : Function.Bijective (coeffMap j m) :=
    bijective_coeffMap_of_tate j m hm (by rw [hju]; exact hb)
  let a₀ : continuousCohomology 0 (disc C) :=
    degreeZeroClass (G := G) (disc C) a.val (fun g => a.property g)
  let b₁ := shift B 0 a₀
  let b₂ := shift A 1 b₁
  refine ⟨b₂, ?_⟩
  have heq : ∀ x : continuousCohomology m (triv : TopRep k G),
      scalarCup (disc A) m 2 x b₂ =
        shift A (m + 1) (shift B m (coeffMap j m x)) := by
    intro x
    have h₀ := scalarCup_degreeZero j a.val (fun g => a.property g) hj m x
    have h₁ : shift B m (scalarCup (disc C) m 0 x a₀) =
        (-1 : k) ^ m • scalarCup (disc B) m 1 x b₁ :=
      shift_scalarCup B m 0 x a₀
    have h₂ : shift A (m + 1) (scalarCup (disc B) m 1 x b₁) =
        (-1 : k) ^ m • scalarCup (disc A) m 2 x b₂ :=
      shift_scalarCup A m 1 x b₁
    change scalarCup (disc C) m 0 x a₀ = _ at h₀
    have h₃ := congrArg (shift A (m + 1)) ((congrArg (shift B m) h₀.symm).trans h₁)
    have h₄ := (shift A (m + 1)).map_smul ((-1 : k) ^ m) (scalarCup (disc B) m 1 x b₁)
    have h₅ := h₃.trans (h₄.trans (congrArg (fun z => (-1 : k) ^ m • z) h₂))
    have hs : (-1 : k) ^ m * (-1 : k) ^ m = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    simpa only [smul_smul, hs, one_smul] using h₅.symm
  change Function.Bijective (fun x => scalarCup (disc A) m 2 x b₂)
  rw [funext heq]
  exact (shift_bijective A (m + 1) (Nat.succ_pos _)).comp
    ((shift_bijective B m hm).comp hjb)

/-- For a discrete coefficient representation on a finite group, a bijective degree-two Tate
cup product implies the existence of a bijective continuous scalar cup product. -/
theorem exists_bijective_scalarCup_two [Fintype G] (Y : TopRep.{u} k G) [DiscreteTopology Y.V]
    (m : ℕ) (hm : 0 < m) (t : tateCohomology (underlyingRep Y) 2)
    (hTate : Function.Bijective (fun x : tateCohomology (Rep.trivial k G k) (m : ℤ) =>
      TauCeti.TateCohomology.cup (Rep.trivial k G k) (underlyingRep Y)
        (m : ℤ) 2 ((m : ℤ) + 2) rfl x t)) :
    ∃ b : continuousCohomology 2 Y,
      Function.Bijective (fun x : continuousCohomology m
        (TopRep.of (ContRepresentation.trivial k G k)) =>
        TauCeti.TopPairing.cup.{u,u,u} (scalarPairing Y) m 2 x b) := by
  obtain ⟨b, hb⟩ := exists_bijective_scalarCup_two_of_rep (underlyingRep Y) m hm t hTate
  exact ⟨coeffMap (discretePresentation Y).hom 2 b,
    scalarCup_bijective_of_iso (discretePresentation Y) m 2 b hb⟩

end Shift

end SectionConjecture.Standard.FiniteComparison
