import SectionConjecture.Phase2.AllHigh.ReducedImage
import SectionConjecture.Phase2.AllHigh.TangentImage
import OAI.NumberTheory.Transcendence.Geo.An.ParamSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-! # Smoothness at points with the expected tangent dimension -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Function IsLocalRing SAV TopologicalSpace
open OAI.AlgebraicGeometry.Stratification.Basic
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

open AV

private theorem embeddingDim_le_tangent_finrank {R T : Type} [CommRing R] [CommRing T]
    [IsLocalRing T] [IsNoetherianRing T] (f : R →+* T) (p : T →+* ℂ) [IsLocalHom p]
    (hf : f.EssFiniteType) (hs : ((residue T).comp f).FormallySmooth) :
    embeddingDim T ≤ Module.finrank ℂ (f.Tangent p) := by
  classical
  let b : Module.Basis (Fin (embeddingDim T)) (ResidueField T) (CotangentSpace T) :=
    Module.finBasis (ResidueField T) (CotangentSpace T)
  choose x hx using fun i => (maximalIdeal T).toCotangent_surjective (b i)
  have heval (w : Fin (embeddingDim T) → ℂ) : ∃ v : f.Tangent p, ∀ i, v (x i) = w i := by
    let q := ResidueField.lift p
    have hp : p = q.comp (residue T) := by ext; simp [q]
    rw [hp]
    choose v hv using fun i => RingHom.Tangent.exists_of_jetDual f hs (b.coord i)
    refine ⟨∑ i, w i • RingHom.Tangent.map q (v i), fun j => ?_⟩
    have hval (i : Fin (embeddingDim T)) : v i (x j).val = (b.coord i) (b j) :=
      (hv i (x j)).trans (congrArg (b.coord i) (hx j))
    simp only [RingHom.Tangent.sum_apply, RingHom.Tangent.smul_apply, RingHom.Tangent.map_apply]
    calc
      _ = ∑ i, w i * q ((b.coord i) (b j)) := Finset.sum_congr rfl fun i _ =>
        congrArg (fun c => w i * q c) (hval i)
      _ = w j := by
        simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, apply_ite q]
  let L := RingHom.Tangent.evalPi f p (fun i : Fin (embeddingDim T) => (x i).val)
  have hL : Surjective L := by
    intro w
    obtain ⟨v, h⟩ := heval w
    exact ⟨v, funext h⟩
  have : Module.Finite ℂ (f.Tangent p) := RingHom.Tangent.finite hf p
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_surjective hL

/-- The expected tangent dimension at a complex point of an irreducible closed subset
implies that its reduced structure is smooth there. This is the smoothness criterion
for the constant-rank step of §3, `lem:ax-product`, of *The Abelian Zilber–Pink
Conjecture* (24 September 2026). -/
theorem smoothAt_of_isSmoothPoint {A : AbVar ℂ} (D : Closeds A.sch.left)
    (hDi : IsIrreducible (D : Set A.sch.left)) (w : A.Point ℂ)
    (hw : IsSmoothPoint (D : Set A.sch.left) w) (a : (reducedClosedSubscheme D).pt ℂ)
    (ha : (reducedClosedSubschemeι D).pt a = schemePt w) :
    (reducedClosedStructureMap A.sch.hom D).SmoothAt a.support := by
  let X := reducedClosedSubscheme D
  let π := reducedClosedStructureMap A.sch.hom D
  let i := reducedClosedSubschemeι D
  change π.SmoothAt a.support
  have : LocallyOfFiniteType π := reducedClosedStructureMap_locallyOfFiniteType _ _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherianRing (X.Os a.support) :=
    inferInstanceAs (IsNoetherianRing (X.presheaf.stalk a.support))
  obtain ⟨e, _⟩ := exists_reducedClosedHomeomorph D
  have : IrreducibleSpace (D : Set A.sch.left) := Subtype.irreducibleSpace hDi
  have : IrreducibleSpace X := e.irreducibleSpace_iff.mpr inferInstance
  have hpt : i a.support = image w := by
    change (reducedClosedSubschemeι D) a.support = _
    rw [← Scheme.pt.support_pt, ha]
    exact congrArg (Additive.toMul w).left (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
  have hclosed : IsClosed ({a.support} : Set X) := by
    have hi : Function.Injective i := i.isClosedEmbedding.injective
    have hpre : i ⁻¹' ({image w} : Set A.sch.left) = {a.support} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hpt, hi.eq_iff]
    rw [← hpre]
    exact (isClosed_image w).preimage i.continuous
  have hzero : Order.height a.support = 0 := by
    refine Order.height_eq_zero.mpr ?_
    intro z hz
    have hsp : a.support ⤳ z := hz
    exact le_of_eq (Set.mem_singleton_iff.mp
      (hsp.mem_closed hclosed (Set.mem_singleton a.support))).symm
  have hh : ((maximalIdeal (X.Os a.support)).height : WithBot ℕ∞) =
      topologicalKrullDim (D : Set A.sch.left) := by
    rw [Scheme.height_maximalIdeal_os]
    have hd := (π.height_add_coheight_of_irreducible a.support).trans
      (e.isHomeomorph.topologicalKrullDim_eq e)
    simpa only [hzero, zero_add] using hd
  obtain ⟨q, _⟩ := exists_tangentSpaceAt_equiv_reduced D w a ha
  have ht : (Module.finrank ℂ (π.Tangent a) : WithBot ℕ∞) =
      topologicalKrullDim (D : Set A.sch.left) := by
    change (Module.finrank ℂ ((reducedClosedStructureMap A.sch.hom D).Tangent a) :
      WithBot ℕ∞) = _
    rw [q.finrank_eq]
    exact hw.2
  have ht' : (Module.finrank ℂ (π.Tangent a) : ℕ∞) =
      (maximalIdeal (X.Os a.support)).height := by
    exact_mod_cast ht.trans hh.symm
  have hfs : ((residue (X.Os a.support)).comp (π.mapOs a.support)).FormallySmooth := by
    apply RingHom.FormallySmooth.of_comp (Sp.formallyEtale_ptOs (π a.support)).formallyUnramified
    rw [RingHom.comp_assoc, ← Sp.toRingHom_pt_ptOs, π.res_comp_affine]
    exact .of_perfectField (π.fpAt _).essFiniteType_res
  have hle := embeddingDim_le_tangent_finrank (π.mapOs a.support) a.evalOs
    (π.fpAt _).essFiniteType hfs
  apply Scheme.Hom.smoothAt_iff_regular.mpr
  refine (regular_iff _).mpr ((height_le_embeddingDim _).antisymm ?_)
  rw [← ht']
  exact_mod_cast hle

end SectionConjecture.Phase2.AllHigh
