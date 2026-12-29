import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.Comparison
import OAI.NumberTheory.Transcendence.Lefschetz.CellProofs
import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-!
# Betti stiffness of the labelled central family

This is C2 step 16 of the plan on issue #2721 (point 1 of the central comparison, issue #3475).
Locally on the base, the central family is a quotient of a product `U × F` with compact fibre `F`
(the normalization with its labelled branch points), and the pairs of points that are identified
do not depend on the base coordinate. The points of such a quotient can be moved continuously to
nearby fibres, which is the hypothesis `Betti.CanMove` of the rigidity criterion in openai/math.

* `CentralStiff.exists_transport`: the transport between fibres descends to the quotient.
* `CentralStiff.canMove`: the resulting local movement of points.
* `stiff_of_normalization_products`: stiffness of the family, seen as a cell with one entry.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti IteratedPeriods.Etale

namespace CentralStiff

open Topology

variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]

/-- If `q : U × F → Y` is a continuous surjection over `U`, with `F` compact and `Y` Hausdorff,
whose identifications are independent of the base coordinate, then `q (b, x) ↦ q (b', x)` is a
well-defined map `Y × U → Y`, continuous in both variables. -/
theorem exists_transport {U Y : Type} [TopologicalSpace U] [TopologicalSpace Y] [T2Space Y]
    [CompactSpace F] (p : Y → U) (hp : Continuous p) (q : C(U × F, Y))
    (hq : Function.Surjective q) (hpq : ∀ b x, p (q (b, x)) = b)
    (hglue : ∀ (b b' : U) (x x' : F), q (b, x) = q (b, x') → q (b', x) = q (b', x')) :
    ∃ m : Y × U → Y, Continuous m ∧ ∀ b x b', m (q (b, x), b') = q (b', x) := by
  have hproper : IsProperMap q := by
    refine isProperMap_of_comp_of_t2 q.continuous hp ?_
    rw [show p ∘ q = Prod.fst from funext fun z ↦ hpq z.1 z.2]
    exact isProperMap_fst_of_compactSpace
  have hquot : IsQuotientMap (Prod.map q (id : U → U)) :=
    (hproper.universally_closed U).isQuotientMap (q.continuous.prodMap continuous_id)
      (hq.prodMap Function.surjective_id)
  let m : Y × U → Y := fun z ↦ q (z.2, (hq z.1).choose.2)
  have hm (b : U) (x : F) (b' : U) : m (q (b, x), b') = q (b', x) := by
    have h := (hq (q (b, x))).choose_spec
    have hb : (hq (q (b, x))).choose.1 = b :=
      (hpq _ _).symm.trans ((congrArg p h).trans (hpq b x))
    exact hglue b b' _ x ((congrArg q (Prod.ext hb.symm rfl :
      (b, (hq (q (b, x))).choose.2) = (hq (q (b, x))).choose)).trans h)
  refine ⟨m, hquot.continuous_iff.mpr ?_, hm⟩
  rw [show m ∘ Prod.map q id = fun z : (U × F) × U ↦ q (z.2, z.1.2) from
    funext fun z ↦ hm z.1.1 z.1.2 z.2]
  fun_prop

/-- A map that over an open set `U` is a quotient of a product with compact fibre, by
identifications independent of the base coordinate, allows points over `U` to be moved
continuously to nearby fibres. -/
theorem canMove [T2Space X] [CompactSpace F] {f : X → B} (hf : Continuous f)
    {U : Set B} (hU : IsOpen U) (q : C(↥U × F, {z : X // f z ∈ U}))
    (hq : Function.Surjective q) (hpq : ∀ (b : U) (x : F), f (q (b, x)).val = b.val)
    (hglue : ∀ (b b' : U) (x x' : F), q (b, x) = q (b, x') → q (b', x) = q (b', x'))
    {x : X} (hx : f x ∈ U) : CanMove f ∅ x := by
  classical
  obtain ⟨m, hmc, hm⟩ := exists_transport (fun z : {z : X // f z ∈ U} ↦ (⟨f z, z.2⟩ : U))
    (by fun_prop) q hq (fun b x ↦ Subtype.ext (hpq b x)) hglue
  let N : Set (X × B) := {p | f p.1 ∈ U ∧ p.2 ∈ U}
  let g : X × B → X := fun p ↦ if h : p ∈ N then (m (⟨p.1, h.1⟩, ⟨p.2, h.2⟩)).val else p.1
  have hg (p : X × B) (h : p ∈ N) : g p = (m (⟨p.1, h.1⟩, ⟨p.2, h.2⟩)).val := dite_eq_left h
  have hN : IsOpen N :=
    (hU.preimage (hf.comp continuous_fst)).inter (hU.preimage continuous_snd)
  refine ⟨N, hN.mem_nhds ⟨hx, hx⟩, g, ?_, fun p h ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : N.domRestrict g =
        fun p : N ↦ (m (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)).val := funext fun p ↦ hg p.1 p.2
    rw [e]
    fun_prop
  · obtain ⟨⟨b, y⟩, hy⟩ := hq ⟨p.1, h.1⟩
    have hb : f p.1 = b := by rw [← hpq b y, hy]
    have hgp : g p = (q (⟨p.2, h.2⟩, y)).val := by rw [hg p h, ← hy, hm]
    refine ⟨by rw [hgp, hpq], Iff.rfl, fun e ↦ ?_⟩
    have hb' : (⟨p.2, h.2⟩ : U) = b := Subtype.ext (e.trans hb)
    rw [hgp, hb', hy]

end CentralStiff

/-- On a local product of the normalization, the pairs of points to
identify are independent of the base coordinate. The singular quotient
then computes its fibre cohomology on every collapsing probe. -/
theorem stiff_of_normalization_products {S : Scheme.{0}} [S.IsSeparated]
    (Z N : SFT S) [IsProper Z.π] [IsProper N.π]
    (charts : ∀ s : S.pt ℂ, ∃ U : Set (S.pt ℂ), IsOpen U ∧ s ∈ U ∧
      ∃ q : C(↥U × N.pt s, {z : Z.X.pt ℂ // Z.π.pt z ∈ U}),
        Function.Surjective q ∧
        (∀ (b : U) (x : N.pt s), Z.π.pt (q (b, x)).val = b.val) ∧
        ∀ (b b' : U) (x x' : N.pt s), q (b, x) = q (b, x') → q (b', x) = q (b', x')) :
    BettiStiff (Cell.single Z) := by
  have : StiffTopology := StiffTopology.assemblyStep
  have : Z.X.IsSeparated := by
    refine ⟨?_⟩
    rw [CategoryTheory.Limits.terminal.hom_ext (CategoryTheory.Limits.terminal.from Z.X)
      (CategoryTheory.CategoryStruct.comp Z.π (CategoryTheory.Limits.terminal.from S))]
    infer_instance
  refine Cell.stiff_of_rigid fun _ ↦ ?_
  refine SpaceOver.rigid_of_move ((SFT.anOver S).obj Z) Z.π.isProperMap_pt
    Z.π.isSeparatedMap_pt fun x _ ↦ ?_
  obtain ⟨U, hU, hs, q, hq, hpq, hglue⟩ := charts (Z.π.pt x)
  have : CompactSpace (N.pt (Z.π.pt x)) := N.π.compactSpace_an _
  exact CentralStiff.canMove Z.π.continuous_pt hU q hq hpq hglue hs

end SectionConjecture.LogBound.PlaneAnchor.Relative
