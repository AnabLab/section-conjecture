import OAI.NumberTheory.Transcendence.Geo.Betti.Trace
import OAI.NumberTheory.Transcendence.Geo.Betti.Purity
import OAI.NumberTheory.Transcendence.Geo.Betti.Normal
import OAI.NumberTheory.Transcendence.Geo.Betti.StdTheta
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The sum of the positive meridian readings on the joining component

Only a chart germ at each marked point must preserve the complex orientation.
Extend each chart to the whole plane by making its radial coordinate constant
beyond the chosen radius. After deleting the origins these maps avoid every
marked point. The proof uses the singular localization boundary and compact trace.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree

open Set Filter Topology OAI.NumberTheory.Transcendence Betti Analytic

/-- The standard positive turn in the punctured complex one-space. -/
def axis : C(ℂˣ, StdTheta.punct 1) where
  toFun z := ⟨fun _ => (z : ℂ), by
    intro h
    have h' : (fun _ : Fin 1 => (z : ℂ)) = 0 := h
    exact z.ne_zero (congrFun h' 0)⟩
  continuous_toFun := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact continuous_pi fun _ => Units.continuous_val

/-- Positive traversal in the first complex coordinate. -/
def positive : Path (axis 1) (axis 1) := genLoop.map axis.continuous

private lemma positive_read :
    loopValue positive (pullH ℚ StdTheta.first 1 (windClass 1)) = 1 := by
  have h : StdTheta.first.comp axis = ContinuousMap.id ℂˣ :=
    ContinuousMap.ext fun _ => Units.ext rfl
  change loopValue (genLoop.map axis.continuous) _ = _
  rw [← loopValue_pull, ← pullH_apply, ← pullH_comp_apply, h, pullH_id,
    LinearMap.id_apply, genLoop_windClass]

/-- The sign comes from `stdTheta_one`, which uses positive winding. -/
private lemma local_read (u : cohom ℚ (StdTheta.punct 1) 1) (a : ℚ)
    (h : δH ℚ (subVal (StdTheta.punct 1)) (show (1 : ℤ) + 1 = 2 from rfl) u =
      a • stdTheta ℚ 1) : loopValue positive u = a := by
  have inj : Function.Injective (δH ℚ (subVal (StdTheta.punct 1))
      (show (1 : ℤ) + 1 = 2 from rfl)) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨b, rfl⟩ := (exact_pullH_δH ℚ _ _ y).mp hy
    have : Subsingleton (cohom ℚ (Cn 1) 1) := cohom_subsingleton_contractible (by decide)
    rw [Subsingleton.elim b 0, map_zero]
  rw [stdTheta_one, ← map_smul] at h
  rw [inj h, loopValue_smul, positive_read, smul_eq_mul, mul_one]

private lemma theta_origin [ThetaPurity] :
    theta ℚ 1 ({0} : Set (Cn 1)) = stdTheta ℚ 1 := by
  have h := (PureSupport.standard 1).subPull_stdTheta ℚ (.id _) (mapsTo_id _) (by
    rintro _ rfl
    exact NormalCoord.singleton HolIsoAt.id rfl)
  rw [subPull_id, LinearMap.id_apply] at h
  exact h.symm

variable {J : Type} [TopologicalSpace J] [Plots J] {S : Set J}

/-- A parametrized disk in the joining component. Along `positive` it runs
once around its boundary. Only the germ at zero is required to be holomorphic. -/
structure Disk (i : S) where
  chart : C(Cn 1, J)
  center : chart 0 = i.val
  away : MapsTo chart (StdTheta.punct 1) Sᶜ
  orient : HolIsoAt chart 0

/-- Restriction of a capped disk to the punctured plane. -/
def Disk.punctured {i : S} (D : Disk i) : C(StdTheta.punct 1, ↥(Sᶜ)) :=
  subMap D.chart D.away

/-- The boundary loop about the labelled point. -/
def Disk.meridian {i : S} (D : Disk i) :
    Path (D.punctured (axis 1)) (D.punctured (axis 1)) :=
  positive.map D.punctured.continuous

private def atPoint (i : S) : subH ℚ Sᶜ 2 :=
  subForget ℚ (compl_subset_compl.mpr (singleton_subset_iff.mpr i.property)) 2
    (theta ℚ 1 {i.val})

private lemma at_center [ThetaPurity] (hJ : BettiRegular J) (dim : PureDim J 1)
    {i : S} (D : Disk i) : subPull ℚ D.chart D.away 2 (atPoint i) = stdTheta ℚ 1 := by
  have pre : D.chart ⁻¹' {i.val} = ({0} : Set (Cn 1)) := by
    ext z
    change D.chart z = i.val ↔ z = 0
    constructor
    · intro hz
      by_contra hn
      exact D.away (show z ∈ StdTheta.punct 1 from hn) (hz.symm ▸ i.property)
    · rintro rfl
      exact D.center
  have tr := (PureNormal.singleton (dim i.val)).transverse pre (by rintro _ rfl; exact D.orient)
  unfold atPoint
  rw [subPull_subForget]
  exact ((PureSupport.standard 1).subPull_theta ℚ
    (PureSupport.singleton hJ (dim i.val)) tr).trans theta_origin

private lemma off_center {i j : S} (D : Disk i) (h : j ≠ i) :
    subPull ℚ D.chart D.away 2 (atPoint j) = 0 := by
  have miss : MapsTo D.chart univ {j.val}ᶜ := by
    intro z _ hz
    change D.chart z = j.val at hz
    by_cases h0 : z = 0
    · exact h (Subtype.ext (hz.symm.trans (by rw [h0, D.center])))
    · exact D.away (show z ∈ StdTheta.punct 1 from h0) (hz.symm ▸ j.property)
  let t := subVal (univ : Set (Cn 1))
  let c := subPull ℚ D.chart miss 2 (theta ℚ 1 {j.val})
  have hc : c = 0 := by
    have : Subsingleton (cohom ℚ (Cn 1) 2) := cohom_subsingleton_contractible (by decide)
    obtain ⟨u, hu⟩ := (exact_δH_πH ℚ t (show (1 : ℤ) + 1 = 2 from rfl) c).mp
      (Subsingleton.elim _ _)
    obtain ⟨v, rfl⟩ := (pullH_bijective ℚ t (Homeomorph.Set.univ _).isHomeomorph 1).2 u
    exact hu.symm.trans (δH_pullH ..)
  unfold atPoint
  rw [subPull_subForget]
  exact (subForget_subPull ℚ (subset_univ (StdTheta.punct 1)) D.chart miss
    (theta ℚ 1 {j.val})).symm.trans (by unfold c at hc; erw [hc, map_zero])

variable [Fintype S]

private lemma pure_marks (hJ : BettiRegular J) (dim : PureDim J 1) : PureSupport 1 S := by
  have := hJ.t2
  have hS : S.Finite := Set.toFinite S
  have : DiscreteTopology S := inferInstance
  refine ⟨hJ, .discrete, hS.isClosed, ?_⟩
  intro x hx
  obtain ⟨z, hz⟩ := PureNormal.singleton (dim x) x rfl
  refine ⟨z, hz.congr_support ?_⟩
  have ho := (hS.sdiff (t := {x})).isClosed.isOpen_compl
  filter_upwards [ho.mem_nhds (show x ∈ (S \ {x})ᶜ by simp)] with y hy
  apply propext
  exact ⟨fun h => (show y = x from h).symm ▸ hx, fun h => by
    by_contra hn
    exact hy ⟨h, hn⟩⟩

/-- A degree-two class supported on the marked points is a sum of point
classes. Injectivity on coefficients is tested on the disks, and the
Thom isomorphism bounds the dimension. -/
private def assemble : (S → ℚ) →ₗ[ℚ] subH ℚ Sᶜ 2 where
  toFun a := ∑ i, a i • atPoint i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum, mul_smul]

private lemma pull_assemble [ThetaPurity] (hJ : BettiRegular J) (dim : PureDim J 1)
    (a : S → ℚ) (i : S) (D : Disk i) :
    subPull ℚ D.chart D.away 2 (assemble a) = a i • stdTheta ℚ 1 := by
  classical
  change subPull ℚ D.chart D.away 2 (∑ j, a j • atPoint j) = _
  rw [map_sum, Finset.sum_eq_single i, map_smul, at_center hJ dim]
  · intro j _ hji
    rw [map_smul, off_center D hji, smul_zero]
  · simp

private lemma assemble_surj [Purity] (hJ : BettiRegular J) (dim : PureDim J 1)
    (D : ∀ i : S, Disk i) :
    Function.Surjective (assemble (S := S)) := by
  have inj : Function.Injective (assemble (S := S)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    funext i
    have h := pull_assemble hJ dim a i (D i)
    rw [ha, map_zero] at h
    exact (local_read 0 (a i) (by rw [map_zero]; exact h)).symm.trans (map_zero _)
  let e := LinearEquiv.ofBijective _ ((pure_marks (S := S) hJ dim).thom_bijective ℚ
    (show (0 : ℤ) + 2 * (1 : ℕ) = 2 from rfl))
  let ev : cohom ℚ S 0 →ₗ[ℚ] (S → ℚ) :=
    LinearMap.pi fun i => { (value (A := ℚ) i) with map_smul' := fun r a => value_smul r a i }
  have hev : Function.Injective ev := fun _ _ h => value_ext fun i => congrFun h i
  let t := ev.comp e.symm.toLinearMap
  have ht : Function.Injective t := hev.comp e.symm.injective
  have hs : Function.Surjective (t.comp assemble) :=
    LinearMap.surjective_of_injective (ht.comp inj)
  intro c
  obtain ⟨a, ha⟩ := hs (t c)
  exact ⟨a, ht ha⟩

/-- The sum of the readings on all positively oriented boundary circles
vanishes. The map `r` can be the radial retraction of the punctured joining
line to its exterior, followed by the inclusion in the smooth fibre. -/
theorem sum_meridians [CompactSpace J] [TracePurity] [Purity]
    (hJ : BettiRegular J) (dim : PureDim J 1) (D : ∀ i : S, Disk i)
    {Y : Type} [TopologicalSpace Y] (r : C(↥(Sᶜ), Y)) (u : cohom ℚ Y 1) :
    ∑ i : S, loopValue ((D i).meridian.map r.continuous) u = 0 := by
  let b := (pull ℚ r).H 1 u
  let δ := δH ℚ (subVal Sᶜ) (show (1 : ℤ) + 1 = 2 from rfl)
  obtain ⟨a, ha⟩ := assemble_surj hJ dim D (δ b)
  have read (i : S) : loopValue ((D i).meridian.map r.continuous) u = a i := by
    have h := pull_assemble hJ dim a i (D i)
    rw [ha] at h
    unfold δ at h
    rw [subPull_δH] at h
    rw [← loopValue_pull, Disk.meridian, ← loopValue_pull]
    exact local_read _ _ h
  simp_rw [read]
  let T := (compactTrace ℚ J 1).comp (πH ℚ (subVal Sᶜ) 2)
  have ht (i : S) : T (atPoint i) = 1 := by
    unfold T atPoint subForget
    erw [LinearMap.comp_apply, πH_subPull]
    rw [pullH_id, LinearMap.id_apply]
    exact compactTrace_theta ℚ hJ dim i.val
  calc
    ∑ i : S, a i = T (assemble a) := by
      change _ = T (∑ i, a i • atPoint i)
      simp [map_sum, ht]
    _ = 0 := by rw [ha]; unfold T δ; rw [LinearMap.comp_apply, πH_δH, map_zero]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree
