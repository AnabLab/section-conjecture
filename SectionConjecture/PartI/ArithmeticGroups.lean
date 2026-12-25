import SectionConjecture.PartI.MarkedTests
import SectionConjecture.PartI.OuterPullback
import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP

/-!
# The arithmetic groups of §5

Item A9 of the Theorem 5.1 work list (#557). In §5 of the draft (`splitglobal.tex`
l.83–118): "Write `G_{K,S}` for the quotient of `G_K` unramified outside `S`. Replace `Δ_X`
by the quotient `Δ` given by its maximal pro-`p` quotient. The extension of `G_K` with
kernel `Δ` descends to an extension `Π` of `G_{K,S}` with that kernel. […] By conjugation the
desired extension is the pullback of `Aut Δ → Out Δ`."

For a curve function field `F/K` and a prime `p`:

* `GeomProP K F p`: the group `Δ`, the maximal pro-`p` quotient of the geometric fundamental
  group `Δ_X = ker (pi1Res K F)`, with its topological group instances (compact and totally
  disconnected in characteristic zero). It is TauCeti's `maximalProPQuotient`.
* `conjAut K F p : π₁(X) →* Aut Δ` and `outerPi1 K F p : π₁(X) →* Out Δ`: the action by
  conjugation. Elements of `Δ_X` act by inner automorphisms (`conjAut_of_mem`).
* `DescendedGroup K F p ρ`: the group `Π`, the pullback of `Aut Δ → Out Δ` along an outer
  action `ρ : G →* Out Δ` (`OuterPullback`). For `G = G_{K,S}` (`GalS`) the outer action is
  a parameter. That the outer action of `π₁(X)` factors through `G_{K,S}` is item B11.
* `toDescended`: the map `π₁(X) → Π` for an outer action through which `outerPi1` factors.
* `GeomTate K F p`: the group `T = Δ^ab`. `ArithGamma K F p ρ`: the group `Γ = T ⋊ G`.

Two facts are hypotheses where they are needed: that `Δ` is topologically finitely generated
(it is a quotient of `Δ_X`, see `isTopologicallyFinitelyGenerated_geomProP`), and that its
centre is trivial (l.92–102).
-/

noncomputable section

namespace SectionConjecture

open TauCeti

variable (K F : Type) [Field K] [Field F] [Algebra K F]

section GeomPi1

/-- The geometric fundamental group `Δ_X = ker (π₁(X) → G_K)` is closed. -/
theorem isClosed_ker_pi1Res : IsClosed ((pi1Res K F).ker : Set (Pi1 K F)) := by
  have : T2Space (GK K F) := krullTopology_t2
  have : T1Space (GK K F) := T2Space.t1Space
  have hres : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  exact isClosed_singleton.preimage hres

/-- In characteristic zero, `π₁(X)` is compact and totally disconnected. -/
theorem compactSpace_pi1 [CharZero F] : CompactSpace (Pi1 K F) :=
  inferInstance

theorem totallyDisconnectedSpace_galOmega [CharZero F] :
    TotallyDisconnectedSpace Gal(Ω F / F) :=
  inferInstanceAs (TotallyDisconnectedSpace (InfiniteGalois.profiniteGalGrp F (Ω F)))

theorem totallyDisconnectedSpace_pi1 [CharZero F] : TotallyDisconnectedSpace (Pi1 K F) := by
  have := totallyDisconnectedSpace_galOmega F
  have : IsClosed (inertiaKernel K F : Set Gal(Ω F / F)) :=
    Subgroup.isClosed_topologicalClosure _
  infer_instance

theorem compactSpace_ker_pi1Res [CharZero F] : CompactSpace (pi1Res K F).ker :=
  isCompact_iff_compactSpace.mp (isClosed_ker_pi1Res K F).isCompact

theorem totallyDisconnectedSpace_ker_pi1Res [CharZero F] :
    TotallyDisconnectedSpace (pi1Res K F).ker := by
  have := totallyDisconnectedSpace_pi1 K F
  infer_instance

theorem t2Space_pi1 : T2Space (Pi1 K F) := by
  have : T2Space Gal(Ω F / F) := krullTopology_t2
  have : IsClosed (inertiaKernel K F : Set Gal(Ω F / F)) :=
    Subgroup.isClosed_topologicalClosure _
  infer_instance

end GeomPi1

/-- The group `Δ` of §5 (draft splitglobal.tex l.86–87): the maximal pro-`p` quotient of the
geometric fundamental group `Δ_X = ker (pi1Res K F)`. -/
def GeomProP (p : ℕ) : Type :=
  maximalProPQuotient p (pi1Res K F).ker

namespace GeomProP

variable (p : ℕ)

instance : Group (GeomProP K F p) :=
  inferInstanceAs (Group (maximalProPQuotient p (pi1Res K F).ker))

instance : TopologicalSpace (GeomProP K F p) :=
  inferInstanceAs (TopologicalSpace (maximalProPQuotient p (pi1Res K F).ker))

instance : IsTopologicalGroup (GeomProP K F p) :=
  inferInstanceAs (IsTopologicalGroup (maximalProPQuotient p (pi1Res K F).ker))

instance : T2Space (GeomProP K F p) :=
  inferInstanceAs (T2Space (maximalProPQuotient p (pi1Res K F).ker))

instance [CharZero F] : CompactSpace (GeomProP K F p) := by
  have := compactSpace_ker_pi1Res K F
  exact inferInstanceAs (CompactSpace (maximalProPQuotient p (pi1Res K F).ker))

instance [CharZero F] : TotallyDisconnectedSpace (GeomProP K F p) := by
  have := compactSpace_ker_pi1Res K F
  have := totallyDisconnectedSpace_ker_pi1Res K F
  exact inferInstanceAs (TotallyDisconnectedSpace (maximalProPQuotient p (pi1Res K F).ker))

end GeomProP

variable (p : ℕ)

/-- The quotient map `Δ_X → Δ`. -/
def geomProPMk : (pi1Res K F).ker →* GeomProP K F p :=
  maximalProPQuotient.mk p (pi1Res K F).ker

theorem geomProPMk_surjective : Function.Surjective (geomProPMk K F p) :=
  maximalProPQuotient.mk_surjective p _

theorem continuous_geomProPMk : Continuous (geomProPMk K F p) :=
  maximalProPQuotient.continuous_mk p _

/-- `Δ` is a pro-`p` group. -/
theorem isProP_geomProP [CharZero F] : IsProP p (GeomProP K F p) := by
  have := compactSpace_ker_pi1Res K F
  exact isProP_maximalProPQuotient

/-- `Δ` is topologically finitely generated if `Δ_X` is. -/
theorem isTopologicallyFinitelyGenerated_geomProP
    (h : IsTopologicallyFinitelyGenerated (pi1Res K F).ker) :
    IsTopologicallyFinitelyGenerated (GeomProP K F p) :=
  h.of_surjective (continuous_geomProPMk K F p) (geomProPMk_surjective K F p)

section Conj

/-- The action of `π₁(X)` on `Δ_X` by conjugation, by continuous automorphisms. -/
def conjGeom : Pi1 K F →* ContinuousAut (pi1Res K F).ker where
  toFun x :=
    { MulAut.conjNormal x with
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_const.mul continuous_subtype_val).mul continuous_const
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_const.mul continuous_subtype_val).mul continuous_const }
  map_one' := ContinuousAut.toMulAut_injective (map_one (MulAut.conjNormal (H := _)))
  map_mul' x y := ContinuousAut.toMulAut_injective (map_mul (MulAut.conjNormal (H := _)) x y)

@[simp]
theorem coe_conjGeom_apply (x : Pi1 K F) (d : (pi1Res K F).ker) :
    ((conjGeom K F x d : (pi1Res K F).ker) : Pi1 K F) = x * d * x⁻¹ :=
  rfl

/-- The action of `π₁(X)` on `Δ` by conjugation. -/
def conjAut : Pi1 K F →* ContinuousAut (GeomProP K F p) :=
  (ContinuousAut.mapClosedQuotient (isTopCharacteristic_proPKernel p)).comp (conjGeom K F)

theorem conjAut_mk (x : Pi1 K F) (d : (pi1Res K F).ker) :
    conjAut K F p x (geomProPMk K F p d) = geomProPMk K F p (conjGeom K F x d) :=
  ContinuousAut.mapClosedQuotient_mk (isTopCharacteristic_proPKernel p) _ _

/-- Elements of `Δ_X` act on `Δ` by inner automorphisms. -/
theorem conjAut_of_mem (d : (pi1Res K F).ker) :
    conjAut K F p d = ContinuousAut.conj (geomProPMk K F p d) := by
  ext y
  obtain ⟨e, rfl⟩ := geomProPMk_surjective K F p y
  rw [conjAut_mk, ContinuousAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]
  congr 1

theorem continuous_conjGeom_apply :
    Continuous fun z : Pi1 K F × (pi1Res K F).ker => conjGeom K F z.1 z.2 :=
  Continuous.subtype_mk ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul
    continuous_fst.inv) _

/-- The action of `π₁(X)` on `Δ` is continuous for the congruence topology on `Aut Δ`. Every
coordinate `π₁(X) → Aut(Δ/N)` has an open kernel by the tube lemma, as `Δ_X` is compact. -/
theorem continuous_conjAut [CharZero F] : Continuous (conjAut K F p) := by
  have := compactSpace_ker_pi1Res K F
  refine ContinuousAut.continuous_iff_forall_continuous_mapQuotient.mpr fun ⟨N, hN⟩ => ?_
  let _ : TopologicalSpace (MulAut (GeomProP K F p ⧸ (N : Subgroup (GeomProP K F p)))) := ⊥
  have := discreteTopology_bot (MulAut (GeomProP K F p ⧸ (N : Subgroup (GeomProP K F p))))
  refine ((ContinuousAut.mapQuotient hN).comp (conjAut K F p)).continuous_iff_isOpen_ker.mpr ?_
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  let P : Pi1 K F → (pi1Res K F).ker → Prop := fun x d =>
    (geomProPMk K F p (conjGeom K F x d))⁻¹ * geomProPMk K F p d ∈ (N : Subgroup _)
  have hP : ∀ᶠ x in nhds (1 : Pi1 K F), ∀ d ∈ (Set.univ : Set (pi1Res K F).ker), P x d := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun d _ => ?_
    have hc : Continuous fun z : Pi1 K F × (pi1Res K F).ker =>
        (geomProPMk K F p (conjGeom K F z.1 z.2))⁻¹ * geomProPMk K F p z.2 :=
      ((continuous_geomProPMk K F p).comp (continuous_conjGeom_apply K F)).inv.mul
        ((continuous_geomProPMk K F p).comp continuous_snd)
    refine (hc.isOpen_preimage _ N.isOpen).mem_nhds ?_
    simp
  refine Filter.mem_of_superset hP fun x hx => ?_
  rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, ← map_one
    (ContinuousAut.mapQuotient hN), ContinuousAut.mapQuotient_eq_iff]
  intro y
  obtain ⟨d, rfl⟩ := geomProPMk_surjective K F p y
  rw [conjAut_mk, ContinuousAut.one_apply, QuotientGroup.eq]
  exact hx d (Set.mem_univ d)

/-- The outer action `π₁(X) →* Out Δ` by conjugation (draft §5, splitglobal.tex l.103–108). -/
def outerPi1 : Pi1 K F →* ContinuousOut (GeomProP K F p) :=
  ContinuousOut.mk.comp (conjAut K F p)

theorem continuous_outerPi1 [CharZero F] : Continuous (outerPi1 K F p) :=
  QuotientGroup.continuous_mk.comp (continuous_conjAut K F p)

theorem outerPi1_of_mem (d : (pi1Res K F).ker) : outerPi1 K F p d = 1 := by
  simp [outerPi1, conjAut_of_mem]

end Conj

section Descended

variable {K F} {G : Type*} [Group G]

/-- The descended extension `Π` of `G` with kernel `Δ` (draft §5, splitglobal.tex
l.88–104): the pullback of `Aut Δ → Out Δ` along an outer action `ρ`. For `G = G_{K,S}`
(`GalS K (Kbar K F) S`) and `ρ` the descended outer action (item B11) this is the group `Π`
of the draft. -/
abbrev DescendedGroup (ρ : G →* ContinuousOut (GeomProP K F p)) :=
  OuterPullback ρ

variable {p} (ρ : G →* ContinuousOut (GeomProP K F p))

/-- The map `π₁(X) → Π`, `x ↦ (conj x, r x)`, for a homomorphism `r : π₁(X) →* G` along which
the outer action of `π₁(X)` descends to `ρ` (draft §5, splitglobal.tex l.88–89, "The extension
of `G_K` with kernel `Δ` descends to an extension `Π` of `G_{K,S}`"). -/
def toDescended (r : Pi1 K F →* G) (h : ρ.comp r = outerPi1 K F p) :
    Pi1 K F →* DescendedGroup p ρ :=
  MonoidHom.codRestrict ((conjAut K F p).prod r) (outerPullback ρ) fun x =>
    (DFunLike.congr_fun h x).symm

variable (r : Pi1 K F →* G) (h : ρ.comp r = outerPi1 K F p)

@[simp]
theorem proj_toDescended (x : Pi1 K F) : OuterPullback.proj ρ (toDescended ρ r h x) = r x :=
  rfl

@[simp]
theorem act_toDescended (x : Pi1 K F) :
    OuterPullback.act ρ (toDescended ρ r h x) = conjAut K F p x :=
  rfl

theorem continuous_toDescended [CharZero F] [TopologicalSpace G] (hr : Continuous r) :
    Continuous (toDescended ρ r h) :=
  ((continuous_conjAut K F p).prodMk hr).subtype_mk _

/-- On `Δ_X`, the map `π₁(X) → Π` is the quotient map `Δ_X → Δ`. -/
theorem toDescended_of_mem (hr : ∀ d ∈ (pi1Res K F).ker, r d = 1) (d : (pi1Res K F).ker) :
    toDescended ρ r h d = OuterPullback.incl ρ (geomProPMk K F p d) :=
  OuterPullback.ext ρ (conjAut_of_mem K F p d) (hr d d.2)

end Descended

/-- The group `T = Δ^ab` (draft §5, splitglobal.tex l.110–112). The identification with the
Tate module `T_p J_X` is a separate item. -/
abbrev GeomTate := TopologicalAbelianization (GeomProP K F p)

/-- The group `Γ = T ⋊ G`, `G = im(G_{K,S} → Aut T)` (draft §5, splitglobal.tex l.111–112),
for an outer action `ρ` of `G_{K,S}` (or of any group) on `Δ`. -/
abbrev ArithGamma {G : Type*} [Group G] (ρ : G →* ContinuousOut (GeomProP K F p)) :=
  Gamma ρ

end SectionConjecture

end
