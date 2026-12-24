import Mathlib.GroupTheory.SemidirectProduct
import TauCeti.Topology.Algebra.Group.ContinuousAut.ClosedQuotient
import TauCeti.Topology.Algebra.Group.ContinuousAut.Profinite
import TauCeti.Topology.Algebra.Group.TopologicalAbelianization

/-!
# Extensions descended along an outer action (draft §5)

This file is the general part of item A9 of the Theorem 5.1 work list (#557). In §5 of the
draft (`splitglobal.tex` l.88–118): "By conjugation the desired extension is the pullback of
`Aut Δ → Out Δ`. These are profinite groups since `Δ` is topologically finitely generated."
Further on: "We have surjections `Π → T ⋊ G_{K,S} → Γ = T ⋊ G`, `G = im(G_K → Aut T)`, using
the splitting for the first map."

Let `Δ` be a topological group and let `ρ : G →* Out Δ` be an outer action of a group `G`.
Here `Aut Δ` is TauCeti's group `ContinuousAut Δ` of continuous automorphisms, with the
congruence topology, and `Out Δ = ContinuousOut Δ`. We define:

* `outerPullback ρ`: the pullback `Π = Aut Δ ×_{Out Δ} G`, as a subgroup of `Aut Δ × G`, with
  `OuterPullback.proj : Π →* G`, `OuterPullback.act : Π →* Aut Δ` and
  `OuterPullback.incl : Δ →* Π`, `d ↦ (conj d, 1)`. The sequence `Δ → Π → G → 1` is exact, and
  the kernel of `incl` is the centre of `Δ` (`ker_proj`, `proj_surjective`, `ker_incl`). For a
  centre-free `Δ` this is the extension `1 → Δ → Π → G → 1` of the draft.
* `OuterPullback.comap`: the pullback `Π_v → Π` along a homomorphism `H →* G`, for instance a
  decomposition group (l.115).
* `outerAb`: the action of `Out Δ` on `T = Δ^ab` (`TopologicalAbelianization Δ`), and
  `tateAction ρ : G →* MulAut T`.
* `AbelianSplitting ρ`: a continuous homomorphism `Π →* T ⋊ G` over `G` that restricts to the
  abelianization on `Δ`. This is the first map of l.112, "using the splitting".
* `tateImage ρ`: the image `G = im(G → Aut T)` of l.112. Further, `Gamma ρ = T ⋊ tateImage ρ`
  and the surjection `toGamma ρ : T ⋊ G →* Gamma ρ`.

The semidirect products carry the product topology. It is a scoped instance in
`SectionConjecture.Semidirect`.
-/

namespace SectionConjecture

open TauCeti

section Pullback

variable {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
variable {G : Type*} [Group G]

/-- The pullback of `Aut Δ → Out Δ` along an outer action `ρ : G →* Out Δ` (draft §5,
splitglobal.tex l.103–104): the pairs `(a, g)` with `[a] = ρ g`. -/
def outerPullback (ρ : G →* ContinuousOut D) : Subgroup (ContinuousAut D × G) :=
  MonoidHom.eqLocus ((ContinuousOut.mk).comp (MonoidHom.fst _ _)) (ρ.comp (MonoidHom.snd _ _))

/-- The descended extension `Π` of `G` with kernel `Δ` (draft §5, splitglobal.tex l.88–104),
as a topological group. -/
abbrev OuterPullback (ρ : G →* ContinuousOut D) := outerPullback ρ

variable (ρ : G →* ContinuousOut D)

theorem mem_outerPullback {x : ContinuousAut D × G} :
    x ∈ outerPullback ρ ↔ ContinuousOut.mk x.1 = ρ x.2 :=
  Iff.rfl

namespace OuterPullback

/-- The projection `Π →* G`. -/
def proj : OuterPullback ρ →* G :=
  (MonoidHom.snd _ _).comp (outerPullback ρ).subtype

/-- The action `Π →* Aut Δ` of `Π` on its kernel `Δ`. -/
def act : OuterPullback ρ →* ContinuousAut D :=
  (MonoidHom.fst _ _).comp (outerPullback ρ).subtype

/-- The inclusion `Δ →* Π`, `d ↦ (conj d, 1)`. -/
def incl : D →* OuterPullback ρ :=
  MonoidHom.codRestrict ((ContinuousAut.conj).prod 1) (outerPullback ρ) fun d => by
    simp [mem_outerPullback]

@[simp]
theorem proj_apply (x : OuterPullback ρ) : proj ρ x = (x : ContinuousAut D × G).2 :=
  rfl

@[simp]
theorem act_apply (x : OuterPullback ρ) : act ρ x = (x : ContinuousAut D × G).1 :=
  rfl

@[simp]
theorem coe_incl (d : D) :
    (incl ρ d : ContinuousAut D × G) = (ContinuousAut.conj d, 1) :=
  rfl

theorem mk_act (x : OuterPullback ρ) : ContinuousOut.mk (act ρ x) = ρ (proj ρ x) :=
  x.2

@[ext]
theorem ext {x y : OuterPullback ρ} (h₁ : act ρ x = act ρ y) (h₂ : proj ρ x = proj ρ y) :
    x = y :=
  Subtype.ext (Prod.ext h₁ h₂)

@[simp]
theorem proj_incl (d : D) : proj ρ (incl ρ d) = 1 :=
  rfl

@[simp]
theorem act_incl (d : D) : act ρ (incl ρ d) = ContinuousAut.conj d :=
  rfl

theorem proj_comp_incl : (proj ρ).comp (incl ρ) = 1 :=
  rfl

/-- `Π` acts on `incl Δ` by conjugation through `act`. -/
theorem mul_incl_mul_inv (x : OuterPullback ρ) (d : D) :
    x * incl ρ d * x⁻¹ = incl ρ (act ρ x d) := by
  ext1
  · simp [ContinuousAut.mul_conj_mul_inv]
  · simp

/-- The projection `Π → G` is surjective (draft §5, splitglobal.tex l.88). -/
theorem proj_surjective : Function.Surjective (proj ρ) := fun g => by
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective _ (ρ g)
  exact ⟨⟨(a, g), ha⟩, rfl⟩

/-- Exactness in the middle: the kernel of `Π → G` is the image of `Δ`. -/
theorem ker_proj : (proj ρ).ker = (incl ρ).range := by
  ext x
  constructor
  · intro hx
    have h1 : ContinuousOut.mk (act ρ x) = 1 := by
      rw [mk_act, MonoidHom.mem_ker.mp hx, map_one]
    obtain ⟨d, hd⟩ := ContinuousOut.mk_eq_one_iff.mp h1
    refine ⟨d, ext ρ ?_ ?_⟩
    · exact (ContinuousAut.eq_conj_of_toMulAut_eq_conj hd.symm).symm
    · exact (MonoidHom.mem_ker.mp hx).symm
  · rintro ⟨d, rfl⟩
    exact proj_incl ρ d

/-- The kernel of `Δ → Π` is the centre of `Δ`. -/
theorem ker_incl : (incl ρ).ker = Subgroup.center D := by
  rw [← ContinuousAut.ker_conj]
  ext d
  simp only [MonoidHom.mem_ker]
  constructor
  · intro h
    exact congrArg (act ρ) h
  · intro h
    exact ext ρ h rfl

/-- For a centre-free `Δ` (draft §5, splitglobal.tex l.92), `Δ → Π` is injective, so that
`1 → Δ → Π → G → 1` is exact. -/
theorem incl_injective (h : Subgroup.center D = ⊥) : Function.Injective (incl ρ) := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_incl, h]

section Comap

variable {H : Type*} [Group H] (ι : H →* G)

/-- The pullback `Π_v → Π` of the extension along `ι : H →* G` (draft §5,
splitglobal.tex l.115–116, for `ι` the inclusion of a decomposition group). -/
def comap : OuterPullback (ρ.comp ι) →* OuterPullback ρ :=
  MonoidHom.codRestrict
    ((MonoidHom.prodMap (MonoidHom.id _) ι).comp (outerPullback (ρ.comp ι)).subtype)
    (outerPullback ρ) fun x => x.2

@[simp]
theorem act_comap (x : OuterPullback (ρ.comp ι)) : act ρ (comap ρ ι x) = act (ρ.comp ι) x :=
  rfl

@[simp]
theorem proj_comap (x : OuterPullback (ρ.comp ι)) : proj ρ (comap ρ ι x) = ι (proj _ x) :=
  rfl

@[simp]
theorem comap_incl (d : D) : comap ρ ι (incl (ρ.comp ι) d) = incl ρ d :=
  ext ρ rfl (map_one ι)

theorem continuous_comap [TopologicalSpace G] [TopologicalSpace H] (hι : Continuous ι) :
    Continuous (comap ρ ι) :=
  ((continuous_fst.comp continuous_subtype_val).prodMk
    (hι.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

end Comap

variable [TopologicalSpace G]

theorem continuous_proj : Continuous (proj ρ) :=
  continuous_snd.comp continuous_subtype_val

theorem continuous_act : Continuous (act ρ) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_incl : Continuous (incl ρ) :=
  (ContinuousAut.continuous_conj.prodMk continuous_const).subtype_mk _

section Profinite

variable [CompactSpace D] [TotallyDisconnectedSpace D]

/-- The pullback is closed in `Aut Δ × G` for a topologically finitely generated profinite `Δ`
and a continuous outer action. -/
theorem isClosed_outerPullback [T2Space G] (hD : IsTopologicallyFinitelyGenerated D)
    (hρ : Continuous ρ) : IsClosed (outerPullback ρ : Set (ContinuousAut D × G)) := by
  have := ContinuousOut.t2Space hD
  exact isClosed_eq (QuotientGroup.continuous_mk.comp continuous_fst) (hρ.comp continuous_snd)

/-- `Π` is compact for a topologically finitely generated profinite `Δ`, a compact `G` and a
continuous outer action (draft §5, splitglobal.tex l.104–105: "These are profinite groups since
`Δ` is topologically finitely generated."). -/
theorem compactSpace [CompactSpace G] [T2Space G] (hD : IsTopologicallyFinitelyGenerated D)
    (hρ : Continuous ρ) : CompactSpace (OuterPullback ρ) := by
  have := ContinuousAut.compactSpace hD
  exact isCompact_iff_compactSpace.mp (isClosed_outerPullback ρ hD hρ).isCompact

/-- `Π` is Hausdorff for a topologically finitely generated profinite `Δ` and a Hausdorff `G`. -/
theorem t2Space [T2Space G] (hD : IsTopologicallyFinitelyGenerated D) :
    T2Space (OuterPullback ρ) := by
  have := ContinuousAut.t2Space hD
  infer_instance

/-- `Π` is totally disconnected for a topologically finitely generated profinite `Δ` and a
totally disconnected `G`. -/
theorem totallyDisconnectedSpace [TotallyDisconnectedSpace G]
    (hD : IsTopologicallyFinitelyGenerated D) : TotallyDisconnectedSpace (OuterPullback ρ) := by
  have := ContinuousAut.totallyDisconnectedSpace hD
  infer_instance

end Profinite

end OuterPullback

end Pullback

section Abelianization

variable (D : Type*) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

/-- The closed commutator subgroup is topologically characteristic. -/
theorem isTopCharacteristic_topologicalClosure_commutator :
    IsTopCharacteristic D (commutator D).topologicalClosure :=
  fun φ => φ.map_topologicalClosure_commutator

/-- The topological abelianization is commutative, in the form used by `ContinuousOut`. -/
theorem isMulCommutative_topologicalAbelianization :
    IsMulCommutative (TopologicalAbelianization D) :=
  ⟨⟨mul_comm⟩⟩

attribute [local instance] isMulCommutative_topologicalAbelianization

/-- The action of `Out Δ` on `T = Δ^ab` (draft §5, splitglobal.tex l.112): inner automorphisms
act trivially on the abelianization. -/
noncomputable def outerAb : ContinuousOut D →* ContinuousAut (TopologicalAbelianization D) :=
  ContinuousOut.mulEquivOfIsMulCommutative.toMonoidHom.comp
    (ContinuousOut.mapClosedQuotient (isTopCharacteristic_topologicalClosure_commutator D))

variable {D}

@[simp]
theorem outerAb_mk_apply (φ : ContinuousAut D) (x : D) :
    outerAb D (ContinuousOut.mk φ) (x : TopologicalAbelianization D) =
      ((φ x : D) : TopologicalAbelianization D) := by
  simp [outerAb]

variable (D) in
theorem continuous_outerAb : Continuous (outerAb D) := by
  have he : Continuous (ContinuousOut.mulEquivOfIsMulCommutative
      (G := TopologicalAbelianization D)) := by
    refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ?_
    exact continuous_id.congr fun φ => (ContinuousOut.mulEquivOfIsMulCommutative_mk φ).symm
  exact he.comp (ContinuousOut.continuous_mapClosedQuotient _)

variable {G : Type*} [Group G] (ρ : G →* ContinuousOut D)

/-- The action of `G` on `T = Δ^ab` induced by an outer action `ρ` (draft §5,
splitglobal.tex l.112). -/
noncomputable def tateAction : G →* MulAut (TopologicalAbelianization D) :=
  ContinuousAut.toMulAut.comp ((outerAb D).comp ρ)

theorem tateAction_apply (g : G) (t : TopologicalAbelianization D) :
    tateAction ρ g t = outerAb D (ρ g) t :=
  rfl

/-- The action of `Π` on `Δ` induces the action of `G` on `Δ^ab`. -/
theorem tateAction_proj [TopologicalSpace G] (x : OuterPullback ρ) (d : D) :
    tateAction ρ (OuterPullback.proj ρ x) (d : TopologicalAbelianization D) =
      ((OuterPullback.act ρ x d : D) : TopologicalAbelianization D) := by
  rw [tateAction_apply, ← OuterPullback.mk_act, outerAb_mk_apply]

end Abelianization

section Semidirect

variable {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]
  {φ : G →* MulAut N}

namespace Semidirect

/-- The product topology on `N ⋊[φ] G`, transported from `N × G`. -/
scoped instance instTopologicalSpace : TopologicalSpace (N ⋊[φ] G) :=
  TopologicalSpace.induced SemidirectProduct.equivProd inferInstance

end Semidirect

open scoped Semidirect

namespace SemidirectTop

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → N ⋊[φ] G} :
    Continuous f ↔ Continuous (fun x => (f x).left) ∧ Continuous (fun x => (f x).right) := by
  rw [continuous_induced_rng, continuous_prodMk]
  rfl

theorem continuous_left : Continuous (SemidirectProduct.left : N ⋊[φ] G → N) :=
  continuous_fst.comp (continuous_induced_dom (f := SemidirectProduct.equivProd))

theorem continuous_right : Continuous (SemidirectProduct.right : N ⋊[φ] G → G) :=
  continuous_snd.comp (continuous_induced_dom (f := SemidirectProduct.equivProd))

theorem continuous_rightHom : Continuous (SemidirectProduct.rightHom : N ⋊[φ] G →* G) :=
  continuous_right

theorem continuous_inl : Continuous (SemidirectProduct.inl : N →* N ⋊[φ] G) :=
  continuous_iff.mpr ⟨continuous_id, continuous_const⟩

theorem continuous_inr : Continuous (SemidirectProduct.inr : G →* N ⋊[φ] G) :=
  continuous_iff.mpr ⟨continuous_const, continuous_id⟩

/-- `N ⋊[φ] G` is a topological group when the action `(g, n) ↦ φ g n` is jointly continuous. -/
theorem isTopologicalGroup [IsTopologicalGroup N] [IsTopologicalGroup G]
    (hφ : Continuous fun p : G × N => φ p.1 p.2) : IsTopologicalGroup (N ⋊[φ] G) where
  continuous_mul := by
    refine continuous_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_left.comp continuous_fst).mul
        (hφ.comp ((continuous_right.comp continuous_fst).prodMk
          (continuous_left.comp continuous_snd)))
    · exact (continuous_right.comp continuous_fst).mul (continuous_right.comp continuous_snd)
  continuous_inv := by
    refine continuous_iff.mpr ⟨?_, ?_⟩
    · exact hφ.comp (continuous_right.inv.prodMk continuous_left.inv)
    · exact continuous_right.inv

end SemidirectTop

end Semidirect

section Splitting

open scoped Semidirect

variable {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
variable {G : Type*} [Group G] [TopologicalSpace G] (ρ : G →* ContinuousOut D)

/-- A splitting of the geometrically abelian quotient of `Π` (draft §5, splitglobal.tex
l.109–112, "using the splitting for the first map"): a continuous homomorphism
`Π →* T ⋊ G` over `G` that restricts to the abelianization `Δ → T` on `Δ`. -/
structure AbelianSplitting where
  /-- The map `Π →* T ⋊ G`. -/
  toHom : OuterPullback ρ →* TopologicalAbelianization D ⋊[tateAction ρ] G
  continuous_toHom : Continuous toHom
  rightHom_comp : SemidirectProduct.rightHom.comp toHom = OuterPullback.proj ρ
  comp_incl : toHom.comp (OuterPullback.incl ρ) =
    SemidirectProduct.inl.comp (QuotientGroup.mk' _)

namespace AbelianSplitting

variable {ρ} (s : AbelianSplitting ρ)

@[simp]
theorem right_toHom (x : OuterPullback ρ) : (s.toHom x).right = OuterPullback.proj ρ x :=
  DFunLike.congr_fun s.rightHom_comp x

@[simp]
theorem toHom_incl (d : D) :
    s.toHom (OuterPullback.incl ρ d) = SemidirectProduct.inl (d : TopologicalAbelianization D) :=
  DFunLike.congr_fun s.comp_incl d

/-- The map `Π → T ⋊ G` is surjective (draft §5, splitglobal.tex l.110). -/
theorem surjective : Function.Surjective s.toHom := by
  intro y
  obtain ⟨x, hx⟩ := OuterPullback.proj_surjective ρ y.right
  obtain ⟨d, hd⟩ := QuotientGroup.mk'_surjective
    (commutator D).topologicalClosure (y * (s.toHom x)⁻¹).left
  refine ⟨OuterPullback.incl ρ d * x, ?_⟩
  have hr : (y * (s.toHom x)⁻¹).right = 1 := by simp [hx]
  have hy : y * (s.toHom x)⁻¹ = SemidirectProduct.inl (y * (s.toHom x)⁻¹).left := by
    ext
    · rfl
    · exact hr
  rw [map_mul, toHom_incl, ← QuotientGroup.mk'_apply, hd, ← hy, inv_mul_cancel_right]

end AbelianSplitting

end Splitting

section Gamma

open scoped Semidirect

variable {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
variable {G : Type*} [Group G] (ρ : G →* ContinuousOut D)

/-- The linear image `G = im(G_K → Aut T)` of the outer action on `T = Δ^ab` (draft §5,
splitglobal.tex l.112), as a subgroup of `Aut T` with the congruence topology. -/
noncomputable def tateImage : Subgroup (ContinuousAut (TopologicalAbelianization D)) :=
  ((outerAb D).comp ρ).range

/-- The action of `tateImage ρ` on `T`. -/
noncomputable def tateImageAction : tateImage ρ →* MulAut (TopologicalAbelianization D) :=
  ContinuousAut.toMulAut.comp (tateImage ρ).subtype

/-- The group `Γ = T ⋊ G` with `G = im(G_K → Aut T)` (draft §5, splitglobal.tex l.111–112). -/
abbrev Gamma := TopologicalAbelianization D ⋊[tateImageAction ρ] tateImage ρ

/-- The surjection `T ⋊ G_{K,S} → Γ = T ⋊ G` (draft §5, splitglobal.tex l.110–112). -/
noncomputable def toGamma :
    TopologicalAbelianization D ⋊[tateAction ρ] G →* Gamma ρ :=
  SemidirectProduct.map (MonoidHom.id _) ((outerAb D).comp ρ).rangeRestrict fun _ => rfl

@[simp]
theorem toGamma_left (x : TopologicalAbelianization D ⋊[tateAction ρ] G) :
    (toGamma ρ x).left = x.left :=
  rfl

@[simp]
theorem coe_toGamma_right (x : TopologicalAbelianization D ⋊[tateAction ρ] G) :
    ((toGamma ρ x).right : ContinuousAut (TopologicalAbelianization D)) =
      outerAb D (ρ x.right) :=
  rfl

theorem toGamma_surjective : Function.Surjective (toGamma ρ) := by
  intro y
  obtain ⟨g, hg⟩ := ((outerAb D).comp ρ).rangeRestrict_surjective y.right
  exact ⟨⟨y.left, g⟩, SemidirectProduct.ext rfl hg⟩

theorem continuous_toGamma [TopologicalSpace G] (hρ : Continuous ρ) : Continuous (toGamma ρ) :=
  SemidirectTop.continuous_iff.mpr ⟨SemidirectTop.continuous_left,
    (((continuous_outerAb D).comp hρ).comp SemidirectTop.continuous_right).subtype_mk _⟩

/-- The composite `Π → T ⋊ G_{K,S} → Γ` of a splitting (draft §5, splitglobal.tex
l.110–112). -/
noncomputable def AbelianSplitting.toGammaHom [TopologicalSpace G] (s : AbelianSplitting ρ) :
    OuterPullback ρ →* Gamma ρ :=
  (toGamma ρ).comp s.toHom

theorem AbelianSplitting.toGammaHom_surjective [TopologicalSpace G] (s : AbelianSplitting ρ) :
    Function.Surjective s.toGammaHom :=
  (toGamma_surjective ρ).comp s.surjective

theorem AbelianSplitting.continuous_toGammaHom [TopologicalSpace G] (s : AbelianSplitting ρ)
    (hρ : Continuous ρ) : Continuous s.toGammaHom :=
  (continuous_toGamma ρ hρ).comp s.continuous_toHom

end Gamma

section Topology

open scoped Semidirect

variable {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D]
variable {G : Type*} [Group G] [TopologicalSpace G] (ρ : G →* ContinuousOut D)

omit [CompactSpace D] [TotallyDisconnectedSpace D] in
/-- `T = Δ^ab` is topologically finitely generated if `Δ` is. -/
theorem isTopologicallyFinitelyGenerated_topologicalAbelianization
    (hD : IsTopologicallyFinitelyGenerated D) :
    IsTopologicallyFinitelyGenerated (TopologicalAbelianization D) :=
  hD.quotient _

/-- The action of `G` on `T` is jointly continuous for a topologically finitely generated
profinite `Δ` and a continuous outer action. -/
theorem continuous_tateAction (hD : IsTopologicallyFinitelyGenerated D) (hρ : Continuous ρ) :
    Continuous fun z : G × TopologicalAbelianization D => tateAction ρ z.1 z.2 :=
  (ContinuousAut.continuous_eval
      (isTopologicallyFinitelyGenerated_topologicalAbelianization hD)).comp
    ((((continuous_outerAb D).comp hρ).comp continuous_fst).prodMk continuous_snd)

/-- `T ⋊ G` is a topological group. -/
theorem isTopologicalGroup_semidirect [IsTopologicalGroup G]
    (hD : IsTopologicallyFinitelyGenerated D) (hρ : Continuous ρ) :
    IsTopologicalGroup (TopologicalAbelianization D ⋊[tateAction ρ] G) :=
  SemidirectTop.isTopologicalGroup (continuous_tateAction ρ hD hρ)

omit [TopologicalSpace G] in
/-- `Γ = T ⋊ G` is a topological group. -/
theorem isTopologicalGroup_gamma (hD : IsTopologicallyFinitelyGenerated D) :
    IsTopologicalGroup (Gamma ρ) :=
  SemidirectTop.isTopologicalGroup <|
    (ContinuousAut.continuous_eval
      (isTopologicallyFinitelyGenerated_topologicalAbelianization hD)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

end Topology

end SectionConjecture
