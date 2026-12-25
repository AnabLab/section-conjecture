import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.KrullDimension
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC

/-!
# Line bundles lift along infinitesimal thickenings in dimension one

Let `i : X₀ → X` be a surjective closed immersion into a Noetherian scheme of dimension at most
`1`, for example a square-zero thickening. Every line bundle on `X₀` is the restriction of a line
bundle on `X` (`exists_lineMap_eq`, `picMap_surjective`).

This is usually deduced from the vanishing of `H²(X₀, I)` (Grothendieck vanishing, Stacks Project,
Tag 02UZ, with the obstruction class of Tag 08VR for deformations of modules). We give a direct
argument without cohomology. Lifts are extended over larger and larger opens `W ⊆ X`:

* a line bundle on an affine scheme `V` that is trivial on `V₀` is trivial, by a frame lifting the
  given one, as global sections lift from `V₀` to `V` (`exists_lift_regOn`);
* if `W ≠ X`, there is a small affine open `V`, not contained in `W`, with `V ∩ W` affine, because
  a proper closed subset of a Noetherian scheme of dimension at most `1` is locally the zero set
  of one function near its generic points (`exists_principal_near`). The trivial lift over `V`
  and the lift over `W` are glued along `V ∩ W` by the first point.
-/

open CategoryTheory AlgebraicGeometry Topology OAI.NumberTheory.Transcendence

namespace SectionConjecture.LineBundleLifting

/-- In a Noetherian ring whose primes have height at most `1`, the closed set `V(J)` of a proper
ideal `J` is the zero set of one element `f` on a basic open `D(g)` that meets `V(J)`: near the
generic point of a component of `V(J)` this is the converse of Krull's height theorem. -/
theorem exists_principal_near {A : Type*} [CommRing A] [IsNoetherianRing A]
    (hA : ∀ p : Ideal A, p.IsPrime → p.height ≤ 1) (J : Ideal A) (hJ : J ≠ ⊤) :
    ∃ f g : A, (∃ p : Ideal A, p.IsPrime ∧ J ≤ p ∧ g ∉ p) ∧
      ∀ q : Ideal A, q.IsPrime → g ∉ q → (J ≤ q ↔ f ∈ q) := by
  classical
  obtain ⟨p, hp⟩ := J.nonempty_minimalPrimes hJ
  have hpp : p.IsPrime := hp.1.1
  obtain ⟨s, hs, hcard⟩ := p.exists_finset_card_eq_height_of_isNoetherianRing
  obtain ⟨f, hI⟩ : ∃ f : A, p ∈ (Ideal.span {f}).minimalPrimes := by
    have hc : s.card ≤ 1 := by
      have := hA p hpp
      rw [← hcard] at this
      exact_mod_cast this
    obtain ⟨f, hf⟩ := Finset.card_le_one_iff_subset_singleton.mp hc
    rcases Finset.subset_singleton_iff.mp hf with rfl | rfl
    · exact ⟨0, by simpa using hs⟩
    · exact ⟨f, by simpa using hs⟩
  -- `g` avoids `p` and lies in all other minimal primes of `J` and of `(f)`.
  let S : Finset (Ideal A) :=
    ((J.finite_minimalPrimes_of_isNoetherianRing).toFinset ∪
      ((Ideal.span {f}).finite_minimalPrimes_of_isNoetherianRing).toFinset).erase p
  have hS : ∀ q ∈ S, ¬ q ≤ p := by
    intro q hq hle
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
    rcases Finset.mem_union.mp hq with h | h
    · have h := (Set.Finite.mem_toFinset _).mp h
      exact hne (le_antisymm hle (hp.2 h.1 hle))
    · have h := (Set.Finite.mem_toFinset _).mp h
      exact hne (le_antisymm hle (hI.2 h.1 hle))
  have : ∃ g ∉ p, ∀ q ∈ S, g ∈ q := by
    have h : ¬ S.inf id ≤ p := fun h ↦ by
      obtain ⟨q, hq, hle⟩ := (Ideal.IsPrime.inf_le' hpp).mp h
      exact hS q hq hle
    obtain ⟨g, hg, hgp⟩ := SetLike.not_le_iff_exists.mp h
    exact ⟨g, hgp, fun q hq ↦ (Finset.inf_le hq : S.inf id ≤ q) hg⟩
  obtain ⟨g, hgp, hg⟩ := this
  -- On `D(g)` both `V(J)` and `V(f)` are the closure of `p`.
  have key (K : Ideal A) (hK : p ∈ K.minimalPrimes)
      (hKS : ∀ q ∈ K.minimalPrimes, q ≠ p → q ∈ S) (q : Ideal A) [q.IsPrime] (hgq : g ∉ q) :
      K ≤ q ↔ p ≤ q := by
    refine ⟨fun h ↦ ?_, fun h ↦ hK.1.2.trans h⟩
    obtain ⟨m, hm, hmq⟩ := Ideal.exists_minimalPrimes_le h
    by_cases e : m = p
    · exact e ▸ hmq
    · exact absurd (hmq (hg m (hKS m hm e))) hgq
  refine ⟨f, g, ⟨p, hpp, hp.1.2, hgp⟩, fun q hq hgq ↦ ?_⟩
  rw [key J hp (fun m hm e ↦ ?_) q hgq, ← key _ hI (fun m hm e ↦ ?_) q hgq,
    Ideal.span_singleton_le_iff_mem]
  · exact Finset.mem_erase.mpr ⟨e, Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hm)⟩
  · exact Finset.mem_erase.mpr ⟨e, Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hm)⟩

section Affine

variable {X₀ X : Scheme.{0}} (i : X₀ ⟶ X) [IsClosedImmersion i]

/-- Sections of a line bundle over an affine open lift along a closed immersion. -/
theorem exists_lift_regOn (L : X.Line) {U : X.Opens} (hU : IsAffineOpen U) {t : X₀.Raw}
    (ht : (i.lineMap L).RegOn (i ⁻¹ᵁ U : X₀.Opens) t) :
    ∃ s : X.Raw, L.RegOn U s ∧ ∀ y, i y ∈ U → i.rawMap s y = t y := by
  have hsurj : Function.Surjective (i.map𝒪.appLE (le_refl (i ⁻¹ᵁ U))) := by
    intro b
    obtain ⟨a, ha⟩ := (i.app_surjective U hU) ((X₀.secEquiv _).symm b)
    refine ⟨X.secEquiv U a, ?_⟩
    change i.map𝒪.app U (X.secEquiv U a) = b
    rw [← i.secEquiv_app, ha, RingEquiv.apply_symm_apply]
  have hbc := L.qc.isBC_appLE hU (hU.preimage i) (i.map𝒪.mapLine L) (le_refl (i ⁻¹ᵁ U))
    (fun y _ ↦ i.map𝒪.isBC_mapLine L y)
  have hs : ∀ b, ∃ a, (i.map𝒪.mapLine L).appLE (le_refl (i ⁻¹ᵁ U)) a = b := by
    intro b
    refine hbc.induction (motive := fun b ↦
      ∃ a, (i.map𝒪.mapLine L).appLE (le_refl (i ⁻¹ᵁ U)) a = b) ?_ ?_ b
    · intro c a
      obtain ⟨c, rfl⟩ := hsurj c
      exact ⟨c • a, hbc.map_smul _ _⟩
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, hbc.map_add _ _⟩
  have ht' : (i.lineMap L).toMod.RegOn ((i ⁻¹ᵁ U : X₀.Opens) : Set X₀) t := ht
  obtain ⟨a, ha⟩ := hs ht'.sec
  refine ⟨a.extend, a.regOn_extend, fun y hy ↦ ?_⟩
  have h := congrArg (fun b ↦ b y ⟨hy⟩) ha
  change i.mapOs y (a.extend (i y)) = t y
  rw [a.extend_of_mem hy]
  exact h

end Affine

variable {X₀ X : Scheme.{0}} (i : X₀ ⟶ X)

/-- A lift of the line bundle `L₀` on `X₀` to a line bundle on the open `W` of `X`, given by its
local frames. -/
structure PartialLift (L₀ : X₀.Line) (W : X.Opens) where
  /-- `Frame x u` means that `u` is a frame of the lift near `x`. -/
  Frame : X → X.Rawˣ → Prop
  cover : ∀ x ∈ W, ∃ u, Frame x u
  eventually : ∀ x ∈ W, ∀ u, Frame x u → ∀ᶠ y in 𝓝 x, Frame y u
  compat : ∀ x ∈ W, ∀ u v, Frame x u → Frame x v → X.RegAt x (↑(u⁻¹) * v.val)
  lifts : ∀ y, i y ∈ W → ∀ u, Frame (i y) u → L₀.RegAt y (i.rawMap u)

variable {i} {L₀ : X₀.Line} {W : X.Opens}

/-- The line bundle on an open subscheme `O ⊆ W` given by a partial lift over `W`. -/
def PartialLift.atlas (a : PartialLift i L₀ W) (O : X.Opens) (hO : O ≤ W) :
    LineBundle.Atlas (O : Scheme.{0}).𝒪 where
  Frame z v := ∃ u, a.Frame (O.ι z) u ∧ Units.map O.ι.rawMap.toMonoidHom u = v
  eventually := by
    rintro z _ ⟨u, hu, rfl⟩
    exact (O.ι.continuous.continuousAt.eventually (a.eventually _ (hO z.2) u hu)).mono
      fun _ h ↦ ⟨u, h, rfl⟩
  cover z := by
    obtain ⟨u, hu⟩ := a.cover (O.ι z) (hO z.2)
    exact ⟨_, u, hu, rfl⟩
  compat := by
    rintro z _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    have h := (a.compat _ (hO z.2) u v hu hv).map O.ι z
    rw [map_mul] at h
    exact h.to𝒪

/-- A section `t` of `L₀` over an affine open `O ⊆ W` lifts to a section of a partial lift. -/
theorem PartialLift.exists_section [IsClosedImmersion i] (a : PartialLift i L₀ W) {O : X.Opens}
    (hO : O ≤ W) (hOa : IsAffineOpen O) {t : X₀.Raw} (ht : L₀.RegOn (i ⁻¹ᵁ O : X₀.Opens) t) :
    ∃ s : X.Raw, (∀ x ∈ O, ∀ u, a.Frame x u → X.RegAt x (↑(u⁻¹) * s)) ∧
      ∀ y, i y ∈ O → i.rawMap s y = t y := by
  let j := i ∣_ O
  have hj : j ≫ O.ι = (i ⁻¹ᵁ O).ι ≫ i := morphismRestrict_ι i O
  have : IsClosedImmersion j := inferInstance
  have : IsAffine (O : Scheme.{0}) := hOa
  let N := (a.atlas O hO).line
  let t' := (i ⁻¹ᵁ O).ι.rawMap t
  have ht' : (j.lineMap N).Reg t' := by
    intro z
    have hz : O.ι (j z) = i ((i ⁻¹ᵁ O).ι z) := by
      rw [← Scheme.Hom.comp_apply, hj, Scheme.Hom.comp_apply]
    obtain ⟨u, hu⟩ := a.cover (i ((i ⁻¹ᵁ O).ι z)) (hO z.2)
    have h₁ : N.RegAt (j z) (Units.map O.ι.rawMap.toMonoidHom u).val :=
      (a.atlas O hO).regAt_line ⟨u, hz ▸ hu, rfl⟩
    have h₂ : (j.lineMap N).RegAt z
        (Units.map j.rawMap.toMonoidHom (Units.map O.ι.rawMap.toMonoidHom u)).val :=
      h₁.pull j z
    have e : Units.map j.rawMap.toMonoidHom (Units.map O.ι.rawMap.toMonoidHom u) =
        Units.map (i ⁻¹ᵁ O).ι.rawMap.toMonoidHom (Units.map i.rawMap.toMonoidHom u) := by
      ext1
      change (j.rawMap.comp O.ι.rawMap) u = ((i ⁻¹ᵁ O).ι.rawMap.comp i.rawMap) u
      rw [← Scheme.Hom.comp_rawMap, ← Scheme.Hom.comp_rawMap, hj]
    rw [e] at h₂
    have h₃ : L₀.RegAt ((i ⁻¹ᵁ O).ι z) (Units.map i.rawMap.toMonoidHom u).val :=
      a.lifts _ (hO z.2) u hu
    have h₄ := (h₃.frame_iff'.mp (ht z.2)).map (i ⁻¹ᵁ O).ι z
    rw [map_mul] at h₄
    rw [h₂.frame_iff', ← map_inv]
    exact h₄
  obtain ⟨s', hs', hst⟩ := exists_lift_regOn j N (isAffineOpen_top (O : Scheme.{0}))
    (t := t') (fun z _ ↦ ht' z)
  obtain ⟨s, rfl⟩ := O.ι.rawMap_surjective s'
  refine ⟨s, fun x hx u hu ↦ ?_, fun y hy ↦ ?_⟩
  · let z : O := ⟨x, hx⟩
    have h₁ : N.RegAt z (Units.map O.ι.rawMap.toMonoidHom u).val :=
      (a.atlas O hO).regAt_line ⟨u, hu, rfl⟩
    have h₂ := h₁.frame_iff'.mp (hs' (show z ∈ (⊤ : (O : Scheme.{0}).Opens) from trivial))
    rw [← map_inv] at h₂
    refine (O.ι.regAt_rawMap_iff z _).mp ?_
    rw [map_mul]
    exact h₂
  · let z : (i ⁻¹ᵁ O : X₀.Opens) := ⟨y, hy⟩
    have h := hst z trivial
    have e : j.rawMap (O.ι.rawMap s) = (i ⁻¹ᵁ O).ι.rawMap (i.rawMap s) := by
      change (j.rawMap.comp O.ι.rawMap) s = ((i ⁻¹ᵁ O).ι.rawMap.comp i.rawMap) s
      rw [← Scheme.Hom.comp_rawMap, ← Scheme.Hom.comp_rawMap, hj]
    rw [e] at h
    exact ((i ⁻¹ᵁ O).ι.bijective_mapOs z).1 h

/-- The empty lift. -/
def PartialLift.bot : PartialLift i L₀ ⊥ where
  Frame _ _ := False
  cover _ h := h.elim
  eventually _ h := h.elim
  compat _ h := h.elim
  lifts _ h := h.elim

/-- A partial lift over `W` extends to `W ⊔ V` if `L₀` is trivial over `V` and `V ⊓ W` is
affine. -/
theorem PartialLift.extend [IsClosedImmersion i] [Surjective i] (a : PartialLift i L₀ W)
    {V : X.Opens} (hV : IsAffineOpen (V ⊓ W)) {u₀ : X₀.Rawˣ}
    (hu₀ : L₀.RegOn (i ⁻¹ᵁ V : X₀.Opens) u₀.val) : Nonempty (PartialLift i L₀ (W ⊔ V)) := by
  classical
  obtain ⟨s, hs, hst⟩ := a.exists_section (O := V ⊓ W) inf_le_right hV
    (hu₀.mono fun _ h ↦ h.1)
  -- Any raw lift `w` of `u₀`, corrected to `s` over `V ⊓ W`.
  obtain ⟨w, hw⟩ := i.rawMap_surjective_of_injective i.isClosedEmbedding.injective
    (fun y ↦ i.stalkMap_surjective y) u₀.val
  let g₀ : X.Raw := fun x ↦ if x ∈ V ⊓ W then s x else w x
  have hg₀ : i.rawMap g₀ = u₀.val := by
    funext y
    by_cases hy : i y ∈ V ⊓ W
    · refine Eq.trans ?_ (hst y hy)
      exact congrArg (i.mapOs y) (ite_eq_left hy)
    · refine Eq.trans ?_ (congrFun hw y)
      exact congrArg (i.mapOs y) (ite_eq_right hy)
  have hunit : IsUnit g₀ := Pi.isUnit_iff.mpr fun x ↦ by
    obtain ⟨y, rfl⟩ := i.surjective x
    rw [← i.isUnit_rawMap, hg₀]
    exact LineBundle.isUnit_apply (R := X₀.𝒪) u₀ y
  obtain ⟨g, hg⟩ := hunit
  rw [← hg] at hg₀
  have hgs (x : X) (hx : x ∈ V ⊓ W) (u : X.Rawˣ) (hu : a.Frame x u) :
      X.RegAt x (↑(u⁻¹) * g.val) := by
    refine (hs x hx u hu).congr ?_
    filter_upwards [(V ⊓ W).isOpen.mem_nhds hx] with y hy
    have : g.val y = s y := (congrFun hg y).trans (ite_eq_left hy)
    rw [Pi.mul_apply, Pi.mul_apply, this]
  -- `u⁻¹ v` is regular if and only if `v⁻¹ u` is.
  have hsymm {x : X} {u v : X.Rawˣ} (h : X.RegAt x (↑(u⁻¹) * v.val)) :
      X.RegAt x (↑(v⁻¹) * u.val) := by
    have h' : X.RegAt x (u⁻¹ * v : X.Rawˣ).val := h
    have := h'.units_inv
    rwa [mul_inv_rev, inv_inv] at this
  have htrans {x : X} {u v w : X.Rawˣ} (h : X.RegAt x (↑(u⁻¹) * v.val))
      (h' : X.RegAt x (↑(v⁻¹) * w.val)) : X.RegAt x (↑(u⁻¹) * w.val) := by
    have := h.mul h'
    rwa [mul_assoc, Units.mul_inv_cancel_left] at this
  refine ⟨{
    Frame := fun x u ↦ (x ∈ W ∧ a.Frame x u) ∨ (x ∈ V ∧ X.RegAt x (↑(g⁻¹) * u.val))
    cover := ?_
    eventually := ?_
    compat := ?_
    lifts := ?_ }⟩
  · rintro x (hx | hx)
    · obtain ⟨u, hu⟩ := a.cover x hx
      exact ⟨u, .inl ⟨hx, hu⟩⟩
    · exact ⟨g, .inr ⟨hx, by rw [Units.inv_mul]; exact X.regAt_one x⟩⟩
  · rintro x - u (⟨hx, hu⟩ | ⟨hx, hu⟩)
    · filter_upwards [W.isOpen.mem_nhds hx, a.eventually x hx u hu] with y h₁ h₂
      exact .inl ⟨h₁, h₂⟩
    · filter_upwards [V.isOpen.mem_nhds hx, hu.eventually] with y h₁ h₂
      exact .inr ⟨h₁, h₂⟩
  · rintro x - u v (⟨hx, hu⟩ | ⟨hx, hu⟩) (⟨hx', hv⟩ | ⟨hx', hv⟩)
    · exact a.compat x hx u v hu hv
    · exact htrans (hgs x ⟨hx', hx⟩ u hu) hv
    · exact htrans (hsymm hu) (hsymm (hgs x ⟨hx, hx'⟩ v hv))
    · exact htrans (hsymm hu) hv
  · rintro y - u (⟨hx, hu⟩ | ⟨hx, hu⟩)
    · exact a.lifts y hx u hu
    · have h := (hu₀ hx).left_mul' (hu.map i y)
      rwa [map_mul, mul_right_comm, ← hg₀, ← map_mul, Units.inv_mul, map_one, one_mul] at h

/-- Near some point outside `W ≠ X`, in a Noetherian scheme of dimension at most `1`, there are
arbitrarily small affine opens `V` with `V ⊓ W` affine. -/
theorem exists_affine_inter [IsLocallyNoetherian X] (hdim : topologicalKrullDim X ≤ 1)
    {V₀ : X.Opens} (hV₀ : IsAffineOpen V₀) (h : ¬ V₀ ≤ W) :
    ∃ V ≤ V₀, ¬ V ≤ W ∧ IsAffineOpen (V ⊓ W) := by
  let A := Γ(X, V₀)
  let φ := hV₀.fromSpec
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨V₀, hV₀⟩
  have hA (p : Ideal A) (_ : p.IsPrime) : p.height ≤ 1 := by
    have h₁ : ringKrullDim A ≤ 1 := by
      rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      exact (φ.isOpenEmbedding.isInducing.topologicalKrullDim_le).trans hdim
    exact_mod_cast p.height_le_ringKrullDim_of_isPrime.trans h₁
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
    ((φ ⁻¹ᵁ W).isOpen.isClosed_compl)
  have hW (q : PrimeSpectrum A) : φ q ∈ W ↔ ¬ J ≤ q.asIdeal := by
    have : ¬ φ q ∈ W ↔ J ≤ q.asIdeal := Set.ext_iff.mp hJ q
    exact (not_iff_comm.mp this).symm
  have hmem (q : PrimeSpectrum A) (f : A) : φ q ∈ X.basicOpen f ↔ f ∉ q.asIdeal := by
    have := congrArg (q ∈ ·) (hV₀.fromSpec_preimage_basicOpen f)
    exact this.to_iff
  have hsurj {x : X} (hx : x ∈ V₀) : ∃ q : PrimeSpectrum A, φ q = x := by
    have : x ∈ Set.range φ := by rw [hV₀.range_fromSpec]; exact hx
    exact this
  have hJt : J ≠ ⊤ := by
    rintro rfl
    refine h fun x hx ↦ ?_
    obtain ⟨q, rfl⟩ := hsurj hx
    exact (hW q).mpr fun h ↦ q.2.ne_top (top_le_iff.mp h)
  obtain ⟨f, g, ⟨p, hp, hJp, hgp⟩, hfg⟩ := exists_principal_near hA J hJt
  refine ⟨X.basicOpen g, X.basicOpen_le g, fun hle ↦ ?_, ?_⟩
  · exact (hW ⟨p, hp⟩).mp (hle ((hmem ⟨p, hp⟩ g).mpr hgp)) hJp
  · have : X.basicOpen g ⊓ W = X.basicOpen (g * f) := by
      rw [X.basicOpen_mul]
      ext x
      refine and_congr_right fun hx ↦ ?_
      obtain ⟨q, rfl⟩ := hsurj (X.basicOpen_le g hx)
      exact (hW q).trans ((not_congr (hfg q.asIdeal q.2 ((hmem q g).mp hx))).trans
        (hmem q f).symm)
    rw [this]
    exact hV₀.basicOpen _

/-- **Line bundles lift in dimension one.** -/
theorem exists_lineMap_eq [IsClosedImmersion i] [Surjective i] [IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 1) (L₀ : X₀.Line) : ∃ L : X.Line, i.lineMap L = L₀ := by
  obtain ⟨W, hW⟩ : ∃ W : X.Opens, Maximal (fun W ↦ Nonempty (PartialLift i L₀ W)) W :=
    exists_maximal_of_wellFoundedGT _ ⟨⊥, ⟨.bot⟩⟩
  obtain ⟨a⟩ := hW.prop
  have htop : W = ⊤ := by
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x, x ∉ W := by
      by_contra! h
      exact hne (top_le_iff.mp fun x _ ↦ h x)
    obtain ⟨y, rfl⟩ := i.surjective x
    obtain ⟨u₀, hu₀⟩ := L₀.exists_frame' y
    obtain ⟨N, hyN, hN⟩ := hu₀.exists_regOn
    obtain ⟨M, hM, hMN⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp N.isOpen
    obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hyV, hVM⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show i y ∈ M from (Set.ext_iff.mp hMN y).mpr hyN) hM
    obtain ⟨V, hV, hVW, haff⟩ := exists_affine_inter (W := W) hdim hV₀ fun h ↦ hx (h hyV)
    obtain ⟨b⟩ := a.extend haff (u₀ := u₀)
      (hN.mono fun z hz ↦ (Set.ext_iff.mp hMN z).mp (hVM (hV hz)))
    exact hVW (le_sup_right.trans (hW.le_of_ge ⟨b⟩ le_sup_left))
  subst htop
  let A : LineBundle.Atlas X.𝒪 :=
    { Frame := a.Frame
      eventually := fun h ↦ a.eventually _ trivial _ h
      cover := fun x ↦ a.cover x trivial
      compat := fun h h' ↦ (a.compat _ trivial _ _ h h').to𝒪 }
  refine ⟨A.line, LineBundle.ext_frame fun y ↦ ?_⟩
  obtain ⟨u, hu⟩ := a.cover (i y) trivial
  exact ⟨Units.map i.rawMap.toMonoidHom u, (A.regAt_line hu).pull i y, a.lifts y trivial u hu⟩

/-- **The Picard group of a Noetherian scheme of dimension at most `1` surjects onto that of a
closed subscheme with the same points.** -/
theorem picMap_surjective (i : X₀ ⟶ X) [IsClosedImmersion i] [Surjective i] [IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 1) : Function.Surjective i.picMap := by
  intro c
  obtain ⟨L₀, rfl⟩ := X₀.pic_surjective c
  obtain ⟨L, rfl⟩ := exists_lineMap_eq (i := i) hdim L₀
  exact ⟨X.pic L, i.picMap_pic L⟩

end SectionConjecture.LineBundleLifting
