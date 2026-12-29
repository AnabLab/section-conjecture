import OAI.NumberTheory.Transcendence.Geo.Limit.Local
import OAI.NumberTheory.Transcendence.Geo.Limit.Rings
import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen

/-!
# Regular functions on an inverse limit

On a quasi-compact open of a good tower, a regular function comes from a finite stage.
For functions already given at a finite stage, equality on the limit holds at a later stage.
We express both statements for families of germs, by passing to the ring of global sections
of the restricted tower.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence.Spread

namespace SectionConjecture.RelPic.LineDescent

variable {X Y : Scheme.{0}}

private lemma rawOf_map (f : X ⟶ Y) (a : Γ(Y, ⊤)) :
    f.rawMap (Y.rawOf ⊤ a) = X.rawOf ⊤ (f.appTop a) := by
  funext x
  rw [f.rawMap_apply, Y.rawOf_apply a (show f x ∈ (⊤ : Y.Opens) from trivial),
    X.rawOf_apply _ (show x ∈ (⊤ : X.Opens) from trivial)]
  exact f.mapOs_germOs ⊤ x trivial a

private lemma rawOf_injective : Function.Injective (X.rawOf ⊤) := by
  intro a b h
  apply X.germOs_ext
  intro x hx
  rw [← X.rawOf_apply a hx, ← X.rawOf_apply b hx, h]

private lemma regOn_iff {U : X.Opens} {s : X.Raw} :
    X.RegOn U s ↔ U.toScheme.RegOn (⊤ : U.toScheme.Opens) (U.ι.rawMap s) := by
  constructor
  · exact fun h x _ ↦ (U.ι.regAt_rawMap_iff x s).mpr (h (U.ι x) x.2)
  · exact fun h x hx ↦ (U.ι.regAt_rawMap_iff ⟨x, hx⟩ s).mp (h _ trivial)

private lemma exists_section {U : X.Opens} {s : X.Raw} (h : X.RegOn U s) :
    ∃ a : Γ(U.toScheme, ⊤), U.ι.rawMap s = U.toScheme.rawOf ⊤ a := by
  obtain ⟨a, ha⟩ := (regOn_iff.mp h).exists_section
  refine ⟨a, funext fun x ↦ ?_⟩
  exact (ha x trivial).symm.trans (U.toScheme.rawOf_apply a (x := x) trivial).symm

private lemma restrict_eq_iff {U : X.Opens} {s t : X.Raw} :
    U.ι.rawMap s = U.ι.rawMap t ↔ ∀ x ∈ U, s x = t x := by
  constructor
  · intro h x hx
    exact (U.ι.bijective_mapOs ⟨x, hx⟩).injective (congrFun h ⟨x, hx⟩)
  · intro h
    exact funext fun x ↦ congrArg (U.ι.mapOs x) (h (U.ι x) x.2)

variable {I : Type} [Preorder I] [OrderTop I] [Stages I] {S : Tower I} [S.Good]
  {U : ∀ i, (S.obj i).Opens}

omit [S.Good] [Stages I] [OrderTop I] in
private lemma restrict_map (hU : S.OpenFamily U) {i j : I} (e : i ≤ j) (s : (S.obj i).Raw) :
    (U j).ι.rawMap ((S.map e).rawMap s) =
      (hU.tower.map e).rawMap ((U i).ι.rawMap s) := by
  have he := (hU.cartesian e).w
  simpa only [Scheme.Hom.comp_rawMap, RingHom.comp_apply] using
    congrArg (fun f ↦ Scheme.Hom.rawMap f s) he.symm

/-- Lift a regular function on a quasi-compact open of the limit to a finite stage. -/
theorem descends_raw (hU : S.OpenFamily U) (hc : ∀ i, IsCompact (U i : Set (S.obj i)))
    {s : (S.obj ⊤).Raw} (hs : (S.obj ⊤).RegOn (U ⊤) s) :
    ∀ᶠ i in stages I, ∃ t : (S.obj i).Raw, (S.obj i).RegOn (U i) t ∧
      ∀ x ∈ U ⊤, (S.map le_top).rawMap t x = s x := by
  have := hU.good hc
  obtain ⟨a, ha⟩ := exists_section hs
  filter_upwards [hU.tower.gamma.eventually_lift a] with i hi
  obtain ⟨b, hb⟩ := hi
  obtain ⟨t, ht⟩ := (U i).ι.rawMap_surjective ((U i).toScheme.rawOf ⊤ b)
  refine ⟨t, regOn_iff.mpr (ht.symm ▸ (U i).toScheme.regOn_rawOf ⊤ b), restrict_eq_iff.mp ?_⟩
  erw [restrict_map hU, ht, rawOf_map, ha]
  exact congrArg ((U ⊤).toScheme.rawOf ⊤) hb

/-- Equality on the limit implies equality at a finite stage. -/
theorem eventually_raw_eq (hU : S.OpenFamily U) (hc : ∀ i, IsCompact (U i : Set (S.obj i)))
    {i : I} (hi : i ≠ ⊤) {s t : (S.obj i).Raw}
    (hs : (S.obj i).RegOn (U i) s) (ht : (S.obj i).RegOn (U i) t)
    (he : ∀ x ∈ U ⊤, (S.map le_top).rawMap s x = (S.map le_top).rawMap t x) :
    ∀ᶠ j in stages I, ∀ e : i ≤ j, ∀ x ∈ U j, (S.map e).rawMap s x = (S.map e).rawMap t x := by
  have := hU.good hc
  obtain ⟨a, ha⟩ := exists_section hs
  obtain ⟨b, hb⟩ := exists_section ht
  have h := restrict_eq_iff.mpr he
  erw [restrict_map hU, restrict_map hU, ha, hb, rawOf_map, rawOf_map] at h
  filter_upwards [hU.tower.gamma.eventually_eq hi (a := a) (b := b) (rawOf_injective h)]
    with j hj e
  apply restrict_eq_iff.mp
  erw [restrict_map hU, restrict_map hU, ha, hb, rawOf_map, rawOf_map]
  exact congrArg ((U j).toScheme.rawOf ⊤) hj.choose_spec

end SectionConjecture.RelPic.LineDescent
