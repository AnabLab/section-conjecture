import SectionConjecture.Standard.GenusConstancy
import SectionConjecture.Standard.Jacobian
import SectionConjecture.Standard.ReducedCurveH1
import SectionConjecture.Standard.ProperGlobalSections
import SectionConjecture.Standard.ReducedCurveTree
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.DownSlice
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Rep
import SectionConjecture.Curves.Places
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# `Pic⁰` of a reduced curve and the genera of its components (N2 of the split of S1)

Let `X` be a reduced connected proper curve over an algebraically closed field `κ`, and
`ν_v : C_v → X` the normalizations of its irreducible components. The split of S1 (#1977) by
normal models uses these facts:

* N2a `ReducedCurve.sum_h1_le` (`Standard/ReducedCurve.lean`): `Σ_v h¹(𝒪_{C_v}) ≤ h¹(𝒪_X)`;
* N2b `ReducedCurve.exists_picZero_splitting`: if equality holds, pulling back along the `ν_v`
  identifies `Pic⁰(X)` with `∏_v Pic⁰(C_v)`, with sections `ψ_v`, compatibly with automorphisms
  of `X` that fix a component;
* N9 `ReducedCurve.euler_eq_one_sub_h1`: `χ(𝒪_X) = 1 − h¹(𝒪_X)`;
* N10 `SmoothProjCurve.euler_eq_one_sub_genus`: `χ(𝒪_C) = 1 − g` for a smooth projective curve
  `C` whose function field has genus `g`.

`X` is the special fibre of a normal model of `D_E` whose components are the valuations `w_i`;
equality holds by the constancy of the Euler characteristic and `Σ g(κ(w_i)) = g`.

N2b is proved here. If equality holds, `X` is a tree of smooth curves (`ReducedCurve.isTree` in
`Standard/ReducedCurveTree.lean`), and for a tree of smooth curves:
* `IsTree.existsUnique_line`: a line bundle on `X × T` is a tuple of line bundles on the `C_v × T`;
* `IsTree.neutral`, `IsTree.algTrivial_iff`: it is algebraically trivial on the fibres if and only
  if the line bundles on the `C_v × T` are;
* `IsTree.exists_representsZero`: `Pic⁰(X)` is representable, by the product of the `Pic⁰(C_v)`.
-/

noncomputable section

namespace SectionConjecture.ReducedCurve

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

variable {κ : Type} [Field κ] {X : SchFT κ} {V : Type} [Fintype V] {C : V → SmoothProjCurve κ}

/-! ### Line bundles on trees of smooth curves -/

section Tree

open PicCore

variable {k : Type} [Field k] {X Y : SchFT k} {T : Over (Sp k)}

private lemma restrictLine_twist (f : Y ⟶ X) (N : T.left.Pic) :
    restrictLine f (twist X N) = twist Y N := by
  simp only [restrictLine, twist, Scheme.Hom.picMap_picMap, restrictObj_snd]

/-- Normalizing after restriction removes any earlier twist from the parameter scheme. -/
lemma normalize_restrictLine_normalize (y : star k ⟶ Y) (x : star k ⟶ X) (f : Y ⟶ X)
    (L : Lines X T) :
    normalize y (restrictLine f (normalize x L)) = normalize y (restrictLine f L) := by
  rw [normalize_apply x, map_sub, restrictLine_twist, map_sub, normalize_twist, sub_zero]

/-- Only the last choice of normalization point matters. -/
lemma normalize_normalize (x x' : star k ⟶ X) (L : Lines X T) :
    normalize x (normalize x' L) = normalize x L := by
  rw [normalize_apply x', map_sub, normalize_twist, sub_zero]

/-- The family of line bundles that is `L` on `C_v × T` and trivial on the other `C_w × T`. -/
private def singleLine {V : Type} [DecidableEq V] {C : V → SmoothProjCurve k} (v : V)
    (L : Lines (C v).toSFT T) : ∀ w, Lines (C w).toSFT T :=
  Pi.single v L

private lemma singleLine_same {V : Type} [DecidableEq V] {C : V → SmoothProjCurve k} (v : V)
    (L : Lines (C v).toSFT T) : singleLine v L v = L :=
  Pi.single_eq_same (M := fun w => Lines (C w).toSFT T) v L

private lemma singleLine_of_ne {V : Type} [DecidableEq V] {C : V → SmoothProjCurve k} {v w : V}
    (h : w ≠ v) (L : Lines (C v).toSFT T) : singleLine v L w = 0 :=
  Pi.single_eq_of_ne (M := fun w => Lines (C w).toSFT T) h L

private lemma based_singleLine {V : Type} [DecidableEq V] {C : V → SmoothProjCurve k}
    (y : ∀ v, star k ⟶ (C v).toSFT) {v : V} {L : Lines (C v).toSFT T}
    (h : Based (C v).toSFT (y v) L) (w : V) : Based (C w).toSFT (y w) (singleLine v L w) := by
  by_cases hw : w = v
  · subst hw; rwa [singleLine_same]
  · rw [singleLine_of_ne hw]; exact map_zero _

private lemma specialize_singleLine {V : Type} [DecidableEq V] {C : V → SmoothProjCurve k}
    {T' : Over (Sp k)} (g : T' ⟶ T) (v w : V) (L : Lines (C v).toSFT T) :
    specializeLine _ g (singleLine v L w) = singleLine v (specializeLine _ g L) w := by
  by_cases hw : w = v
  · subst hw; rw [singleLine_same, singleLine_same]
  · rw [singleLine_of_ne hw, singleLine_of_ne hw, map_zero]

private lemma specialize_toOver_comp {A B D : SchFT k} (g : A ⟶ B) (g' : B ⟶ D)
    (Q : Lines X (PicCore.over D)) : specializeLine X (toOver (g ≫ g')) Q =
      specializeLine X (toOver g) (specializeLine X (toOver g') Q) := by
  change specializeLine X (toOver g ≫ toOver g') Q = _
  rw [specializeLine_specializeLine]

private lemma specialize_add {A D : AGp (Sp k)} {x : star k ⟶ X} {P : Lines X (PicCore.over D.alg)}
    (r : RepresentsZero X x D P) (g g' : A ⟶ D) : specializeLine X (toOver (g + g').alg) P =
      specializeLine X (toOver g.alg) P + specializeLine X (toOver g'.alg) P := by
  rw [AGp.add_alg, specialize_toOver_comp, r.add, map_add, ← specialize_toOver_comp,
    ← specialize_toOver_comp, SFT.pair_fst, SFT.pair_snd]

private lemma specialize_sum {A D : AGp (Sp k)} {x : star k ⟶ X} {P : Lines X (PicCore.over D.alg)}
    (r : RepresentsZero X x D P) {V : Type} (S : Finset V) (g : V → (A ⟶ D)) :
    specializeLine X (toOver (∑ v ∈ S, g v).alg) P =
      ∑ v ∈ S, specializeLine X (toOver (g v).alg) P :=
  map_sum (AddMonoidHom.mk' (fun g : A ⟶ D => specializeLine X (toOver g.alg) P)
    (specialize_add r)) g S

private lemma specialize_zero {A D : AGp (Sp k)} {x : star k ⟶ X} {P : Lines X (PicCore.over D.alg)}
    (r : RepresentsZero X x D P) : specializeLine X (toOver (0 : A ⟶ D).alg) P = 0 :=
  map_zero (AddMonoidHom.mk' (fun g : A ⟶ D => specializeLine X (toOver g.alg) P)
    (specialize_add r))

private lemma specialize_id {D : AGp (Sp k)} (Q : Lines X (PicCore.over D.alg)) :
    specializeLine X (toOver (𝟙 D : D ⟶ D).alg) Q = Q := by
  rw [AGp.id_alg]
  exact specializeLine_id _

/-- **Line bundles on a tree of smooth curves** `X` with components `C_v`, in families: for a
scheme `T` over `κ`, a line bundle on `X × T` that is trivial along `x × T` is the same as a family
of line bundles on the `C_v × T`, trivial along the `y_v × T`. Here `M` goes to the pullbacks
`ν_v^* M`, twisted by line bundles from `T` so that they are trivial along `y_v × T`. -/
theorem IsTree.existsUnique_line {V : Type} {C : V → SmoothProjCurve k}
    {ν : ∀ v, (C v).toSFT ⟶ X} (h : IsTree X V C ν) (x : star k ⟶ X)
    (y : ∀ v, star k ⟶ (C v).toSFT) (L : ∀ v, Lines (C v).toSFT T)
    (hL : ∀ v, Based (C v).toSFT (y v) (L v)) :
    ∃! M : Lines X T, Based X x M ∧ ∀ v, normalize (y v) (restrictLine (ν v) M) = L v := by
  induction h with
  | @single X V C ν v₀ hV h =>
    refine ⟨normalize x (restrictLine (inv (ν v₀)) (L v₀)), ⟨based_normalize _ _, fun v => ?_⟩, ?_⟩
    · obtain rfl := hV v
      rw [normalize_restrictLine_normalize, restrictLine_restrictLine, IsIso.hom_inv_id,
        restrictLine_id, (hL _).normalize_eq]
    · rintro M ⟨hM, hM'⟩
      rw [← hM' v₀, normalize_restrictLine_normalize, restrictLine_restrictLine,
        IsIso.inv_hom_id, restrictLine_id, hM.normalize_eq]
  | @union X X' V C ν v₀ i' ν' p' p _ _ comp _ _ cover sq ih =>
    obtain ⟨M', ⟨hM', hMv⟩, hu'⟩ := ih p' (fun v => y v) (fun v => L v) fun v => hL v
    obtain ⟨M₀, ⟨h₁, h₂⟩, hu⟩ := existsUnique_line_of_union i' (ν v₀) cover p' p sq M'
      (normalize p (L v₀)) hM' (based_normalize _ _)
    have hp : p' ≫ i' = p ≫ ν v₀ := SFT.Hom.ext sq.w
    refine ⟨normalize x M₀, ⟨based_normalize _ _, fun v => ?_⟩, ?_⟩
    · rw [normalize_restrictLine_normalize]
      by_cases hv : v = v₀
      · subst hv
        rw [h₂, normalize_normalize, (hL _).normalize_eq]
      · rw [← comp ⟨v, hv⟩, ← restrictLine_restrictLine, h₁]
        exact hMv ⟨v, hv⟩
    · rintro N ⟨hN, hNv⟩
      have e : normalize (p' ≫ i') N = M₀ := hu _ ⟨hu' _ ⟨Based.restrict rfl (based_normalize _ _),
        fun v => ?_⟩, ?_⟩
      · rw [← e, normalize_normalize, hN.normalize_eq]
      · rw [restrictLine_restrictLine, comp, normalize_restrictLine_normalize, hNv]
      · rw [← (Based.restrict hp.symm (based_normalize _ _)).normalize_eq,
          normalize_restrictLine_normalize, ← hNv v₀, normalize_normalize]

private lemma IsTree.ext_line {V : Type} {C : V → SmoothProjCurve k} {ν : ∀ v, (C v).toSFT ⟶ X}
    (h : IsTree X V C ν) (x : star k ⟶ X) (y : ∀ v, star k ⟶ (C v).toSFT) {M M' : Lines X T}
    (hM : Based X x M) (hM' : Based X x M')
    (e : ∀ v, normalize (y v) (restrictLine (ν v) M) = normalize (y v) (restrictLine (ν v) M')) :
    M = M' :=
  (h.existsUnique_line x y (fun v => normalize (y v) (restrictLine (ν v) M'))
    fun _ => based_normalize _ _).unique ⟨hM, e⟩ ⟨hM', fun _ => rfl⟩

/-- A family of line bundles on a tree of smooth curves is algebraically trivial on the geometric
fibres if its restrictions to the components are. -/
theorem IsTree.neutral {V : Type} [Finite V] {C : V → SmoothProjCurve k}
    {ν : ∀ v, (C v).toSFT ⟶ X} (h : IsTree X V C ν) (x : star k ⟶ X)
    (y : ∀ v, star k ⟶ (C v).toSFT) {M : Lines X T}
    (hM : ∀ v, Neutral (C v).toSFT (restrictLine (ν v) M)) : Neutral X M := by
  classical
  have := Fintype.ofFinite V
  intro K _ _ i t
  have hK : Unique (Over.mk i).left := inferInstanceAs (Unique (Sp K))
  -- Over a field all line bundles are trivial along the base points.
  have hb {Y : SchFT k} (y : star k ⟶ Y) (L : Lines Y (Over.mk i)) : normalize y L = L :=
    (based_of_unique L).normalize_eq
  let N := specializeLine X t M
  let A (L : Lines X (Over.mk i)) : Prop := AlgTrivial (X.baseChange i) (fiberEquiv (X.cart i) L)
  -- The class with restriction `ν_v^* N` to `C_v` and `0` to the other components.
  have key (v) : ∃ G, A G ∧ ∀ w, restrictLine (ν w) G = singleLine v (restrictLine (ν v) N) w := by
    have hv : AlgTrivial _ (fiberEquiv ((C v).toSFT.cart i) (restrictLine (ν v) N)) := by
      have := hM v i t
      rw [specialize_restrict] at this
      rwa [← fiber_id, fiber_cart, specializeLine_id]
    obtain ⟨Y, hY, F, s, s', hs, hs'⟩ := algTrivial_iff.mp hv
    obtain ⟨F₀, rfl⟩ := (promote ((C v).toSFT.cart i) (PicCore.over Y)).surjective F
    rw [atRat_promote, ← fiberEquiv_specialize] at hs hs'
    obtain ⟨G, ⟨-, hG⟩, -⟩ := h.existsUnique_line x y
      (singleLine v (normalize (y v) F₀))
      (based_singleLine y (based_normalize _ _))
    have hr (g : Over.mk i ⟶ down i (PicCore.over Y)) (w) :
        restrictLine (ν w) (specializeLine X g G) = singleLine v (specializeLine _ g F₀) w := by
      rw [← hb (y w) (restrictLine _ _), ← specialize_restrict, ← specialize_normalize, hG]
      by_cases hw : w = v
      · subst hw; rw [singleLine_same, singleLine_same, specialize_normalize, hb]
      · rw [singleLine_of_ne hw, singleLine_of_ne hw, map_zero]
    refine ⟨specializeLine X (downPoint i s) G, algTrivial_iff.mpr
      ⟨Y, hY, promote (X.cart i) (PicCore.over Y) G, s, s', ?_, ?_⟩, ?_⟩
    · rw [atRat_promote, ← fiberEquiv_specialize]
    · rw [atRat_promote, ← fiberEquiv_specialize]
      have h0 : specializeLine _ (downPoint i s') F₀ = 0 := (map_eq_zero_iff _
        (fiberEquiv ((C v).toSFT.cart i)).injective).mp hs'
      have hz := (h.existsUnique_line (T := Over.mk i) x y 0 fun w => map_zero _).unique
        (y₁ := specializeLine X (downPoint i s') G) (y₂ := 0)
        ⟨based_of_unique _, fun w => by
          rw [hb, hr, h0, singleLine, Pi.single_zero]⟩
        ⟨based_of_unique _, fun w => by rw [map_zero, map_zero]; rfl⟩
      rw [hz, map_zero]
    · intro w
      rw [hr, (fiberEquiv ((C v).toSFT.cart i)).injective hs]
  choose G hGA hG using key
  have hsum : N = ∑ v, G v := (h.existsUnique_line (T := Over.mk i) x y
    (fun w => restrictLine (ν w) N) fun w => based_of_unique _).unique
      ⟨based_of_unique _, fun w => hb _ _⟩ ⟨based_of_unique _, fun w => by
        rw [hb, map_sum, Finset.sum_eq_single w (fun v _ hv => by
          rw [hG, singleLine_of_ne hv.symm]) fun hw => absurd (Finset.mem_univ w) hw, hG,
          singleLine_same]⟩
  suffices hA : A N by
    change AlgTrivial _ _ at hA
    rwa [← fiber_id, fiber_cart, specializeLine_id] at hA
  rw [hsum]
  refine Finset.sum_induction _ A (fun a b ha hb => ?_) ?_ fun v _ => hGA v
  · change AlgTrivial _ _
    rw [map_add]
    exact AlgTrivial.add ha hb
  · change AlgTrivial _ _
    rw [map_zero]
    exact algTrivial_zero

/-- A smooth projective curve over an algebraically closed field has a rational point. -/
theorem exists_star [IsAlgClosed k] (C : SmoothProjCurve k) : Nonempty (star k ⟶ C.toSFT) := by
  have : IsIntegral C.toOver.left :=
    GeometricallyIntegral.geometrically_isIntegral (𝟙 (Spec (.of k))) (𝟙 C.toOver.left)
      C.toOver.hom (.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩)
  have : Nonempty C.toSFT.X := inferInstanceAs (Nonempty C.toOver.left)
  obtain ⟨p⟩ := C.toSFT.denseRange_ratPt.nonempty_iff.mpr this
  exact ⟨SFT.Hom.mk p.val.hom ((congrArg Scheme.pt.hom p.2).trans Sp.map_id)⟩

/-- On a tree of smooth curves over an algebraically closed field, a line bundle is algebraically
trivial if and only if its pullbacks to the components are. -/
theorem IsTree.algTrivial_iff [IsAlgClosed k] {V : Type} [Finite V] {C : V → SmoothProjCurve k}
    {ν : ∀ v, (C v).toSFT ⟶ X} (h : IsTree X V C ν) (x : star k ⟶ X)
    (y : ∀ v, star k ⟶ (C v).toSFT) (p : X.X.Pic) :
    AlgTrivial X p ↔ ∀ v, AlgTrivial (C v).toSFT ((ν v).hom.picMap p) := by
  refine ⟨fun hp v => hp.pull (ν v), fun hp => ?_⟩
  obtain ⟨L, rfl⟩ := (fiberEquiv (.id X)).surjective p
  refine (neutral_field_iff (.id X) L).mp (h.neutral x y fun v => ?_)
  refine (neutral_field_iff (.id (C v).toSFT) _).mpr ?_
  have hc : (SFT.Cart.id (C v).toSFT).Comm (.id X) (ν v) (ν v) := by
    simp [SFT.Cart.Comm]
  rw [← fiber_id, fiber_restrict hc]
  exact hp v

/-- `Pic⁰` of a smooth projective curve with a rational point is representable. -/
private lemma exists_representsZero_curve (C : SmoothProjCurve k) (y : star k ⟶ C.toSFT) :
    ∃ (D : AGp (Sp k)) (P : Lines C.toSFT (PicCore.over D.alg)), RepresentsZero C.toSFT y D P := by
  have : IsIntegral C.toOver.left :=
    GeometricallyIntegral.geometrically_isIntegral (𝟙 (Spec (.of k))) (𝟙 C.toOver.left)
      C.toOver.hom (.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩)
  have : ConnectedSpace (C.toSFT.π.fiber (IsLocalRing.closedPoint k)) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  have : Smooth C.toSFT.π := C.smooth
  have : IsProper C.toSFT.π := C.proper
  have : SmoothOfRelativeDimension 1 C.toSFT.π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨C.smooth, fun x => by
      exact_mod_cast (C.toOver.hom.rdim_eq_dim x).trans C.dim_eq_one⟩
  have : IsProjective C.toSFT.π :=
    PeriodRelations.Proper.Curve.projective C.toSFT.π y.hom y.over
  obtain ⟨D, P, -, -, r⟩ := Picard.exists_rep C.toSFT y
  exact ⟨D, P, r⟩

open PeriodRelations.ModularPeriods in
/-- **`Pic⁰` of a tree of smooth curves is representable**: it is the product of the `Pic⁰(C_v)`. -/
theorem IsTree.exists_representsZero {V : Type} [Finite V] {C : V → SmoothProjCurve k}
    {ν : ∀ v, (C v).toSFT ⟶ X} (h : IsTree X V C ν) (x : star k ⟶ X)
    (y : ∀ v, star k ⟶ (C v).toSFT) :
    ∃ (D : AGp (Sp k)) (P : Lines X (PicCore.over D.alg)), RepresentsZero X x D P := by
  have h₀ := h
  have hfin : Finite V := inferInstance
  induction h with
  | @single X V C ν v₀ hV h =>
    obtain ⟨D, P, r⟩ := exists_representsZero_curve (C v₀) (x ≫ inv (ν v₀))
    have e {T : Over (Sp k)} (L : Lines X T) :
        restrictLine (inv (ν v₀)) (restrictLine (ν v₀) L) = L := by
      rw [restrictLine_restrictLine, IsIso.inv_hom_id, restrictLine_id]
    have e' {T : Over (Sp k)} (L : Lines (C v₀).toSFT T) :
        restrictLine (ν v₀) (restrictLine (inv (ν v₀)) L) = L := by
      rw [restrictLine_restrictLine, IsIso.hom_inv_id, restrictLine_id]
    refine ⟨D, restrictLine (inv (ν v₀)) P, Neutral.restrict r.neutral _, r.based.restrict rfl,
      fun L hL hLx => ?_, ?_⟩
    · obtain ⟨f, hf, hu⟩ := r.universal (restrictLine (ν v₀) L) (Neutral.restrict hL _)
        (hLx.restrict (by simp))
      exact ⟨f, by change specializeLine X f _ = L; rw [specialize_restrict, hf, e], fun g hg =>
        hu g (by change specializeLine X g _ = L at hg; rw [← hg, specialize_restrict, e'])⟩
    · rw [specialize_restrict, specialize_restrict, specialize_restrict, r.add, map_add]
  | @union X X' V C ν v₀ i' ν' p' p tree _ comp _ _ cover sq ih =>
    obtain ⟨D', P', r'⟩ := ih p' (fun v => y v) tree inferInstance
    obtain ⟨D'', P'', r''⟩ := exists_representsZero_curve (C v₀) p
    let D := D'.prod D''
    have hp : p' ≫ i' = p ≫ ν v₀ := SFT.Hom.ext sq.w
    obtain ⟨M, ⟨h₁, h₂⟩, -⟩ := existsUnique_line_of_union i' (ν v₀) cover p' p sq
      (specializeLine X' (toOver (D'.fst D'').alg) P')
      (specializeLine (C v₀).toSFT (toOver (D'.snd D'').alg) P'')
      (r'.based.specialize _) (r''.based.specialize _)
    -- A based family is determined by its normalized restrictions to `X'` and `C_{v₀}`.
    have ext {T : Over (Sp k)} {L L' : Lines X T} (hL : Based X x L) (hL' : Based X x L')
        (e' : normalize p' (restrictLine i' L) = normalize p' (restrictLine i' L'))
        (e'' : normalize p (restrictLine (ν v₀) L) = normalize p (restrictLine (ν v₀) L')) :
        L = L' := by
      refine h₀.ext_line x y hL hL' fun v => ?_
      by_cases hv : v = v₀
      · subst hv
        rw [← normalize_normalize _ p, e'', normalize_normalize]
      · rw [← comp ⟨v, hv⟩, ← restrictLine_restrictLine, ← restrictLine_restrictLine,
          ← normalize_restrictLine_normalize _ p', e', normalize_restrictLine_normalize]
    have hs' {T : Over (Sp k)} (g : T ⟶ PicCore.over D.alg) :
        normalize p' (restrictLine i' (specializeLine X g (normalize x M))) =
          specializeLine X' (g ≫ toOver (D'.fst D'').alg) P' := by
      rw [specialize_normalize, normalize_restrictLine_normalize, ← specialize_restrict, h₁,
        specializeLine_specializeLine, (r'.based.specialize _).normalize_eq]
    have hs'' {T : Over (Sp k)} (g : T ⟶ PicCore.over D.alg) :
        normalize p (restrictLine (ν v₀) (specializeLine X g (normalize x M))) =
          specializeLine (C v₀).toSFT (g ≫ toOver (D'.snd D'').alg) P'' := by
      rw [specialize_normalize, normalize_restrictLine_normalize, ← specialize_restrict, h₂,
        specializeLine_specializeLine, (r''.based.specialize _).normalize_eq]
    refine ⟨D, normalize x M, ?_, based_normalize _ _, fun {T} L hL hLx => ?_, ?_⟩
    · have h₁' : Neutral X' (restrictLine i' M) := h₁ ▸ Neutral.specialize r'.neutral _
      have h₂' : Neutral (C v₀).toSFT (restrictLine (ν v₀) M) :=
        h₂ ▸ Neutral.specialize r''.neutral _
      have hn (v) : Neutral (C v).toSFT (restrictLine (ν v) M) := by
        by_cases hv : v = v₀
        · subst hv; exact fun i t => h₂' i t
        · have h₃ : Neutral (C v).toSFT (restrictLine (ν' ⟨v, hv⟩) (restrictLine i' M)) :=
            Neutral.restrict h₁' _
          rw [restrictLine_restrictLine, comp] at h₃
          exact fun i t => h₃ i t
      rw [neutral_normalize]
      exact h₀.neutral x y hn
    · obtain ⟨f', hf', hu'⟩ := r'.universal (normalize p' (restrictLine i' L))
        ((neutral_normalize _ _).mpr (Neutral.restrict hL _)) (based_normalize _ _)
      obtain ⟨f'', hf'', hu''⟩ := r''.universal (normalize p (restrictLine (ν v₀) L))
        ((neutral_normalize _ _).mpr (Neutral.restrict hL _)) (based_normalize _ _)
      let f : T ⟶ PicCore.over D.alg := Over.homMk
        (pullback.lift f'.left f''.left ((Over.w f').trans (Over.w f'').symm))
        ((pullback.lift_fst_assoc ..).trans (Over.w f'))
      have e' : f ≫ toOver (D'.fst D'').alg = f' := by
        ext : 1
        rw [AGp.fst_alg]
        exact pullback.lift_fst ..
      have e'' : f ≫ toOver (D'.snd D'').alg = f'' := by
        ext : 1
        rw [AGp.snd_alg]
        exact pullback.lift_snd ..
      refine ⟨f, ext ((based_normalize _ _).specialize _) hLx ?_ ?_, fun g hg => ?_⟩
      · rw [hs', e', hf']
      · rw [hs'', e'', hf'']
      · change specializeLine X g _ = L at hg
        have g' := hu' (g ≫ toOver (D'.fst D'').alg) (by
          change specializeLine X' _ P' = _; rw [← hs', hg])
        have g'' := hu'' (g ≫ toOver (D'.snd D'').alg) (by
          change specializeLine _ _ P'' = _; rw [← hs'', hg])
        rw [← e'] at g'
        rw [← e''] at g''
        ext : 1
        refine pullback.hom_ext ?_ ?_
        · have := congrArg CommaMorphism.left g'
          rw [AGp.fst_alg] at this
          exact this
        · have := congrArg CommaMorphism.left g''
          rw [AGp.snd_alg] at this
          exact this
    · have k₁ {T : Over (Sp k)} (a : Sec D T.hom) :
          normalize p' (restrictLine i' (ev D (normalize x M) T a)) =
            ev D' P' T (Sec.map (D'.fst D'') a) := by
        rw [ev_map]
        refine (hs' (secOver D T a)).trans ?_
        rw [← specializeLine_specializeLine]
        rfl
      have k₂ {T : Over (Sp k)} (a : Sec D T.hom) :
          normalize p (restrictLine (ν v₀) (ev D (normalize x M) T a)) =
            ev D'' P'' T (Sec.map (D'.snd D'') a) := by
        rw [ev_map]
        refine (hs'' (secOver D T a)).trans ?_
        rw [← specializeLine_specializeLine]
        rfl
      have hb {T : Over (Sp k)} (a : Sec D T.hom) : Based X x (ev D (normalize x M) T a) :=
        (based_normalize _ _).specialize _
      refine isPrimitive_iff.mpr fun T a b =>
        ext (hb _) (AddSubgroup.add_mem (atBase x).ker (hb a) (hb b)) ?_ ?_
      · rw [map_add (restrictLine i'), map_add (normalize p'), k₁, k₁, k₁, map_add (Sec.map _),
          isPrimitive_iff.mp r'.primitive]
      · rw [map_add (restrictLine (ν v₀)), map_add (normalize p), k₂, k₂, k₂, map_add (Sec.map _),
          isPrimitive_iff.mp r''.primitive]

end Tree

/-- (N2b of the split of S1, #1977.) Let `X` be a reduced connected proper curve over an
algebraically closed field `κ`, with normalizations `ν_v : C_v → X` of its components, such that
`h¹(𝒪_X) = Σ_v h¹(𝒪_{C_v})`. Let `D` represent `Pic⁰(X)`, rigidified at a point `x`, and `D_v`
represent `Pic⁰(C_v)`, rigidified at `y_v` (`PicCore.RepresentsZero`). Then there are homomorphisms
`φ_v : D → D_v` and `ψ_v : D_v → D` such that:
* `φ_v` classifies the pullback of the universal family along `ν_v` (normalized at `y_v`);
* `φ_v ψ_v = 1`, `φ_w ψ_v = 0` for `w ≠ v`, and `Σ_v ψ_v φ_v = 1`;
* if `α` is an automorphism of `X` with `α ∘ ν_v = ν_v`, and `a : D → D` classifies the pullback
  of the universal family along `α` (normalized at `x`), then `φ_v a = φ_v` and `a ψ_v = ψ_v`.

Proof. `X` is a tree of smooth curves (`isTree`). So families of line bundles on `X` are tuples of
families on the `C_v` (`IsTree.existsUnique_line`, `IsTree.neutral`), and `ψ_v` classifies the
family on `X × D_v` that is the universal family on `C_v × D_v` and trivial on the other
components. The equations hold as both sides classify the same family. For `α`: if `w ≠ v`, then `α`
maps `C_w` to a component `C_{w'}` with `w' ≠ v` (`exists_comp_eq_of_comp_eq`), so the pullback
along `α` of the family of `ψ_v` is again trivial on `C_w`. This is the case of S. Bosch,
W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, §9.2, in which the affine part of
`Pic⁰(X)` is trivial. -/
theorem exists_picZero_splitting [IsAlgClosed κ] [IsProper X.π] [IsReduced X.X]
    [ConnectedSpace X.X] (hd : topologicalKrullDim X.X = 1) (ν : ∀ v, (C v).toSFT ⟶ X)
    (hν : IsNormalization ν) (hh : h1 X = ∑ v, h1 (C v).toSFT)
    {x : PicCore.star κ ⟶ X} {D : AGp (Sp κ)} {P : PicCore.Lines X (PicCore.over D.alg)}
    (r : PicCore.RepresentsZero X x D P) (y : ∀ v, PicCore.star κ ⟶ (C v).toSFT)
    (Dv : V → AGp (Sp κ)) (Pv : ∀ v, PicCore.Lines (C v).toSFT (PicCore.over (Dv v).alg))
    (rv : ∀ v, PicCore.RepresentsZero (C v).toSFT (y v) (Dv v) (Pv v)) :
    ∃ (φ : ∀ v, D ⟶ Dv v) (ψ : ∀ v, Dv v ⟶ D),
      (∀ v, PicCore.specializeLine _ (PicCore.toOver (φ v).alg) (Pv v) =
        PicCore.normalize (y v) (PicCore.restrictLine (ν v) P)) ∧
      (∀ v, ψ v ≫ φ v = 𝟙 _) ∧ (∀ v w, v ≠ w → ψ v ≫ φ w = 0) ∧ ∑ v, φ v ≫ ψ v = 𝟙 D ∧
      ∀ (α : X ⟶ X) [IsIso α] (a : D ⟶ D) (v : V),
        PicCore.specializeLine _ (PicCore.toOver a.alg) P =
          PicCore.normalize x (PicCore.restrictLine α P) →
        ν v ≫ α = ν v → a ≫ φ v = φ v ∧ ψ v ≫ a = ψ v := by
  classical
  have h := isTree hd hν hh
  have hφ v : ∃ g : D ⟶ Dv v, PicCore.specializeLine _ (PicCore.toOver g.alg) (Pv v) =
      PicCore.normalize (y v) (PicCore.restrictLine (ν v) P) :=
    (rv v).exists_morphism
      ((PicCore.neutral_normalize _ _).mpr (PicCore.Neutral.restrict r.neutral (ν v)))
      (PicCore.based_normalize _ _) (by
        simp only [PicCore.IsPrimitive, PicCore.specialize_normalize, PicCore.specialize_restrict,
          r.add, map_add])
  choose φ hφ using hφ
  -- The family on `X × D_v` with restriction `P_v` to `C_v × D_v`, trivial on the others.
  choose M hM hMu using fun v => h.existsUnique_line x y (singleLine v (Pv v))
    (based_singleLine y (rv v).based)
  have hψ v : ∃ g : Dv v ⟶ D, PicCore.specializeLine _ (PicCore.toOver g.alg) P = M v := by
    refine r.exists_morphism (h.neutral x y fun w => ?_) (hM v).1 ?_
    · rw [← PicCore.neutral_normalize (y w), (hM v).2]
      by_cases hw : w = v
      · subst hw; rw [singleLine_same]; exact (rv w).neutral
      · rw [singleLine_of_ne hw]; exact PicCore.neutral_zero _ _
    · refine h.ext_line x y ((hM v).1.specialize _) (AddSubgroup.add_mem (PicCore.atBase x).ker
        ((hM v).1.specialize _) ((hM v).1.specialize _)) fun w => ?_
      simp only [map_add, ← PicCore.specialize_restrict, ← PicCore.specialize_normalize, (hM v).2,
        specialize_singleLine, (rv v).add]
      by_cases hw : w = v
      · subst hw; simp only [singleLine_same]
      · simp only [singleLine_of_ne hw, add_zero]
  choose ψ hψ using hψ
  have hψφ v w : PicCore.specializeLine _ (PicCore.toOver (ψ v ≫ φ w).alg) (Pv w) =
      singleLine v (Pv v) w := by
    rw [AGp.comp_alg, specialize_toOver_comp, hφ, PicCore.specialize_normalize,
      PicCore.specialize_restrict, hψ, (hM v).2]
  refine ⟨φ, ψ, hφ, fun v => (rv v).hom_ext ?_, fun v w hw => (rv w).hom_ext ?_, r.hom_ext ?_, ?_⟩
  · rw [hψφ, singleLine_same, specialize_id]
  · rw [hψφ, singleLine_of_ne hw.symm, specialize_zero (rv w)]
  · rw [specialize_sum r, specialize_id]
    have e v : PicCore.specializeLine _ (PicCore.toOver (φ v ≫ ψ v).alg) P =
        PicCore.specializeLine _ (PicCore.toOver (φ v).alg) (M v) := by
      rw [AGp.comp_alg, specialize_toOver_comp, hψ]
    refine h.ext_line x y (AddSubgroup.sum_mem (PicCore.atBase x).ker fun v _ => ?_) r.based
      fun w => ?_
    · rw [e]; exact (hM v).1.specialize _
    · rw [map_sum, map_sum, Finset.sum_eq_single w (fun v _ hv => ?_)
        fun hw => absurd (Finset.mem_univ w) hw]
      · rw [e, ← PicCore.specialize_restrict, ← PicCore.specialize_normalize, (hM w).2,
          singleLine_same, hφ]
      · rw [e, ← PicCore.specialize_restrict, ← PicCore.specialize_normalize, (hM v).2,
          singleLine_of_ne hv.symm, map_zero]
  · intro α _ a v ha hα
    refine ⟨(rv v).hom_ext ?_, r.hom_ext ?_⟩
    · rw [AGp.comp_alg, specialize_toOver_comp, hφ, PicCore.specialize_normalize,
        PicCore.specialize_restrict, ha, normalize_restrictLine_normalize,
        PicCore.restrictLine_restrictLine, hα]
    · rw [AGp.comp_alg, specialize_toOver_comp, ha, PicCore.specialize_normalize,
        PicCore.specialize_restrict, hψ]
      refine h.ext_line x y (PicCore.based_normalize _ _) (hM v).1 fun w => ?_
      rw [normalize_restrictLine_normalize, PicCore.restrictLine_restrictLine]
      by_cases hw : w = v
      · subst hw; rw [hα]
      · obtain ⟨w', hw', β, hβ⟩ := exists_comp_eq_of_comp_eq h hd hν α hα hw
        rw [hβ, ← PicCore.restrictLine_restrictLine,
          ← normalize_restrictLine_normalize (y w) (y w') β, (hM v).2, (hM v).2,
          singleLine_of_ne hw', singleLine_of_ne hw, map_zero, map_zero]

/-- **Standard result.** (N9 of the split of S1, #1977.) Let `X` be a reduced connected proper
curve over an algebraically closed field `κ`. Then `χ(𝒪_X) = 1 − h¹(𝒪_X)`.

Proof in the literature. `hⁱ(𝒪_X) = 0` for `i ≥ 2` since `X` has dimension `1` (Grothendieck's
vanishing theorem: R. Hartshorne, *Algebraic Geometry*, Springer GTM 52, 1977, III,
Theorem 2.7). `Γ(X, 𝒪_X)` is a finite `κ`-algebra (A. Grothendieck, J. Dieudonné, EGA III₁,
Théorème 3.2.1), reduced, and without nontrivial idempotents as `X` is connected; so it is a
finite field extension of `κ`, that is `κ`, and `h⁰(𝒪_X) = 1`.

In the split of S1 it turns the constancy of `χ` (`Standard.euler_specialFibre_eq`) into
`h¹(𝒪_{𝒳_s}) = g`, and, with N10, `h¹(𝒪_{C_v})` into the genus of `κ(v)`.

Proof: from `ModSh.euler_dim_one` and `Standard.h_free_zero_eq_one`. -/
theorem euler_eq_one_sub_h1 [IsAlgClosed κ] [IsProper X.π] [IsReduced X.X] [ConnectedSpace X.X]
    (hd : topologicalKrullDim X.X = 1) :
    (RingSh.free X.X.𝒪 Unit).euler X.π = 1 - (h1 X : ℤ) := by
  have := X.π.noetherian_dom
  rw [ModSh.euler_dim_one _ _ (by rw [← Scheme.topologicalKrullDim_eq, hd]),
    Standard.h_free_zero_eq_one X.π, Nat.cast_one]

end SectionConjecture.ReducedCurve

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

/-- **Standard result.** (N10 of the split of S1, #1977.) Let `C` be a smooth projective
geometrically integral curve over a field `K` with function field `F` (through the flat
monomorphism `η`). Then `χ(𝒪_C) = 1 − g(F)`.

Proof in the literature. `h⁰(𝒪_C) = 1` as `C` is geometrically integral and proper, and
`hⁱ(𝒪_C) = 0` for `i ≥ 2` (Grothendieck vanishing). By the Riemann–Roch theorem on `C`,
`ℓ(D) − h¹(𝒪_C(D)) = deg D + 1 − h¹(𝒪_C)` for divisors `D` on `C`, which are the divisors of `F/K`
as `C` is regular and proper (R. Hartshorne, *Algebraic Geometry*, Springer GTM 52, 1977, IV,
Theorem 1.3, and II, §6). Since `h¹(𝒪_C(D)) = 0` for `deg D` large, `h¹(𝒪_C)` is the maximum of
`deg D + 1 − ℓ(D)`, which is the genus `TauCeti.genus K F` (H. Stichtenoth, *Algebraic Function
Fields and Codes*, Springer GTM 254, 2009, Definition 1.4.15 and Theorem 1.5.15). -/
theorem euler_eq_one_sub_genus {K : Type} [Field K] (C : SmoothProjCurve K) {F : Type} [Field F]
    [Algebra K F] (η : SAV.spec K F ⟶ C.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) :
    (RingSh.free C.toSFT.X.𝒪 Unit).euler C.toSFT.π = 1 - (TauCeti.genus K F : ℤ) := by
  let f : C.toOver.left ⟶ Sp K := C.toOver.hom
  let M := C.toOver.left.𝒪.self
  change (C.toOver.left.𝒪.free Unit).euler f = _
  -- The free module of rank one is the structure sheaf.
  have free_eq : (C.toOver.left.𝒪.free Unit).euler f = M.euler f := by
    rw [(ModSh.freePi _ Unit).euler_eq f, ModSh.euler_pi f fun _ ↦ C.toOver.left.𝒪.vb_self.fp]
    simp [M]
  have h_one : M.h f 1 = TauCeti.genus K F := by
    rw [← genus_eq_tauCeti, ← JacobianGenus.finrank_cohomology_one_eq_genus hF C η hη]
    exact JacobianGenus.h_eq_finrank_cohomology _ K f 1
  have := f.noetherian_dom
  have dim_le : Order.krullDim C.toOver.left ≤ 1 :=
    ((Scheme.topologicalKrullDim_eq _).symm.trans C.dim_eq_one).le
  rw [free_eq, M.euler_dim_one f dim_le, h_one, C.h_zero_eq_one, Nat.cast_one]

end SectionConjecture.SmoothProjCurve
