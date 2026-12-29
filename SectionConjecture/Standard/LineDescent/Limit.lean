import SectionConjecture.Standard.LineDescent.Cocycle
import SectionConjecture.Standard.LineDescent.Sections

/-!
# A line bundle over an inverse limit comes from a finite stage

Choose frames over a finite cover by affine opens. After descending these opens and the
transition functions, we can impose the cocycle conditions at a later stage because these
are finitely many identities of regular functions on quasi-compact opens.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence.Spread

namespace SectionConjecture.RelPic.LineDescent

variable {I : Type} [Preorder I] [OrderTop I] [Stages I] {S : Tower I} [S.Good]
  {ι : Type} [Finite ι]

omit [OrderTop I] [Stages I] [S.Good] in
private lemma openFamily_inf {U V : ∀ i, (S.obj i).Opens}
    (hU : S.OpenFamily U) (hV : S.OpenFamily V) :
    S.OpenFamily fun i ↦ U i ⊓ V i := by
  intro i j h
  change S.map h ⁻¹ᵁ U i ⊓ S.map h ⁻¹ᵁ V i = _
  rw [hU h, hV h]

omit [Stages I] in
private lemma compact_inf {U V : ∀ i, (S.obj i).Opens}
    (hU : ∀ i, IsCompact (U i : Set (S.obj i))) (hV : ∀ i, IsCompact (V i : Set (S.obj i)))
    (i) : IsCompact ((U i ⊓ V i : (S.obj i).Opens) : Set (S.obj i)) :=
  (hU i).inter_of_isOpen (hV i) (U i).isOpen (V i).isOpen

variable {U : ι → ∀ i, (S.obj i).Opens} (hU : ∀ a, S.OpenFamily (U a))
  (hc : ∀ a i, IsCompact (U a i : Set (S.obj i)))

omit [Finite ι] in
include hU in
private lemma eventually_cover (h : ∀ x, ∃ a, x ∈ U a ⊤) :
    ∀ᶠ i in stages I, ∀ x, ∃ a, x ∈ U a i := by
  refine S.eventually_forall_open (fun i x ↦ ∃ a, x ∈ U a i) ?_ ?_ ?_
  · intro i
    rw [Set.ofPred_exists]
    exact isOpen_iUnion (fun a ↦ (U a i).isOpen)
  · rintro i j e x ⟨a, ha⟩
    exact ⟨a, (hU a e).le ha⟩
  · intro x
    obtain ⟨i, hi⟩ := exists_stage I
    obtain ⟨a, ha⟩ := h x
    exact ⟨i, hi, a, (hU a le_top).ge ha⟩

include hU hc in
private lemma descends_cocycle {c : ι → ι → (S.obj ⊤).Raw}
    (h : Cocycle (fun a ↦ U a ⊤) c) :
    ∃ i ≠ ⊤, ∃ d : ι → ι → (S.obj i).Raw, Cocycle (fun a ↦ U a i) d ∧
      ∀ a b (x : S.obj ⊤), x ∈ U a ⊤ → x ∈ U b ⊤ → (S.map le_top).rawMap (d a b) x = c a b x := by
  have lift : ∀ᶠ i in stages I, ∀ a b, ∃ t : (S.obj i).Raw,
      (S.obj i).RegOn (U a i ⊓ U b i : (S.obj i).Opens) t ∧
      ∀ x ∈ (U a ⊤ ⊓ U b ⊤ : (S.obj ⊤).Opens), (S.map le_top).rawMap t x = c a b x := by
    simp only [eventually_all]
    exact fun a b ↦ descends_raw (openFamily_inf (hU a) (hU b)) (compact_inf (hc a) (hc b))
      (h.reg a b)
  obtain ⟨i, hi, hl⟩ := lift.exists_stage
  choose d hd he using hl
  have self : ∀ᶠ j in stages I, ∀ a, ∀ e : i ≤ j, ∀ x ∈ U a j,
      (S.map e).rawMap (d a a) x = 1 := by
    rw [eventually_all]
    intro a
    have ha : (S.obj i).RegOn (U a i) (d a a) := by simpa using hd a a
    have eq := eventually_raw_eq (hU a) (hc a) hi ha ((S.obj i).regOn_one _) (by
      intro x hx
      rw [he a a x ⟨hx, hx⟩, h.self a x hx, map_one]
      rfl)
    simpa only [map_one, Pi.one_apply] using eq
  have comp : ∀ᶠ j in stages I, ∀ a b r, ∀ e : i ≤ j, ∀ x ∈ U a j, x ∈ U b j → x ∈ U r j →
      (S.map e).rawMap (d a b) x * (S.map e).rawMap (d b r) x = (S.map e).rawMap (d a r) x := by
    simp only [eventually_all]
    intro a b r
    have H := openFamily_inf (openFamily_inf (hU a) (hU b)) (hU r)
    have C := compact_inf (compact_inf (hc a) (hc b)) (hc r)
    have eq := eventually_raw_eq H C hi
      (((hd a b).mono fun _ hx ↦ hx.1).mul ((hd b r).mono fun _ hx ↦ ⟨hx.1.2, hx.2⟩))
      ((hd a r).mono fun _ hx ↦ ⟨hx.1.1, hx.2⟩) (by
        rintro x ⟨⟨ha, hb⟩, hr⟩
        rw [map_mul, Pi.mul_apply, he a b x ⟨ha, hb⟩, he b r x ⟨hb, hr⟩,
          he a r x ⟨ha, hr⟩, h.comp a b r x ha hb hr])
    filter_upwards [eq] with j hj e x ha hb hr
    simpa only [map_mul, Pi.mul_apply] using hj e x ⟨⟨ha, hb⟩, hr⟩
  obtain ⟨j, hj, hij, cov, hself, hcomp⟩ :=
    ((eventually_ge_stages hi).and ((eventually_cover hU h.cover).and
      (self.and comp))).exists_stage
  refine ⟨j, hj, fun a b ↦ (S.map hij).rawMap (d a b),
    ⟨cov, ?_, fun a ↦ hself a hij, fun a b r ↦ hcomp a b r hij⟩, ?_⟩
  · intro a b x hx
    exact (hd a b _ ⟨(hU a hij).ge hx.1, (hU b hij).ge hx.2⟩).map (S.map hij) x
  · intro a b x ha hb
    change ((S.map le_top).rawMap.comp (S.map hij).rawMap) (d a b) x = _
    rw [← Scheme.Hom.comp_rawMap, S.map_comp]
    exact he a b x ⟨ha, hb⟩

/-- A line bundle over the inverse limit of a good tower comes from some stage. -/
theorem descends_pic (S : Tower I) [S.Good] (P : (S.obj ⊤).Pic) :
    ∃ i ≠ ⊤, ∃ Q : (S.obj i).Pic, (S.map le_top).picMap Q = P := by
  obtain ⟨L, rfl⟩ := (S.obj ⊤).pic_surjective P
  obtain ⟨ι, _, V, c, u, hV, H, hu⟩ := exists_cocycle L
  have lift : ∀ᶠ i in stages I, ∀ a, ∃ W : (S.obj i).Opens,
      IsAffineOpen W ∧ S.map le_top ⁻¹ᵁ W = V a := by
    rw [eventually_all]
    exact fun a ↦ S.descends_affineOpen _ (hV a)
  obtain ⟨i, hi, hl⟩ := lift.exists_stage
  choose W hW hWV using hl
  let T := S.after hi
  let U (a : ι) (j : Tower.After hi) := T.map (bot_le : ⊥ ≤ j) ⁻¹ᵁ W a
  have hU (a) : T.OpenFamily (U a) := T.openFamily_bot (W a)
  have hc (a j) : IsCompact (U a j : Set (T.obj j)) :=
    ((hW a).preimage (T.map bot_le)).isCompact
  have he : (fun a ↦ U a ⊤) = V := funext hWV
  have H' : Cocycle (fun a ↦ U a ⊤) c := he.symm ▸ H
  obtain ⟨j, hj, d, hd, hdc⟩ := descends_cocycle hU hc H'
  refine ⟨j.val, Tower.After.ne hj, hu.exists_picMap (T.map le_top) hd
    (fun a ↦ (hU a le_top).trans (congrFun he a)) ?_⟩
  intro a b x ha hb
  exact hdc a b x ((congrFun he a).ge ha) ((congrFun he b).ge hb)

end SectionConjecture.RelPic.LineDescent
