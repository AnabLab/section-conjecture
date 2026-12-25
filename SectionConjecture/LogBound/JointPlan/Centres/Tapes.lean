import SectionConjecture.LogBound.JointPlan.Checks
import SectionConjecture.LogBound.JointPlan.QuotientRetraction

/-!
# One test from three tapes

Lemma 17.1 (`lem:table`), the table of ten rows in `blueprint/Proof-RankTable.md`. At one grid
position the restricted flags are the pullbacks of the ambient flags by the integral chart.
A test only uses the dimensions of its tape before the jets: when the level `j + 1` of that
tape `B` contains the restricted level, the jet effect at order `j` can be taken to be the
quotient by the restricted level (`RankTests.Jets` asks only for the dimension of the kernel).
A row is then checked by

* the uncut length `gross w B (pull f Y.G)` against `raw`,
* one count per order: the charge plus the restricted dimension is at most `dim B (j + 1)`
  (upper rows), or `dim B (j + 1)` plus the relations is at most the ambient dimension plus the
  restricted dimension (lower rows),
* a step retraction with bounded entries at every level of both flags (upper rows), which
  gives the quotient tests by `QuotientTest.of_step_retraction`.

* `fits_pull`, `detected_of_le`, `constrained_of_le`.
* `quotientJets`, `quotientJets_effect`: the jets of a tape over a smaller one.
* `exists_tapeTest`, `Input.of_tapes`, `Check.lower_of_tapes`.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open RankProfiles RankTests PadCalculus Availability Active Construction
open Module Matrix

section Linear

variable {K : Type} [Field K]

/-- The pullback of a filtration by an injective matrix is a filtration in the same range. -/
theorem fits_pull {I J : Type} [Fintype I] {f : Matrix J I K} {n : ℕ}
    {G : FlagInterpolation.Tape K J} (hf : Function.Injective f.mulVec)
    (hG : FlagInterpolation.Fits n G) : FlagInterpolation.Fits n (FlagInterpolation.pull f G) where
  anti _ _ h := Submodule.comap_mono (hG.anti h)
  lo := by
    change (G _).comap _ = ⊤
    rw [hG.lo, Submodule.comap_top]
  hi := by
    change (G _).comap _ = ⊥
    have hi : Function.Injective f.mulVecLin := hf
    rw [hG.hi, Submodule.comap_bot, LinearMap.ker_eq_bot.2 hi]

variable {W : Type} [AddCommGroup W] [Module K W]

/-- Over a field a nonzero minor of size `n` exists as soon as `n` is at most the dimension. -/
theorem detected_of_le {E : Submodule K W} [FiniteDimensional K E] {n : ℕ}
    (h : n ≤ finrank K E) : Detected E n := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective E.subtype E.ker_subtype
  let b := Module.finBasis K E
  let p : W →ₗ[K] (Fin n → K) := LinearMap.pi fun i => (b.coord (Fin.castLE h i)).comp g
  refine ⟨fun j => b (Fin.castLE h j), p, ?_⟩
  have hm : (Matrix.of fun i j => p ((b (Fin.castLE h j) : E) : W) i) = 1 := by
    ext i j
    have hgb : g ((b (Fin.castLE h j) : E) : W) = b (Fin.castLE h j) :=
      LinearMap.congr_fun hg _
    simp only [p, Matrix.of_apply, LinearMap.pi_apply, LinearMap.comp_apply, hgb,
      Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Fin.castLE_inj,
      Matrix.one_apply, eq_comm]
  rw [hm, Matrix.det_one]
  exact one_ne_zero

/-- Over a field the effects embed with `e` independent relations as soon as the dimension
plus `e` is at most `m`. -/
theorem constrained_of_le {E : Submodule K W} [FiniteDimensional K E] {m e : ℕ}
    (h : finrank K E + e ≤ m) : Constrained E m e := by
  classical
  let b := Module.finBasis K E
  let s : Fin (finrank K E) → Fin m := Fin.castLE (by omega)
  let t : Fin e → Fin m := fun k => ⟨finrank K E + k, by omega⟩
  have hs : Function.Injective s := Fin.castLE_injective _
  have ht : Function.Injective t := fun k l hkl => Fin.ext (by
    have := congrArg Fin.val hkl
    simp only [t] at this
    omega)
  refine ⟨(Function.ExtendByZero.linearMap K s).comp b.equivFun.toLinearMap,
    LinearMap.funLeft K K t, fun x y hxy => ?_, LinearMap.funLeft_surjective_of_injective _ _ _ ht,
    fun x => ?_⟩
  · apply b.equivFun.injective
    funext j
    have := congrFun hxy (s j)
    simp only [LinearMap.comp_apply, Function.ExtendByZero.linearMap_apply, LinearEquiv.coe_coe,
      hs.extend_apply] at this
    exact this
  · funext k
    simp only [LinearMap.funLeft_apply, LinearMap.comp_apply,
      Function.ExtendByZero.linearMap_apply, Pi.zero_apply]
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨j, hj⟩
    have := congrArg Fin.val hj
    simp only [s, t, Fin.val_castLE] at this
    omega

variable {D : Type} [Fintype D] {R : ℕ}

/-- The jets of a tape `B` over a tape `F` contained in it at the jet steps and equal to it
elsewhere: at order `j` cut by the quotient map by `F (j + 1)`. -/
def quotientJets (B F : FlagInterpolation.Tape K D)
    (hle : ∀ j : Fin R, F (j.val + 1) ≤ B (j.val + 1))
    (hout : ∀ t : ℤ, t ≤ 0 ∨ (R : ℤ) < t → B t = F t) : Jets B F R where
  order j := { V := (D → K) ⧸ F (j.val + 1), effect := (F (j.val + 1)).mkQ }
  outside t ht := by rw [hout t ht]
  inside j := by
    change _ = finrank K ↥(B (j.val + 1) ⊓ LinearMap.ker (F (j.val + 1)).mkQ)
    rw [Submodule.ker_mkQ, inf_eq_right.2 (hle j)]

/-- The effect of the quotient jets at order `j` has the dimension of `B (j + 1) / F (j + 1)`. -/
theorem quotientJets_effect {B F : FlagInterpolation.Tape K D}
    (hle : ∀ j : Fin R, F (j.val + 1) ≤ B (j.val + 1))
    (hout : ∀ t : ℤ, t ≤ 0 ∨ (R : ℤ) < t → B t = F t) (j : Fin R) :
    finrank K ((B (j.val + 1)).map ((quotientJets B F hle hout).order j).effect) +
      finrank K (F (j.val + 1)) = finrank K (B (j.val + 1)) := by
  have h := rank_loss (B (j.val + 1)) (F (j.val + 1)).mkQ
  rw [Submodule.ker_mkQ, inf_eq_right.2 (hle j)] at h
  change finrank K ((B (j.val + 1)).map (F (j.val + 1)).mkQ) + _ = _
  omega

end Linear

section Test

variable [M : World] [Arith M] [BandRules M]
  {D E : Type} [DecidableEq D] [Fintype D] [DecidableEq E] [Fintype E]
  {h d R P : ℕ} {k β : ★ ℝ} {Y : Case E} {v : E → ℝ} {f : Matrix E D (★ ℤ)}
  {H : Ranks.Hodge h d R} {a : Row} {x : Data} {J : Band}

/-- The complex matrix of an integral chart. -/
abbrev complexChart (f : Matrix E D (★ ℤ)) : Matrix E D (★ ℂ) := (f.map zReal).map cxMap

/-- A test whose two flags are the pullbacks of the ambient ones, whose markers are `w`, and
whose tape before the jets is `B`, with the quotient jets. -/
theorem exists_tapeTest (hk : Huge k) {w : D → ℝ} (hw : ∀ i, |w i| ≤ P) (hY : Y.Costs k P)
    (hinj : Function.Injective (complexChart f).mulVec)
    (small : MaxEntry (Subpower k) (f.map zReal)) (lowers : Lowers w v (f.map zReal))
    {B : FlagInterpolation.Tape (★ ℂ) D} {n : ℕ} (hB : FlagInterpolation.Fits n B)
    (hle : ∀ j : Fin R,
      FlagInterpolation.pull (complexChart f) Y.F (j.val + 1) ≤ B (j.val + 1))
    (hout : ∀ t : ℤ, t ≤ 0 ∨ (R : ℤ) < t → B t = FlagInterpolation.pull (complexChart f) Y.F t) :
    ∃ s : RankTests.Test k P R v f, s.X.F = FlagInterpolation.pull (complexChart f) Y.F ∧
      s.X.G = FlagInterpolation.pull (complexChart f) Y.G ∧ s.w = w ∧ s.before = B ∧
      ∀ i : Fin R, finrank (★ ℂ) (effect s i) +
        finrank (★ ℂ) (FlagInterpolation.pull (complexChart f) Y.F (i.val + 1)) =
          finrank (★ ℂ) (B (i.val + 1)) := by
  obtain ⟨m, hm, cost⟩ := Active.place (P := P) hk hw
  let X : Case D := ⟨FlagInterpolation.pull (complexChart f) Y.F,
    FlagInterpolation.pull (complexChart f) Y.G, dyadic m⟩
  exact ⟨⟨X, w, ⟨m, rfl, hm⟩, ⟨fits_pull hinj hY.active, fits_pull hinj hY.dormant, cost⟩,
    small, lowers, B, ⟨n, hB⟩, quotientJets B _ hle hout⟩, rfl, rfl, rfl, rfl,
    quotientJets_effect hle hout⟩

omit [BandRules M] [DecidableEq E] in
/-- A left inverse makes the chart injective. -/
theorem injective_of_leftInverse {r : Matrix D E (★ ℂ)} (hr : r * complexChart f = 1) :
    Function.Injective (complexChart f).mulVec := fun y z hyz => by
  have := congrArg (r *ᵥ ·) hyz
  simpa only [mulVec_mulVec, hr, one_mulVec] using this

omit [BandRules M] [DecidableEq E] in
/-- The ordinary test on a pulled back flag from step retractions at every level. -/
theorem ordinary_pull {p : ★ ℝ → Prop} [Alcove p] {G : FlagInterpolation.Tape (★ ℂ) E}
    (small : MaxEntry p (complexChart f)) (anti : Antitone G)
    (retract : ∀ t, ∃ r : Matrix D E (★ ℂ), MaxEntry p r ∧ r * complexChart f = 1 ∧
      ∀ y ∈ G t, complexChart f *ᵥ (r *ᵥ y) ∈ G t) :
    Ordinary p (FlagInterpolation.pull (complexChart f) G) G (complexChart f) where
  closed := inferInstance
  small := small
  maps _ _ hx := hx
  anti := anti
  tests t := by
    obtain ⟨r, hr, hrf, hG⟩ := retract t
    exact QuotientTest.of_step_retraction hr hrf hG

/-- Lemma 17.1, one upper row at one grid position, from the tape `B` before the jets: the
uncut length, a count per order and step retractions on both flags. -/
theorem Input.of_tapes (hk : Huge k) (hks : k ≤ swell k β)
    (hW : Wide k (OrientationData.margin P) J) (hY : Y.Costs k P)
    {w : D → ℝ} (hw : ∀ i, |w i| ≤ P)
    (small : MaxEntry (Subpower k) (f.map zReal)) (lowers : Lowers w v (f.map zReal))
    (reflects : Reflects w v (f.map zReal))
    {B : FlagInterpolation.Tape (★ ℂ) D} {n : ℕ} (hB : FlagInterpolation.Fits n B)
    (hle : ∀ j : Fin R,
      FlagInterpolation.pull (complexChart f) Y.F (j.val + 1) ≤ B (j.val + 1))
    (hout : ∀ t : ℤ, t ≤ 0 ∨ (R : ℤ) < t → B t = FlagInterpolation.pull (complexChart f) Y.F t)
    (hlen : gross w B (FlagInterpolation.pull (complexChart f) Y.G)
      (st (J.right (sLog k))) (x .eta) ≤ raw H a x)
    (hrank : ∀ i : Fin R, charge a (H.costs.jets i) +
      finrank (★ ℂ) (FlagInterpolation.pull (complexChart f) Y.F (i.val + 1)) ≤
        finrank (★ ℂ) (B (i.val + 1)))
    (active : ∀ t, ∃ r : Matrix D E (★ ℂ), MaxEntry (Poly (swell k β)) r ∧
      r * complexChart f = 1 ∧ ∀ y ∈ Y.F t, complexChart f *ᵥ (r *ᵥ y) ∈ Y.F t)
    (dormant : ∀ t, ∃ r : Matrix D E (★ ℂ), MaxEntry (Poly k) r ∧
      r * complexChart f = 1 ∧ ∀ y ∈ Y.G t, complexChart f *ᵥ (r *ᵥ y) ∈ Y.G t) :
    Input (k := k) H a x P β J v Y f := by
  have : Giant k := ⟨hk⟩
  have : Giant (swell k β) := ⟨fun m => (hk m).trans_le hks⟩
  obtain ⟨r₀, -, hr₀, -⟩ := dormant 0
  obtain ⟨s, hF, hG, hsw, hsB, hs⟩ :=
    exists_tapeTest hk hw hY (injective_of_leftInverse hr₀) small lowers hB hle hout
  refine ⟨hW, s, ?_, ?_, ?_, hsw ▸ reflects, fun i => ?_⟩
  · change gross s.w s.before s.X.G _ _ ≤ _
    rw [hsw, hsB, hG]
    exact hlen
  · rw [hF]
    refine ordinary_pull (fun i j => ?_) hY.active.anti active
    have hx : abv (★ ℝ) ((f.map zReal) i j) ≤ k := by
      simpa using small i j 1 (by norm_num)
    exact (holds_cx _).2 ⟨1, by simpa using hx.trans hks⟩
  · rw [hG]
    exact ordinary_pull (fun i j => (holds_cx _).2 (small i j).poly) hY.dormant.anti dormant
  · refine detected_of_le ?_
    have h₁ := hs i
    have h₂ := hrank i
    omega

/-- Lemma 17.1, one lower row at one grid position, from the tape `B` before the jets: the
uncut length and a count per order. The restricted flags map into the ambient ones. -/
theorem Check.lower_of_tapes (hk : Huge k)
    (hW : Wide k (OrientationData.margin P) J) (hY : Y.Costs k P)
    {w : D → ℝ} (hw : ∀ i, |w i| ≤ P)
    (hinj : Function.Injective (complexChart f).mulVec)
    (small : MaxEntry (Subpower k) (f.map zReal)) (lowers : Lowers w v (f.map zReal))
    {B : FlagInterpolation.Tape (★ ℂ) D} {n : ℕ} (hB : FlagInterpolation.Fits n B)
    (hle : ∀ j : Fin R,
      FlagInterpolation.pull (complexChart f) Y.F (j.val + 1) ≤ B (j.val + 1))
    (hout : ∀ t : ℤ, t ≤ 0 ∨ (R : ℤ) < t → B t = FlagInterpolation.pull (complexChart f) Y.F t)
    (hlen : raw H a x ≤ gross w B (FlagInterpolation.pull (complexChart f) Y.G)
      (st (J.right (sLog k))) (x .eta))
    (hrank : ∀ i : Fin R, finrank (★ ℂ) (B (i.val + 1)) + relations a (i.val + 1) ≤
      ambient a (H.costs.jets i) +
        finrank (★ ℂ) (FlagInterpolation.pull (complexChart f) Y.F (i.val + 1))) :
    Check (k := k) .lower H a x P β J v Y f := by
  obtain ⟨s, hF, hG, hsw, hsB, hs⟩ := exists_tapeTest hk hw hY hinj small lowers hB hle hout
  refine ⟨hW, s, ?_, ⟨fun _ _ hx => ?_, fun _ _ hx => ?_⟩, fun i => constrained_of_le ?_⟩
  · change _ ≤ gross s.w s.before s.X.G _ _
    rw [hsw, hsB, hG]
    exact hlen
  · rw [hF] at hx
    exact hx
  · rw [hG] at hx
    exact hx
  · have h₁ := hs i
    have h₂ := hrank i
    omega

end Test

end
end SectionConjecture.LogBound.JointPlan.Centres
