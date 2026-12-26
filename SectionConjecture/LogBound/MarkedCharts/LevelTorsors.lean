import SectionConjecture.LogBound.MarkedCharts.Basic
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Tags
import OAI.NumberTheory.Transcendence.Shared.PadicMod
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProof

/-!
# Level torsors of a dyadic local system on the punctured line

Rows H2–H4 of the work list on #2098 (trmark 189–220; oai-miner's notes on #2120, 8094240717
item 4 and 8094826397 item 2). A marked chart (`MarkedChart`) needs a level torsor `F` over the
punctured line `S.C.B`, a reduction `Reduces 2 F S.F₀` to the fixed bottom level, a root order
with `Pitch`, and the diagonal frames. This file builds all of them from one integral dyadic
local system, so that they apply to whichever block is built.

The local system is given by its monodromy at a complex point `x : R →+* ℂ`: a continuous
homomorphism `ρ` from the étale loops at `x` (`EtalePathAction.Line x x`) to `GL n ℤ_[2]`. For an
integral arithmetic system `X : ArithmeticSystem 2 H n` over a hall `H`, with `h : X.Integral`,
this is `h.onAnchorZ` (continuous by `h.continuous_onAnchorZ`), at the base point
`(H.loc H.zero).toRingHom`: the loops there are `H.Anchor`.

* `level ρ b`: the reduction of `ρ` modulo `2 ^ b`.
* `IsFrameTorsor ρ b F`: `F` is the full frame torsor of `ρ` at level `2 ^ b`. Its points over
  `x` are the frames `GL n (ZMod (2 ^ b))`. A loop `g` acts on them by `level ρ b g` on the left,
  and the structure group acts by right multiplication.
* `exists_frameTorsor` (H2): this torsor exists. It comes from the Galois correspondence for
  finite étale algebras (`EtalePathAction.realize`). The proof follows openai/math's
  `MarkedSystems.Tagged.nonempty`, which does the same for the base point of a hall.
* `reduces_of_isFrameTorsor` (H3): for `1 ≤ b₀ ≤ b`, reduction of frames is a torsor map. Its
  group map `GL n (ZMod (2 ^ b)) → GL n (ZMod (2 ^ b₀))` is onto, with a `2`-group kernel.
* `markedChart` (H4): a marked chart over the bottom data with bottom level `F₀`. Its root
  order is the order of the structure group, so that `Pitch` holds (`Pitch` asks the group
  order to divide the root order). Its frames come from `Jet.DiagonalFrame.of_prerequisites`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds

/-- The bottom data `S` with its bottom level replaced by `F₀`. -/
abbrev Bottom.withLevel (S : Bottom) {G₀ : Type} [Group G₀] [Finite G₀] (F₀ : Torsor S.C.B G₀) :
    Bottom where
  A := S.A
  m := S.m
  C := S.C
  c := S.c
  G₀ := G₀
  F₀ := F₀

namespace LevelTorsors

open EtalePathAction (Line)

variable {R : Type} [CommRing R] {x : R →+* ℂ} {n : Type} [Fintype n] [DecidableEq n]

/-- The reduction modulo `2 ^ b` of an integral monodromy representation. -/
def level (ρ : Line x x →* GL n ℤ_[2]) (b : ℕ) : Line x x →* GL n (ZMod (2 ^ b)) :=
  (GeneralLinearGroup.map (PadicInt.toZModPow b)).comp ρ

/-- The reduction modulo `2 ^ b` of a continuous monodromy representation is locally constant.
Adapted from openai/math's `ArithmeticSystem.locallyConstant_toSpool`. -/
lemma isLocallyConstant_level (ρ : Line x x →* GL n ℤ_[2]) (hρ : Continuous ρ) (b : ℕ) :
    IsLocallyConstant (level ρ b) := by
  let r : GL n ℤ_[2] →* GL n (ZMod (2 ^ b)) := GeneralLinearGroup.map (PadicInt.toZModPow b)
  have c : Continuous (fun g : GL n ℤ_[2] => (r g).val) :=
    continuous_matrix fun i j =>
      (PadicInt.continuous_toZModPow b).comp (Units.continuous_val.matrix_elem i j)
  have hr : IsLocallyConstant r := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
    filter_upwards [c.continuousAt.eventually
      (show ∀ᶠ y in nhds _, y = (r g).val by simp [nhds_discrete])] with h e
    exact Units.ext e
  exact hr.comp_continuous hρ

variable [ConnectedSpace (PrimeSpectrum R)]

/-- `F` is the full frame torsor of `ρ` at level `2 ^ b`. Its points over `x` are identified
with the frames `GL n (ZMod (2 ^ b))`, so that a loop `g` acts by `level ρ b g` on the left and
an element `h` of the structure group acts by right multiplication. -/
def IsFrameTorsor (ρ : Line x x →* GL n ℤ_[2]) (b : ℕ)
    (F : Torsor R (GL n (ZMod (2 ^ b)))) : Prop :=
  ∃ e : GL n (ZMod (2 ^ b)) ≃ Sol x F.A,
    (∀ g i, EtalePathAction.sol g (e i) = e (level ρ b g * i)) ∧
      ∀ h i, (e i).comp (F.act h).toAlgHom = e (i * h)

/-- (H2) **The frame torsor at level `2 ^ b`** of a continuous integral dyadic local system. -/
theorem exists_frameTorsor (ρ : Line x x →* GL n ℤ_[2]) (hρ : Continuous ρ) (b : ℕ) :
    ∃ F : Torsor R (GL n (ZMod (2 ^ b))), IsFrameTorsor ρ b F := by
  let G := GL n (ZMod (2 ^ b))
  -- the frames over `x`, with the loops acting by left multiplication
  obtain ⟨A, _, _, _, _, e, he⟩ := EtalePathAction.realize
    ((MulAction.toPermHom G G).comp (level ρ b))
    ((isLocallyConstant_level ρ hρ b).comp (MulAction.toPermHom G G))
  change ∀ (p : Line x x) g, EtalePathAction.sol p (e g) = e (level ρ b p * g) at he
  -- right multiplication commutes with the loops, so it comes from automorphisms of `A`
  choose f hf using fun g : G =>
    EtalePathAction.full_iso ((e.symm.trans (Equiv.mulRight g)).trans e) (fun p s => by
      obtain ⟨i, rfl⟩ := e.surjective s
      simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.symm_apply_apply]
      erw [he, he, Equiv.symm_apply_apply, mul_assoc])
  have right (g h : G) : (e g).comp (f h).toAlgHom = e (g * h) := by rw [hf]; simp
  -- every complex point is joined to `x` by a path, which carries the frames along
  have fiber (y : R →+* ℂ) :
      ∃ e' : G ≃ Sol y A, ∀ g h, (e' g).comp (f h).toAlgHom = e' (g * h) := by
    obtain ⟨p⟩ : Nonempty (Line x y) := EtSite.path_nonempty ..
    refine ⟨e.trans (EtalePathAction.sol p), fun g h => ?_⟩
    rw [Equiv.trans_apply, Equiv.trans_apply, ← right, EtalePathAction.sol_comp]
  have ext (a c : A ≃ₐ[R] A)
      (h : ∀ g, (e g).comp a.toAlgHom = (e g).comp c.toAlgHom) : a = c := by
    have h' := EtalePathAction.faithful (x := x) a.toAlgHom c.toAlgHom fun s => by
      obtain ⟨g, rfl⟩ := e.surjective s
      exact h g
    exact AlgEquiv.ext fun r => AlgHom.congr_fun h' r
  let actA : G →* (A ≃ₐ[R] A) :=
    ⟨⟨f, ext _ _ fun g => by rw [right, mul_one]; rfl⟩, fun g h =>
      ext _ _ fun k => by
        change _ = ((e k).comp (f g).toAlgHom).comp (f h).toAlgHom
        rw [right, right, right, mul_assoc]⟩
  let T : Torsor R G :=
    { A, act := actA
      nonempty := fun y => ⟨(fiber y).choose 1⟩
      unique := fun y u v => by
        obtain ⟨e', he'⟩ := fiber y
        obtain ⟨g, rfl⟩ := e'.surjective u
        obtain ⟨h, rfl⟩ := e'.surjective v
        change ∃! j, (e' g).comp (f j⁻¹).toAlgHom = e' h
        simp_rw [he', EmbeddingLike.apply_eq_iff_eq]
        refine ⟨h⁻¹ * g, ?_, fun j (hj : g * j⁻¹ = h) => ?_⟩
        · change g * (h⁻¹ * g)⁻¹ = h
          rw [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]
        · rw [← hj, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right] }
  exact ⟨T, e, he, fun h i => right i h⟩

section Reduction

variable {b₀ b : ℕ}

/-- Reduction modulo `2 ^ b₀` of invertible matrices over `ZMod (2 ^ b)`. -/
def reduce (hb : b₀ ≤ b) : GL n (ZMod (2 ^ b)) →* GL n (ZMod (2 ^ b₀)) :=
  GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow 2 hb) (ZMod (2 ^ b₀)))

omit [ConnectedSpace (PrimeSpectrum R)] in
lemma reduce_level (ρ : Line x x →* GL n ℤ_[2]) (hb : b₀ ≤ b) (g : Line x x) :
    reduce hb (level ρ b g) = level ρ b₀ g := by
  ext i j
  simp [reduce, level, Matrix.GeneralLinearGroup.map_apply, PadicInt.cast_toZModPow _ _ hb]

/-- An element of `ZMod (2 ^ b)` whose reduction modulo `2 ^ b₀`, `b₀ ≥ 1`, is a unit is a
unit: both say that it is odd. -/
lemma isUnit_of_isUnit_cast (h0 : 1 ≤ b₀) (hb : b₀ ≤ b) {a : ZMod (2 ^ b)}
    (h : IsUnit (ZMod.castHom (pow_dvd_pow 2 hb) (ZMod (2 ^ b₀)) a)) : IsUnit a := by
  rw [← ZMod.natCast_zmod_val a, map_natCast] at h
  rw [← ZMod.natCast_zmod_val a]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (by omega)).mpr
    ((ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (by omega)).mp h)

omit [Fintype n] [DecidableEq n] in
/-- Squaring `1 + 2 ^ j M`, `j ≥ 1`, gains a factor `2`. -/
lemma exists_pow_two_pow {S : Type*} [CommRing S] [Fintype n] [DecidableEq n]
    (M : Matrix n n S) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    ∃ M' : Matrix n n S, (1 + (2 ^ j : S) • M) ^ (2 ^ k) = 1 + (2 ^ (j + k) : S) • M' := by
  induction k with
  | zero => exact ⟨M, by simp⟩
  | succ k ih =>
    obtain ⟨M', h⟩ := ih
    refine ⟨M' + (2 ^ (j + k - 1) : S) • (M' * M'), ?_⟩
    have e : (2 : S) ^ (j + k) * 2 ^ (j + k) = 2 ^ (j + (k + 1)) * 2 ^ (j + k - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have e2 : (2 : S) ^ (j + (k + 1)) = 2 ^ (j + k) + 2 ^ (j + k) := by
      rw [← add_assoc, pow_succ]; ring
    rw [pow_succ, pow_mul, h, sq, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul,
      smul_mul_smul, e, e2, smul_add, add_smul, smul_smul]
    abel

/-- Reduction `GL n (ZMod (2 ^ b)) → GL n (ZMod (2 ^ b₀))` is onto, for `1 ≤ b₀ ≤ b`. -/
lemma reduce_surjective (h0 : 1 ≤ b₀) (hb : b₀ ≤ b) :
    Function.Surjective (reduce (n := n) hb) := by
  intro M
  have hs := ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow 2 hb) (ZMod (2 ^ b₀)))
  set M' : Matrix n n (ZMod (2 ^ b)) := (M : Matrix n n (ZMod (2 ^ b₀))).map (Function.surjInv hs)
  have hM' : (ZMod.castHom (pow_dvd_pow 2 hb) (ZMod (2 ^ b₀))).mapMatrix M' = M := by
    ext i j
    simp [M', Function.surjInv_eq hs]
  have hdet : IsUnit M'.det := isUnit_of_isUnit_cast h0 hb (by
    rw [RingHom.map_det, hM']
    exact (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit)
  refine ⟨M'.nonsingInvUnit hdet, ?_⟩
  ext i j
  rw [← hM']
  simp [reduce, Matrix.GeneralLinearGroup.map_apply, Matrix.nonsingInvUnit]

/-- The kernel of the reduction `GL n (ZMod (2 ^ b)) → GL n (ZMod (2 ^ b₀))`, `b₀ ≥ 1`, is a
`2`-group: its elements are `1 + 2 ^ b₀ M`, and `(1 + 2 ^ b₀ M) ^ (2 ^ b) = 1`. -/
lemma isPGroup_ker_reduce (h0 : 1 ≤ b₀) (hb : b₀ ≤ b) :
    IsPGroup 2 (reduce (n := n) hb).ker := by
  intro g
  refine ⟨b, ?_⟩
  have hg : reduce hb (g : GL n (ZMod (2 ^ b))) = 1 := g.2
  have key (i j : n) : ∃ y : ZMod (2 ^ b),
      (g : GL n (ZMod (2 ^ b))).val i j = (1 : Matrix n n (ZMod (2 ^ b))) i j + 2 ^ b₀ * y := by
    have h1 := congrArg (fun A : GL n (ZMod (2 ^ b₀)) => A.val i j) hg
    simp only [reduce, Matrix.GeneralLinearGroup.map_apply, Units.val_one] at h1
    set a := (g : GL n (ZMod (2 ^ b))).val i j - (1 : Matrix n n (ZMod (2 ^ b))) i j with ha_def
    have ha : ZMod.castHom (pow_dvd_pow 2 hb) (ZMod (2 ^ b₀)) a = 0 := by
      rw [ha_def, map_sub, h1, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp only [map_one, map_zero, sub_self]
    rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff] at ha
    obtain ⟨t, ht⟩ := ha
    refine ⟨t, ?_⟩
    rw [← sub_eq_iff_eq_add', ← ha_def, ← ZMod.natCast_zmod_val a, ht]
    push_cast
    ring
  choose y hy using key
  obtain ⟨M', hM'⟩ := exists_pow_two_pow (Matrix.of y) h0 b
  have hgM : (g : GL n (ZMod (2 ^ b))).val = 1 + (2 ^ b₀ : ZMod (2 ^ b)) • Matrix.of y := by
    ext i j
    rw [hy]
    simp
  have h2 : (2 : ZMod (2 ^ b)) ^ (b₀ + b) = 0 := by
    rw [pow_add, show (2 : ZMod (2 ^ b)) ^ b = 0 by exact_mod_cast ZMod.natCast_self (2 ^ b),
      mul_zero]
  apply Subtype.ext
  apply Units.ext
  simp only [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val, hgM, hM', h2, zero_smul, add_zero,
    OneMemClass.coe_one, Units.val_one]

end Reduction

/-- (H3) **Reduction to the bottom level.** For `1 ≤ b₀ ≤ b`, the frame torsor at level `2 ^ b`
reduces to the one at level `2 ^ b₀`: reduction of frames is a torsor map, over the reduction
`GL n (ZMod (2 ^ b)) → GL n (ZMod (2 ^ b₀))`, which is onto with a `2`-group kernel. -/
theorem reduces_of_isFrameTorsor (ρ : Line x x →* GL n ℤ_[2]) {b₀ b : ℕ} (h0 : 1 ≤ b₀)
    (hb : b₀ ≤ b) {F : Torsor R (GL n (ZMod (2 ^ b)))} {F₀ : Torsor R (GL n (ZMod (2 ^ b₀)))}
    (hF : IsFrameTorsor ρ b F) (hF₀ : IsFrameTorsor ρ b₀ F₀) :
    Reduces 2 F F₀ := by
  obtain ⟨e, he, ha⟩ := hF
  obtain ⟨e₀, he₀, ha₀⟩ := hF₀
  let f : Sol x F.A → Sol x F₀.A := fun s => e₀ (reduce hb (e.symm s))
  have hf (g : Line x x) (s : Sol x F.A) :
      EtalePathAction.sol g (f s) = f (EtalePathAction.sol g s) := by
    obtain ⟨i, rfl⟩ := e.surjective s
    simp only [f, Equiv.symm_apply_apply, he, he₀, map_mul, reduce_level]
  obtain ⟨ψ, hψ⟩ := EtalePathAction.full f hf
  have comp_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
      [Algebra R B] [Algebra R C] (s : Sol x C) (φ : B →ₐ[R] C) (χ : A →ₐ[R] B) :
      s.comp (φ.comp χ) = (s.comp φ).comp χ := Sol.ext fun _ => rfl
  refine ⟨reduce hb, reduce_surjective h0 hb, isPGroup_ker_reduce h0 hb, ⟨⟨ψ, fun g a => ?_⟩⟩⟩
  have key : (F.act g).toAlgHom.comp ψ = ψ.comp (F₀.act (reduce hb g)).toAlgHom := by
    refine EtalePathAction.faithful (x := x) _ _ fun s => ?_
    obtain ⟨i, rfl⟩ := e.surjective s
    rw [comp_comp, comp_comp, ha, hψ, hψ]
    simp only [f, Equiv.symm_apply_apply, map_mul, ha₀]
  simpa using AlgHom.congr_fun key a

end LevelTorsors

open LevelTorsors

variable {n : Type} [Fintype n] [DecidableEq n]

/-- (H4) **A marked chart from a dyadic local system.** Over the bottom data `S` with bottom
level the frame torsor `F₀` at level `2 ^ b₀`, the frame torsor `F` at level `2 ^ b` gives a
marked chart with centre `q`. Its root order is the order of `GL n (ZMod (2 ^ b))`. -/
def markedChart (S : Bottom) [ConnectedSpace (PrimeSpectrum S.C.B)] {x : S.C.B →+* ℂ}
    (ρ : EtalePathAction.Line x x →* GL n ℤ_[2]) {b₀ b : ℕ} (h0 : 1 ≤ b₀) (hb : b₀ ≤ b)
    {F₀ : Torsor S.C.B (GL n (ZMod (2 ^ b₀)))} (hF₀ : IsFrameTorsor ρ b₀ F₀)
    (F : Torsor S.C.B (GL n (ZMod (2 ^ b)))) (hF : IsFrameTorsor ρ b F)
    (q : S.A →+* qbar) (clear : Clear S.C S.c q) : MarkedChart (S.withLevel F₀) where
  q := q
  clear := clear
  G := GL n (ZMod (2 ^ b))
  F := F
  reduces := reduces_of_isFrameTorsor ρ h0 hb hF hF₀
  e := ⟨Nat.card (GL n (ZMod (2 ^ b))), Nat.card_pos⟩
  pitch _ := dvd_rfl
  frame := (Jet.DiagonalFrame.of_prerequisites.diag F).some

/-- (H2–H4) **Marked charts exist for every dyadic local system** on the punctured line. For
`1 ≤ b₀ ≤ b` there are the frame torsors `F₀` and `F` at levels `2 ^ b₀` and `2 ^ b`, and a
marked chart over the bottom data with bottom level `F₀`, centre `q` and level `F`. -/
theorem exists_markedChart (S : Bottom) [ConnectedSpace (PrimeSpectrum S.C.B)]
    {x : S.C.B →+* ℂ} (ρ : EtalePathAction.Line x x →* GL n ℤ_[2]) (hρ : Continuous ρ)
    {b₀ b : ℕ} (h0 : 1 ≤ b₀) (hb : b₀ ≤ b) (q : S.A →+* qbar) (clear : Clear S.C S.c q) :
    ∃ (F₀ : Torsor S.C.B (GL n (ZMod (2 ^ b₀)))) (F : Torsor S.C.B (GL n (ZMod (2 ^ b)))),
      IsFrameTorsor ρ b₀ F₀ ∧ IsFrameTorsor ρ b F ∧
      ∃ M : MarkedChart (S.withLevel F₀), M.q = q ∧ M.F ≍ F := by
  obtain ⟨F₀, hF₀⟩ := exists_frameTorsor ρ hρ b₀
  obtain ⟨F, hF⟩ := exists_frameTorsor ρ hρ b
  exact ⟨F₀, F, hF₀, hF, markedChart S ρ h0 hb hF₀ F hF q clear, rfl, HEq.rfl⟩

end SectionConjecture.LogBound.MarkedCharts
