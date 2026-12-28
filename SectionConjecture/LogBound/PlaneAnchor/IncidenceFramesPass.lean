import SectionConjecture.LogBound.PlaneAnchor.IncidenceFromPlane
import SectionConjecture.LogBound.PlaneAnchor.CentralInputs

/-!
# The incidence spread of a plane configuration with its frames

Part of #2920 (piece I of input 1, `Prefix`; C2.16 of #2721). `PlaneSpread.incidence_pass` gives
the labelled incidence spread of a plane configuration over every Hall `J` inverting one function,
and `incidence_frames` (I.5) gives Betti and de Rham bases of its three cells after inverting one
more function on the Hall where the spread lives. `incidence_frames_pass` combines the two: the
incidence spread together with its frames, over every `J` inverting one function. It is the
input `frames` of the assembly of piece I.

* `IncidenceSpread.HasFrames`: the three cells (the incidence source in degree zero, the reduced
  cone and the pointed cone in degree one) have bases of the same rank at the base mark;
* `PlaneSpread.IncidenceLinks`: the conclusions of `PlaneSpread.incidence_pass`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies
open SectionConjecture.LogBound.AbelianPanel

/-- The three cells of the labelled incidence spread `I` have Betti and de Rham bases of the
same rank at the base mark: the incidence source in degree zero, the reduced cone and the pointed
cone in degree one. These are the bases `b₀, D₀`, `b, D` and `z, B` of `reduced_span`. -/
def IncidenceSpread.HasFrames {J : Hall} (I : IncidenceSpread J) : Prop :=
  ∃ n₀ n₁ n₂ : ℕ,
    Nonempty (Basis (Fin n₀) ℚ ((((single I.O).plus (single I.A)).plus
      (single (SFT.base (Sp J.A)))).HB (J.seat (J.loc J.zero)) ℚ 0)) ∧
    Nonempty (Basis (Fin n₀) J.A ((((single I.O).plus (single I.A)).plus
      (single (SFT.base (Sp J.A)))).HN 0)) ∧
    Nonempty (Basis (Fin n₁) ℚ ((Cell.cone I.cone).HB (J.seat (J.loc J.zero)) ℚ 1)) ∧
    Nonempty (Basis (Fin n₁) J.A ((Cell.cone I.cone).HN 1)) ∧
    Nonempty (Basis (Fin n₂) ℚ ((pointsCell I.P I.Q).HB (J.seat (J.loc J.zero)) ℚ 1)) ∧
    Nonempty (Basis (Fin n₂) J.A ((pointsCell I.P I.Q).HN 1))

/-- The conclusions of `PlaneSpread.incidence_pass` for a labelled incidence spread `I` over `J`
and a plane configuration `S` over `H`, along a pass `p : J → H`: the curve, the line and the
plane image of `I` are cartesian over those of `S`, compatibly with the sections, the two maps to
the plane and the labelled branches; the self-nodes and the other attachments are one copy of the
base for each label of `S`. -/
def PlaneSpread.IncidenceLinks {H J : Hall} {x : H.A →+* ℂ} (S : PlaneSpread H.A x)
    (p : Pass J H) (I : IncidenceSpread J)
    (c : SFT.Cart (Sp.map p.ψ) I.C S.C) (l : SFT.Cart (Sp.map p.ψ) I.J S.L)
    (z : SFT.Cart (Sp.map p.ψ) I.Z S.Z) (eo : S.o → (SFT.base (Sp J.A) ⟶ I.O))
    (ea : S.a → (SFT.base (Sp J.A) ⟶ I.A)) : Prop :=
  (SFT.Cart.base (Sp.map p.ψ)).Comm c I.P S.P ∧
  (SFT.Cart.base (Sp.map p.ψ)).Comm c I.Q S.Q ∧
  (SFT.Cart.base (Sp.map p.ψ)).Comm l I.jP S.jP ∧
  (SFT.Cart.base (Sp.map p.ψ)).Comm l I.jQ S.jQ ∧
  c.Comm z (I.c ≫ I.π) S.φ ∧ l.Comm z (I.l ≫ I.π) S.ℓ ∧
  (∀ x : (Sp J.A).pt ℂ, Function.Bijective
    (fun q : Σ _ : S.o, (SFT.base (Sp J.A)).pt x => (eo q.1).an x q.2)) ∧
  (∀ x : (Sp J.A).pt ℂ, Function.Bijective
    (fun q : Σ _ : S.a, (SFT.base (Sp J.A)).pt x => (ea q.1).an x q.2)) ∧
  (∀ b e, (SFT.Cart.base (Sp.map p.ψ)).Comm c (eo e ≫ I.r b) (S.r b e)) ∧
  (∀ e, (SFT.Cart.base (Sp.map p.ψ)).Comm c (ea e ≫ I.b) (S.b e)) ∧
  (∀ e, (SFT.Cart.base (Sp.map p.ψ)).Comm l (ea e ≫ I.k) (S.k e))

/-- `PlaneSpread.incidence_pass` in terms of `IncidenceLinks`. -/
theorem PlaneSpread.incidence_links {H : Hall} {s : H.Mark}
    (S : PlaneSpread H.A (H.loc s).toRingHom) :
    ∃ r : H.A, H.loc s r ≠ 0 ∧ ∀ (J : Hall) (p : Pass J H), p.lift J.zero = s →
      IsUnit (p.ψ r) → ∃ I c l z eo ea, S.IncidenceLinks p I c l z eo ea :=
  S.incidence_pass

/-- **The incidence spread with its frames** (I.5 of piece I; C2.16a–19 of #2721, oai-miner on
#3672: the frames of the incidence source, the reduced cone and the pointed cone on one principal
open; trperiod 1098–1102 and 1145–1155, generically and then a shrink). Every plane configuration
over a Hall `H`, at a mark `s`, has a function `r` not vanishing at `s` such that over every `J`
with a pass to `H` sending the base mark to `s` and inverting `r` there is a labelled incidence
spread with the conclusions of `incidence_pass` whose three cells have frames at the base mark.

Plan of proof.
1. Let `r₀` be the function of `PlaneSpread.incidence` and `f₁ : J₁ → H` the inlet of
   `Pass.inlet_mark s r₀ hr₀`. Over `J₁` take the incidence spread `I₁` constructed in the proof
   of `PlaneSpread.incidence`: `(S.toData.pull f₁.ψ).toIncidence`.
2. Apply `incidence_frames` (CentralInputs.lean) to `I₁.O`, `I₁.A`, `I₁.C`, `I₁.cone`, `I₁.P`,
   `I₁.Q`: it gives ranks `n₀ n₁ n₂` and `t₁` with `J₁.eval J₁.zero t₁ ≠ 0`. Write
   `t₁ * f₁.ψ r₀ ^ m = f₁.ψ a₁` (`IsLocalization.Away.surj`) and take `r := r₀ * a₁`.
3. Given `p : J → H` with `p.lift J.zero = s` and `p.ψ r` a unit, factor `p = f₁.comp g` with
   `g` pointed (`Pass.factor_at`), so that `g.ψ t₁` is a unit. Take
   `I := (S.toData.pull p.ψ).toIncidence`, which satisfies `IncidenceLinks` as in the proof of
   `PlaneSpread.incidence`. Its cells are cartesian over those of `I₁` along `Sp.map g.ψ`: `O`
   and `A` are sigmas of copies of the base, `C` is a base change of a base change (pasting of
   pullbacks), and the cone and the pointed cone are built from these with the same maps. These
   cartesian `Cell.Along` maps are the hypotheses of the three parts of `incidence_frames`, which
   give the six bases. -/
theorem PlaneSpread.incidence_frames_pass {H : Hall} {s : H.Mark}
    (S : PlaneSpread H.A (H.loc s).toRingHom) :
    ∃ r : H.A, H.loc s r ≠ 0 ∧ ∀ (J : Hall) (p : Pass J H), p.lift J.zero = s →
      IsUnit (p.ψ r) → ∃ I c l z eo ea, S.IncidenceLinks p I c l z eo ea ∧ I.HasFrames := by
  sorry

end SectionConjecture.LogBound.PlaneAnchor.Relative
