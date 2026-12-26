import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtArtin
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtFibers
import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-!
# Arithmetic transport in the canonical basis of the point

The Betti unit gives the same étale class for every complex embedding.
One generic mark suffices to turn this computation into a statement
about every route on a marked base.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix Module
open OAI.NumberTheory.Transcendence Cell MumfordTate Groups
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies

namespace SectionConjecture.LogBound.AbelianPanel

section

variable [ArtinKit] [EmptyNatural] [Frames.Existence]

private theorem et_unit (σ : GQ) :
    (𝟙_ (Cell (SchFT ℚ))).etTrans 2 σ
      (unitBBasis (algebraMap ℚ ℂ)) (unitBBasis (algebraMap ℚ ℂ)) = 1 := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hs : LandsIn (algebraMap ℚ ℂ) qbar := .qbar_of_alg
  have h (a : ℚ) : σ (hs.lift a) = hs.lift a :=
    DFunLike.congr_fun (Subsingleton.elim (σ.toRingHom.comp hs.lift) hs.lift) a
  have ht := etTransC_unit p hs hs h
  apply Units.ext
  apply Matrix.map_injective (Arith.Local.stdEmb p).injective
  exact congrArg Units.val (ht.trans (map_one (GeneralLinearGroup.map
    (Arith.Local.stdEmb p) (n := Unit))).symm)

private theorem qbar_unit (σ : GQ) :
    (single (SFT.base (Sp qbar))).BET (qbarPtAt σ) 2 0 (unitB _ ℚ 1) =
      (single (SFT.base (Sp qbar))).BET qbarPt 2 0 (unitB _ ℚ 1) := by
  have h (v : (Sp qbar).pt ℂ) :
      (Sp.map (algebraMap ℚ qbar)).pt v = Sp.pt (algebraMap ℚ ℂ) := by
    rw [Sp.map_pt]
    exact congrArg Sp.pt (Subsingleton.elim ..)
  -- Keep the target literally the single base cell when comparing étale classes.
  let b := (Basis.singleton Unit ℚ).map (unitB (Sp.pt (algebraMap ℚ ℂ)) ℚ)
  have he : (single (SFT.base (Sp ℚ))).etTrans 2 σ b b = 1 := et_unit σ
  have e := (Along.singleCart (SFT.Cart.base (Sp.map (algebraMap ℚ qbar)))).expresses_etTrans
    2 (σ := σ) (h _) (h _) b b
  rw [he, Units.val_one] at e
  have w := congrFun (e.left_unique (.one _)) ()
  simp only [b, Basis.map_apply, Basis.singleton_apply, Along.etLift_apply, Along.pullB_unitB] at w
  exact w

omit [EmptyNatural] [Frames.Existence] in
private theorem bet_unit_pull {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    (f : K →+* L) {s : (Sp L).pt ℂ} {t : (Sp K).pt ℂ} (h : (Sp.map f).pt s = t) :
    (single (SFT.base (Sp L))).BET s 2 0 (unitB _ ℚ 1) =
      (Along.singleCart (SFT.Cart.base (Sp.map f))).pullET 2 0
        ((single (SFT.base (Sp K))).BET t 2 0 (unitB _ ℚ 1)) := by
  have he := (Along.singleCart (SFT.Cart.base (Sp.map f))).BET_pullB 2 0 h (unitB t ℚ 1)
  rw [Along.pullB_unitB] at he
  exact he

private theorem bet_unit (σ : GalC) :
    (single (SFT.base (Sp ℂ))).BET (Sp.pt (RingHom.id ℂ)) 2 0 (unitB _ ℚ 1) =
      (single (SFT.base (Sp ℂ))).BET (Sp.pt σ.toRingHom) 2 0 (unitB _ ℚ 1) := by
  have h : (Sp.map (algebraMap qbar ℂ)).pt (Sp.pt (RingHom.id ℂ)) = qbarPt := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    rfl
  have h' : (Sp.map (algebraMap qbar ℂ)).pt (Sp.pt σ.toRingHom) = qbarPtAt (galCRes σ)⁻¹ := by
    rw [Sp.map_pt, Sp.toRingHom_pt, qbarPtAt, inv_inv]
    exact congrArg Sp.pt (RingHom.ext fun a => (galCRes_coe σ a).symm)
  exact (bet_unit_pull _ h).trans ((congrArg
    ((Along.singleCart (SFT.Cart.base (Sp.map (algebraMap qbar ℂ)))).pullET 2 0)
    (qbar_unit (galCRes σ)⁻¹).symm).trans
    (bet_unit_pull _ h').symm)

end

variable {H : Hall} {m : Marking H Unit (single (SFT.base (Sp H.A))) 0}
    {R : ArithmeticSystem 2 H Unit}
    (hm : ∀ v, m.b v () = unitB (H.seat (H.loc v)) ℚ 1)

include hm in
private theorem unit_via (h : m.DefinesArithmeticTransport R)
    (s t : H.Mark) (σ : GalC) (c : ∀ a, σ (H.loc s a) = H.loc t a) :
    R.tr s t (H.via σ.toRingHom c) = 1 := by
  have := BettiMarkingLaws.holds
  have := ArtinKit.assembled
  have := EmptyNatural.assembled
  have := Frames.Existence.assembled
  let f : H.A →+* ℂ := H.eval s
  have hx : (Sp.map f).pt (Sp.pt (RingHom.id ℂ)) = H.seat (H.loc s) := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    rfl
  have hy : (Sp.map f).pt (Sp.pt σ.toRingHom) = H.seat (H.loc t) := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    exact congrArg Sp.pt (RingHom.ext c)
  let u := Along.singleCart (SFT.Cart.base (Sp.map f))
  have hu : u.IsCart := Along.isCart_singleCart _
  have e := BettiMarkingLaws.conj h hu s t σ.toRingHom c hx hy (fun _ => rfl)
  apply Units.ext
  refine e.unique ?_ ((m.b t).formsBasis.map_bc (hu.isBC_etLift 2 0 hy)).linearIndependent
  refine (Expresses.one _).congr_left ?_
  rintro ⟨⟩
  simp only [Function.comp_apply, hm, Along.etLift_apply, u, Along.pullB_unitB]
  exact (bet_unit σ).symm

include hm in
/-- The class of one has trivial arithmetic transport along every route. -/
theorem unit_tr (h : m.DefinesArithmeticTransport R)
    (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) : R.tr s t r = 1 := by
  obtain ⟨v, hv⟩ := H.dense_loc_injective.nonempty
  let a : Path.Homotopic.Quotient v s := ⟦PathConnectedSpace.somePath v s⟧
  let b : Path.Homotopic.Quotient t v := ⟦PathConnectedSpace.somePath t v⟧
  obtain ⟨σ, c, he⟩ := H.via_full hv hv
    (((H.sail (a.map H.loc)).trans r).trans (H.sail (b.map H.loc)))
  have h₁ := unit_via hm h v v σ c
  rw [he, R.tr_trans _ t, R.tr_trans _ s, R.tr_sail, R.tr_sail, one_mul, mul_one] at h₁
  exact h₁

include hm in
/-- The canonical marking of the point realizes the arithmetic system of the unit Tate panel. -/
theorem unit_arithmetic (hx : Compatible (single (SFT.base (Sp H.A)))) :
    m.DefinesArithmeticTransport (Panel.tate 2 H 0).toArithmeticSystem := by
  have := BettiMarkingLaws.holds
  obtain ⟨A, hA, -⟩ := BettiMarkingLaws.rod 2 (BettiMarkingLaws.solid hx) m
  have h : A = (Panel.tate 2 H 0).toArithmeticSystem := by
    apply ArithmeticSystem.ext
    · funext s t r
      change A.tr s t r = scalarPadic Unit (H.chi 2 r ^ (0 : ℤ))
      rw [unit_tr hm hA, zpow_zero, map_one]
    · funext s t e
      change A.shift s t e = 1
      have inj : Function.Injective (GeneralLinearGroup.map (n := Unit) (algebraMap ℚ ℚ_[2])) :=
        Units.map_injective (Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective)
      apply inj
      rw [← A.tr_dock, unit_tr hm hA, map_one]
  exact h ▸ hA

end SectionConjecture.LogBound.AbelianPanel
