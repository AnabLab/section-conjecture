import SectionConjecture.LogBound.LegendreBlock.CMTateRow
import SectionConjecture.LogBound.LegendreBlock.Section
import SectionConjecture.LogBound.LegendreBlock.TateSpanning
import SectionConjecture.LogBound.SeedEstimates.SystemNotes
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchChart
import Mathlib.Tactic.Choose

/-!
# One CM marking for the entire scalar line

Fxstart 10–26, [S] 8297–8353 and trmark 164–220. Start with a
single pair of integral vectors at the auxiliary point. Change the
marking to read both vectors at each landing. A field return at the
point suffices for the arithmetic action between arbitrary landings.
For the twisted even power both vectors come from one rational CM
matrix. Each denominator is cleared once at the auxiliary mark.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LegendreBlock.TateLanding

open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open Modularity.Pat Groups Matrix Filter SeedEstimates.RootedSweep
open scoped Topology

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {H U : Hall}
    {n : Type} [DecidableEq n] [Fintype n] {W : Coeff H n}

/-- Compose the marking on the auxiliary line with the map to the coefficient base. -/
def project (b : Marking P U) (f : Pass U H) : Marking P H where
  base := f.pt.comp b.base
  mark := f.lift.comp b.mark
  agrees x := (f.loc_lift _).trans (congrArg f.pt (b.agrees x))

variable (m : Marking P H) (s : H.Mark)
    (anchor : ∀ x ∈ P.landing, H.loc s = H.loc (m.mark x))
    (h : W.Good)

/-- Only vertical loops at the auxiliary section are used. -/
def CoversLoops : Prop :=
  ∀ x ∈ P.landing, ∀ p : Path (H.loc (m.mark x)) (H.loc (m.mark x)),
    ∃ q : Path (P.loc x) (P.loc x), Marking.Vertical x q ∧ (m.path q).Homotopic p

private theorem overlap (x z : P.Y) (p : P.co x = P.co z) :
    H.loc (m.mark x) = H.loc (m.mark z) := by
  rw [m.agrees, m.agrees, show P.loc x = P.loc z from Subtype.ext p]

/-- Use the shift in the original integral local system. -/
def move (x z : P.Y) (p : P.co x = P.co z) : GL n ℤ :=
  changeZ h _ _ (overlap m x z p)

open Classical in
/-- Read the fixed integral vector or covector in each marking. -/
def bell (hot : Bool) (v : n → ℤ) : Bell P n where
  Name := Unit
  note _ x := if hx : x ∈ P.landing then
    (Lines.orient hot (changeZ h _ _ (anchor x hx))).val *ᵥ v else 0
  local_note _ x hx := by
    filter_upwards [change_local h (ContinuousMap.const P.Y s) m.mark
      P.landing anchor x hx] with z hz
    intro land
    rw [dite_eq_left land, dite_eq_left hx]
    have e : changeZ h s (m.mark z) (anchor z land) =
        changeZ h s (m.mark x) (anchor x hx) := hz land
    rw [e]

/-- Read a generator in the marking at a landing. -/
theorem bell_note (hot : Bool) (v : n → ℤ) (x : P.Y) (hx : x ∈ P.landing) :
    (bell m s anchor h hot v).note () x =
      (Lines.orient hot (changeZ h _ _ (anchor x hx))).val *ᵥ v := by
  simp [bell, hx]

/-- The integral changes of marking carry the notes at both ends. -/
theorem bell_move (hot : Bool) (v : n → ℤ) (x z : P.Y)
    (p : P.co x = P.co z) (hx : x ∈ P.landing) :
    (bell m s anchor h hot v).note () z =
      (Lines.orient hot (move m h x z p)).val *ᵥ (bell m s anchor h hot v).note () x := by
  have hz : z ∈ P.landing := by
    change (P.co z).2 = P.aux (P.co z).1
    rw [← p]
    exact hx
  have e : changeZ h _ _ (anchor z hz) =
      move m h x z p * changeZ h _ _ (anchor x hx) :=
    change_trans h _ _ _ (anchor x hx) (overlap m x z p)
  rw [bell_note m s anchor h hot v z hz, bell_note m s anchor h hot v x hx,
    e, mulVec_mulVec, ← Units.val_mul]
  cases hot
  · rfl
  · simp only [Lines.orient, ite_true, map_mul]

/-- The integral generators stay nonzero at every landing. -/
theorem bell_ne (hot : Bool) (v : n → ℤ) (nv : v ≠ 0)
    (x : P.Y) (hx : x ∈ P.landing) :
    (bell m s anchor h hot v).note () x ≠ 0 := by
  rw [bell_note m s anchor h hot v x hx]
  exact fun e => nv (mulVec_injective_of_isUnit
    (Lines.orient hot (changeZ h _ _ (anchor x hx))).isUnit (e.trans (mulVec_zero _).symm))

variable (rich : Rich W.toArithmeticSystem) (loops : CoversLoops m)
    (u v : n → ℤ) (nu : u ≠ 0) (nv : v ≠ 0)

include rich loops nu nv in
/-- The vertical loop action spans for both integral generators. -/
theorem both : (bell m s anchor h false u).Spans ∧ (bell m s anchor h true v).Spans := by
  refine m.tate_spanning W.toArithmeticSystem rich loops
    (B := bell m s anchor h false u) (D := bell m s anchor h true v) () ()
    ?_ ?_ (bell_ne m s anchor h false u nu) (bell_ne m s anchor h true v nv)
  · intro x z hx p e
    rw [bell_move m s anchor h false u x z p hx,
      ← changeQ h _ _ (overlap m x z p)]
    exact funext (RingHom.map_mulVec (algebraMap ℤ ℚ) _ _)
  · intro x z hx p e
    rw [bell_move m s anchor h true v x z p hx, ArithmeticSystem.dual_shift,
      ← changeQ h _ _ (overlap m x z p), ← map_glDual]
    exact funext (RingHom.map_mulVec (algebraMap ℤ ℚ) _ _)

/-- The original lattice of W with its two spanning generators. -/
def block : MarkedBlock P n where
  change := move m h
  change_same _ := change_same h _
  change_trans _ _ _ _ _ := change_trans h _ _ _ _ _
  change_local x z p :=
    change_local h (m.mark.comp ⟨_,continuous_fst⟩) (m.mark.comp ⟨_,continuous_snd⟩)
      {r : P.Y × P.Y | P.co r.1 = P.co r.2} (fun r => overlap m r.1 r.2) (x,z) p
  gen := bell m s anchor h false u
  dual := bell m s anchor h true v
  spans := (both m s anchor h rich loops u v nu nv).1
  spans_dual := (both m s anchor h rich loops u v nu nv).2
  gen_move _ := bell_move m s anchor h false u
  dual_move _ := bell_move m s anchor h true v

private theorem square {a b c : H.Pt} (e : a = b) (d : a = c)
    (φ : ℂ →+* ℂ) (q : ∀ k, φ (b k) = c k) (p : ∀ k, φ (a k) = a k) :
    (H.dock e).trans (H.via φ q) = (H.via φ p).trans (H.dock d) := by
  subst b c
  rw [Hall.dock_rfl, Site.FPath.refl_trans, Site.FPath.trans_refl]

private theorem note_cast (x : P.Y) (hx : x ∈ P.landing) :
    (fun i => ((bell m s anchor h false u).note () x i : ℚ_[2])) =
      (W.tr s (m.mark x) (H.dock (anchor x hx))).val *ᵥ
        (fun i => (u i : ℚ_[2])) := by
  rw [bell_note m s anchor h false u x hx, ArithmeticSystem.tr_dock, ← changeQ h]
  have e : GeneralLinearGroup.map (algebraMap ℚ ℚ_[2])
        (GeneralLinearGroup.map (algebraMap ℤ ℚ) (changeZ h _ _ (anchor x hx))) =
      GeneralLinearGroup.map (algebraMap ℤ ℚ_[2]) (changeZ h _ _ (anchor x hx)) := by
    apply Units.ext
    ext i j
    change algebraMap ℚ ℚ_[2] (algebraMap ℤ ℚ _) = algebraMap ℤ ℚ_[2] _
    simp
  rw [e]
  exact funext (RingHom.map_mulVec (algebraMap ℤ ℚ_[2]) _ _)

/-- The return at s may be conjugated by two different changes of marking. -/
theorem lands (fixed : ∀ (φ : ℂ →+* ℂ) (p : ∀ k, φ (H.loc s k) = H.loc s k),
    (W.tr s s (H.via φ p)).val *ᵥ (fun i => (u i : ℚ_[2])) = fun i => (u i : ℚ_[2])) :
    LandsNaturally W.toArithmeticSystem m.mark (block m s anchor h rich loops u v nu nv) := by
  intro x hx y hy φ q _
  have p : ∀ k, φ (H.loc s k) = H.loc s k := by
    intro k
    exact (congrArg (fun z : H.Pt => φ (z k)) (anchor x hx)).trans
      ((q k).trans (congrArg (fun z : H.Pt => z k) (anchor y hy).symm))
  have eq := congrArg (W.tr s (m.mark y))
    (square (H := H) (anchor x hx) (anchor y hy) φ q p)
  rw [W.tr_trans (t := m.mark x), W.tr_trans (t := s)] at eq
  change (W.tr (m.mark x) (m.mark y) (H.via φ q)).val *ᵥ
    (fun i => ((bell m s anchor h false u).note () x i : ℚ_[2])) =
    fun i => ((bell m s anchor h false u).note () y i : ℚ_[2])
  rw [note_cast m s anchor h u x hx, note_cast m s anchor h u y hy,
    mulVec_mulVec, ← Units.val_mul, eq, Units.val_mul, ← mulVec_mulVec, fixed φ p]

/-- Field routes on the placed line project to the same field maps. -/
theorem lands_pull (b : Marking P U) (f : Pass U H) {X : ArithmeticSystem 2 H n}
    {B : MarkedBlock P n} (move : LandsNaturally X (project b f).mark B) :
    LandsNaturally (X.pull f) b.mark B := by
  intro x hx y hy φ q i
  rw [ArithmeticSystem.pull_tr, Pass.sendLift, Hom.send_via]
  have q' : ∀ k, φ (H.loc (f.lift (b.mark x)) k) = H.loc (f.lift (b.mark y)) k := by
    intro k
    rw [f.loc_lift, f.loc_lift]
    exact q (f.ψ k)
  exact move x hx y hy φ q' i

private theorem period (x : P.Y) (hx : x ∈ P.landing) (w : n → ℂ) :
    (W.P (m.mark x)).val *ᵥ w =
      (GeneralLinearGroup.map (algebraMap ℤ ℂ) (changeZ h _ _ (anchor x hx))).val *ᵥ
        ((W.P s).val *ᵥ w) := by
  rw [changeC, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right]

/-- Both Hodge conditions can also be checked once at s. -/
theorem tones (hu : (fun i => (u i : ℂ)) ∈ W.flag s 0)
    (hv : ∀ y ∈ W.flag s 1, (fun i => (v i : ℂ)) ⬝ᵥ y = 0)
    (x : P.Y) (hx : x ∈ P.landing) (hot : Bool)
    (i : ((block m s anchor h rich loops u v nu nv).bell hot).Name) :
    Tone hot (W.flag (m.mark x))
      (fun j => (((block m s anchor h rich loops u v nu nv).bell hot).note i x j : ℂ)) := by
  let A := changeZ h _ _ (anchor x hx)
  cases hot
  · change (fun j => ((bell m s anchor h false u).note () x j : ℂ)) ∈ W.flag (m.mark x) 0
    rw [bell_note m s anchor h false u x hx]
    obtain ⟨w, hw, eq⟩ := hu
    refine ⟨w, hw, ?_⟩
    rw [Matrix.mulVecLin_apply] at eq
    rw [Matrix.mulVecLin_apply, period m s anchor h x hx w, eq]
    exact (funext (RingHom.map_mulVec (algebraMap ℤ ℂ) A.val u)).symm
  · change ∀ y ∈ W.flag (m.mark x) 1,
      (fun j => ((bell m s anchor h true v).note () x j : ℂ)) ⬝ᵥ y = 0
    rw [bell_note m s anchor h true v x hx]
    have e : (fun j => (((Lines.orient true A).val *ᵥ v) j : ℂ)) =
        (glDual (GeneralLinearGroup.map (algebraMap ℤ ℂ) A)).val *ᵥ
          (fun j => (v j : ℂ)) := by
      rw [← map_glDual]
      exact funext (RingHom.map_mulVec (algebraMap ℤ ℂ) (glDual A).val v)
    rintro _ ⟨w, hw, rfl⟩
    rw [Matrix.mulVecLin_apply, period m s anchor h x hx w, e, dotProduct_glDual_mulVec]
    exact hv _ ⟨w, hw, rfl⟩

omit [DecidableEq n] in
/-- Choose an integral multiple independent of the field in which the
generator is read. The same multiple works for all scalar extensions. -/
private theorem integral_note (w : n → ℚ) (hw : w ≠ 0) :
    ∃ (u : n → ℤ) (d : ℕ), u ≠ 0 ∧ 0 < d ∧
      ∀ {R : Type} [CommRing R] (f : ℚ →+* R),
        (fun i => (u i : R)) = (d : R) • (f ∘ w) := by
  let d := ∏ i, (w i).den
  have hd : 0 < d := Finset.prod_pos fun _ _ => Rat.den_pos _
  have scaled (i : n) : ∃ m : ℤ, (m : ℚ) = (d : ℚ) * w i := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ i)
    refine ⟨k * (w i).num, ?_⟩
    rw [show d = _ from hk, Nat.cast_mul, mul_comm _ (k : ℚ), mul_assoc, Rat.den_mul_eq_num]
    push_cast
    rfl
  choose u hu using scaled
  refine ⟨u, d, ?_, hd, ?_⟩
  · intro zero
    apply hw
    funext i
    have ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    apply mul_left_cancel₀ ne
    simpa [zero] using (hu i).symm
  · intro R _ f
    funext i
    simpa only [Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      map_intCast, map_mul, map_natCast] using congrArg f (hu i)

section Legendre

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {V : Coeff (LegendreFamily.line E).H (Fin 2)}

set_option maxHeartbeats 400000 in
/-- One rational CM endomorphism at s. Only returns fixing its location
require the arithmetic square and determinant. The Betti and arithmetic
conclusions use the same block as the comparison with the de Rham
filtration. No integrality of the CM endomorphism is required. -/
theorem cm_block (spec : LegendreFamily.Spec V) (a : ℕ)
    (b : Marking P U) (f : Pass U (LegendreFamily.line E).H)
    (s : (LegendreFamily.line E).H.Mark)
    (anchor : ∀ x ∈ P.landing, (LegendreFamily.line E).H.loc s =
      (LegendreFamily.line E).H.loc (f.lift (b.mark x)))
    (loops : CoversLoops (project b f))
    (J : DP.Mat ℚ) (sq : J ^ 2 = -1)
    (stable : ∀ (φ : ℂ →+* ℂ)
      (p : ∀ k, φ ((LegendreFamily.line E).H.loc s k) = (LegendreFamily.line E).H.loc s k),
      let r := (LegendreFamily.line E).H.via φ p
      let K := J.map (algebraMap ℚ ℚ_[2])
      K * (V.tr s s r).val = (V.tr s s r).val * K ∧
        algebraMap ℤ_[2] ℚ_[2] ((LegendreFamily.line E).H.chi 2 r).val *
          (V.tr s s r).val.det = 1) :
    let W := (Coeff.plus^[a]) (V.sym (2*a))
    ∃ B : MarkedBlock P (Fin (2*a+1)),
      (∀ x y q e, GeneralLinearGroup.map (algebraMap ℤ ℚ) (B.change x y q) =
        (W.toArithmeticSystem.pull f).shift (b.mark x) (b.mark y) e) ∧
      LandsNaturally (W.toArithmeticSystem.pull f) b.mark B ∧
      ∀ D : DP.Mat ℂ, J.map (algebraMap ℚ ℂ) * (V.P s).val =
        (V.P s).val * D → D 1 0 = 0 →
      ∀ x ∈ P.landing, ∀ (hot : Bool) (i : (B.bell hot).Name),
        Tone hot (W.flag (f.lift (b.mark x))) (fun j => ((B.bell hot).note i x j : ℂ)) := by
  intro W
  have h : W.Good := (tate_variation spec a).1
  have r : Rich W.toArithmeticSystem := (tate_variation spec a).2.2.2.2.1
  obtain ⟨u, d, nu, -, hu⟩ := integral_note _ (cmColumn_ne_zero a J sq)
  obtain ⟨v, c, nv, -, hv⟩ := integral_note _ (cmRow_ne_zero a J sq)
  refine ⟨block (project b f) s anchor h r loops u v nu nv, ?_, ?_, ?_⟩
  · intro x y q e
    exact changeQ h _ _ (f.overlaps e)
  · apply lands_pull b f
    apply lands
    intro φ p
    obtain ⟨eq, det⟩ := stable φ p
    have fixed := (cmPair_tr spec a s s ((LegendreFamily.line E).H.via φ p) J J eq det).1
    rw [hu (algebraMap ℚ ℚ_[2]), mulVec_smul, fixed]
  · intro D eq upper
    refine tones (project b f) s anchor h r loops u v nu nv ?_ ?_
    · rw [hu (algebraMap ℚ ℂ)]
      exact (W.flag s 0).smul_mem _ (cmColumn_flag spec a s J D eq upper)
    · intro y hy
      rw [hv (algebraMap ℚ ℂ), smul_dotProduct, cmRow_flag spec a s J D eq upper y hy,
        smul_zero]

end Legendre

end SectionConjecture.LogBound.LegendreBlock.TateLanding
end
