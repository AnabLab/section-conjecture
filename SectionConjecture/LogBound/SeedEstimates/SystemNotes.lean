import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.TupleVariation
import OAI.NumberTheory.Transcendence.Fields.CountableImages
import SectionConjecture.LogBound.MarkedCharts.HallFrames

/-!
# Invariant columns in one arithmetic frame

Trmark 164–220. In the tuple variation the same automorphism acts on
every arm. At the auxiliary section, shift to the actual marking,
using invariance at the centre before reducing the full frame.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix
open MarkedCharts.HallFrames

local instance : Digit := ⟨2, Nat.prime_two⟩

variable {O : VariationTuple} {I : Type} [DecidableEq I] [Fintype I]
    (V : TensorPresentation O I)

private theorem cast_shift {x : O.Mark} (d : O.Same O.cp x) (v : I → ℤ) :
    (fun k => (((V.shift d).val *ᵥ v) k : ℤ_[2])) =
      (V.tr d.route).val *ᵥ (fun k => (v k : ℤ_[2])) := by
  rw [V.tr_shift]
  exact funext (RingHom.map_mulVec (Int.castRingHom ℤ_[2]) (V.shift d).val v)

/-- The two chosen lifts need only lie over the centre. The field
map then acts at the centre itself and fixes the original vector. -/
theorem invariant_level {x y : O.Mark} (dx : O.Same O.cp x) (dy : O.Same O.cp y)
    {φ : ℂ →+* ℂ} (u : O.Along φ x y) {v : I → ℤ} (hv : V.InvariantVector v) (m : ℕ) :
    (ArithmeticSystem.toDigitRing m (V.tr u.route)).val *ᵥ
      (fun k => (((V.shift dx).val *ᵥ v) k : DigitRing m)) =
        fun k => (((V.shift dy).val *ᵥ v) k : DigitRing m) := by
  have cp : O.Along φ O.cp O.cp := by
    intro j
    have e : O.loc O.cp j = O.loc x j := dx j
    have f : O.loc O.cp j = O.loc y j := dy j
    exact (congrArg φ.comp e).trans ((u j).trans f.symm)
  have sq : dx.route.then u.route = cp.route.then dy.route :=
    funext fun j => (Tangent.via_comp _ _ (dx j) (u j)).symm.trans
      (Tangent.via_comp _ _ (cp j) (dy j))
  have eq : V.tr u.route * V.tr dx.route = V.tr dy.route * V.tr cp.route := by
    rw [← V.tr_then, ← V.tr_then, sq]
  have moved : (V.tr u.route).val *ᵥ (fun k => (((V.shift dx).val *ᵥ v) k : ℤ_[2])) =
      fun k => (((V.shift dy).val *ᵥ v) k : ℤ_[2]) := by
    rw [cast_shift, cast_shift, Matrix.mulVec_mulVec, ← Units.val_mul, eq, Units.val_mul,
      ← Matrix.mulVec_mulVec, hv.fixed cp]
  funext k
  have he := congrArg (PadicInt.toZModPow m) (congrFun moved k)
  rw [RingHom.map_mulVec] at he
  simpa only [Function.comp_def, map_intCast] using! he

section Frames

variable {H : Hall} {X : ArithmeticSystem 2 H I} {h : X.Integral}
    (F : ArithmeticSystem.TorsorFrame h) {K : Type} [Field K]
    {m : ℕ} {p : F.T m →+* K} {σ τ : K →+* ℂ}
    {s t : H.Mark} {b c : GL I (DigitRing m)}

private theorem frame_loc
    (hb : (F.T m).push b (σ.comp p) = (F.frame m s).toRingHom) (d : H.A) :
    H.loc s d = σ (p (algebraMap H.A (F.T m) d)) := by
  refine ((F.frame m s).commutes d).symm.trans ?_
  change (F.frame m s).toRingHom (algebraMap H.A (F.T m) d) = _
  rw [← hb, Torsor.push_apply, AlgEquiv.commutes]
  rfl

private theorem frame_conjugate [Countable K]
    (hb : (F.T m).push b (σ.comp p) = (F.frame m s).toRingHom)
    (hc : (F.T m).push c (τ.comp p) = (F.frame m t).toRingHom) :
    ∃ (φ : ℂ →+* ℂ) (q : ∀ d, φ (H.loc s d) = H.loc t d),
      c = ArithmeticSystem.toDigitRing m (h.trZ s t (H.via φ q)) * b := by
  obtain ⟨e,he⟩ := Fields.conjugate_of_countable σ τ (Set.countable_range _)
    (fun k => (map_eq_zero_iff _ σ.injective).trans (map_eq_zero_iff _ τ.injective).symm)
  have q : ∀ d, e.toRingHom (H.loc s d) = H.loc t d := by
    intro d
    rw [frame_loc F hb, frame_loc F hc]
    exact he _
  refine ⟨e.toRingHom, q, ?_⟩
  let r := H.via e.toRingHom q
  have eq := congrArg Sol.toRingHom (F.tr_frame m s t r)
  have move : (F.T m).push b (τ.comp p) = (r.sol (F.frame m s)).toRingHom := by
    unfold r
    rw [Hall.sol_via, ← hb]
    ext d
    exact (he _).symm
  have same : (F.T m).push c (τ.comp p) =
      (F.T m).push (ArithmeticSystem.toDigitRing m (h.trZ s t r) * b) (τ.comp p) := by
    rw [hc, Torsor.push_mul, move]
    exact eq.symm
  let z : Sol ((τ.comp p).comp (algebraMap H.A (F.T m))) (F.T m) :=
    ⟨τ.comp p, fun _ => rfl⟩
  apply ((F.T m).bijective_pushSol z).injective
  exact Sol.ext fun d => DFunLike.congr_fun same d

end Frames

section Landings

variable {H : Hall} {X : ArithmeticSystem 2 H I} {h : X.Integral}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    (F : ArithmeticSystem.TorsorFrame h) (a : P.Y → H.Mark) (B : MarkedBlock P I)

/-- Arithmetic transport of the integral notes on the auxiliary section.
Only the field maps taking one landed point to another are needed. -/
def LandsNaturally (X : ArithmeticSystem 2 H I) (a : P.Y → H.Mark) (B : MarkedBlock P I) : Prop :=
  ∀ x, x ∈ P.landing → ∀ y, y ∈ P.landing → ∀ (φ : ℂ →+* ℂ)
    (q : ∀ d, φ (H.loc (a x) d) = H.loc (a y) d) (i : B.gen.Name),
      (X.tr (a x) (a y) (H.via φ q)).val *ᵥ
        (fun k => (B.gen.note i x k : ℚ_[2])) = fun k => (B.gen.note i y k : ℚ_[2])

private theorem integral_note {s t : H.Mark} {r : H.Route (H.loc s) (H.loc t)}
    (h : X.Integral) (x y : I → ℤ)
    (move : (X.tr s t r).val *ᵥ (fun k => (x k : ℚ_[2])) = fun k => (y k : ℚ_[2]))
    (m : ℕ) :
    (ArithmeticSystem.toDigitRing m (h.trZ s t r)).val *ᵥ
      (fun k => (x k : DigitRing m)) = fun k => (y k : DigitRing m) := by
  let up := algebraMap ℤ_[2] ℚ_[2]
  have hz : (h.trZ s t r).val *ᵥ (fun k => (x k : ℤ_[2])) = fun k => (y k : ℤ_[2]) := by
    funext k
    apply IsFractionRing.injective ℤ_[2] ℚ_[2]
    rw [RingHom.map_mulVec, map_intCast]
    rw [← h.up_trZ] at move
    simpa only [Function.comp_def, map_intCast] using!
      (congrFun move k : ((h.trZ s t r).val.map up *ᵥ _) k = _)
  funext k
  have he := congrArg (PadicInt.toZModPow m) (congrFun hz k)
  rw [RingHom.map_mulVec] at he
  simpa only [Function.comp_def, map_intCast] using! he

/-- Trmark 164–220. A single arithmetic column for each name and
algebraic point of the full cover, before any embedding, landing, choice
of lift, or finite change of frame. The notes can vary with the landing. -/
theorem landing_columns (move : LandsNaturally X a B) {K : Type} [Field K] [Countable K] :
    ∃ col : ∀ m, (F.T m →+* K) → B.gen.Name → I → DigitRing m,
      ∀ m p (σ : K →+* ℂ) x, x ∈ P.landing →
      ∀ b, (F.T m).push b (σ.comp p) = (F.frame m (a x)).toRingHom →
      ∀ i, b.val *ᵥ col m p i = fun k => (B.gen.note i x k : DigitRing m) := by
  classical
  suffices all : ∀ m (p : F.T m →+* K), ∃ col : B.gen.Name → I → DigitRing m,
      ∀ (σ : K →+* ℂ) x, x ∈ P.landing →
      ∀ b, (F.T m).push b (σ.comp p) = (F.frame m (a x)).toRingHom →
      ∀ i, b.val *ᵥ col i = fun k => (B.gen.note i x k : DigitRing m) by
    choose col hc using all
    exact ⟨col, hc⟩
  intro m p
  by_cases seen : ∃ (σ : K →+* ℂ) (x : P.Y), x ∈ P.landing ∧
      ∃ b, (F.T m).push b (σ.comp p) = (F.frame m (a x)).toRingHom
  · obtain ⟨σ,x,hx,b,hb⟩ := seen
    refine ⟨fun i => (b⁻¹).val *ᵥ (fun k => (B.gen.note i x k : DigitRing m)), ?_⟩
    intro τ y hy c hc i
    obtain ⟨φ,q,eq⟩ := frame_conjugate F hb hc
    rw [eq, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_right]
    exact integral_note h (B.gen.note i x) (B.gen.note i y) (move x hx y hy φ q i) m
  · refine ⟨0, ?_⟩
    intro σ x hx b hb
    exact (seen ⟨σ,x,hx,b,hb⟩).elim

end Landings

/-- Choose the full set of columns for each algebraic frame. The choice
works simultaneously for all embeddings and all marks over the centre. -/
theorem composite_columns {H : Hall} (a : ∀ j, Pass H (O.U j))
    {X : ArithmeticSystem 2 H I} {h : X.Integral}
    (proj : ∀ s t (r : H.Route (H.loc s) (H.loc t)), h.trZ s t r =
      V.tr (x := fun j => (a j).lift s) (y := fun j => (a j).lift t)
        (fun j => (a j).sendLift s t r))
    (F : ArithmeticSystem.TorsorFrame h) {N : Type} (v : N → I → ℤ)
    (fixed : ∀ i, V.InvariantVector (v i)) {K : Type} [Field K] [Countable K] :
    ∃ col : ∀ m, (F.T m →+* K) → N → I → DigitRing m,
      ∀ m p (σ : K →+* ℂ) s (d : O.Same O.cp (fun j => (a j).lift s)),
      ∀ b, (F.T m).push b (σ.comp p) = (F.frame m s).toRingHom →
      ∀ i, b.val *ᵥ col m p i = fun k => (((V.shift d).val *ᵥ v i) k : DigitRing m) := by
  classical
  let y : H.Mark → O.Mark := fun s j => (a j).lift s
  suffices all : ∀ m (p : F.T m →+* K), ∃ col : N → I → DigitRing m,
      ∀ (σ : K →+* ℂ) s (d : O.Same O.cp (y s)),
      ∀ b, (F.T m).push b (σ.comp p) = (F.frame m s).toRingHom →
      ∀ i, b.val *ᵥ col i = fun k => (((V.shift d).val *ᵥ v i) k : DigitRing m) by
    choose col hc using all
    exact ⟨col, hc⟩
  intro m p
  by_cases seen : ∃ (σ : K →+* ℂ) (s : H.Mark), O.Same O.cp (y s) ∧
      ∃ b, (F.T m).push b (σ.comp p) = (F.frame m s).toRingHom
  · obtain ⟨σ,s,ds,b,hb⟩ := seen
    refine ⟨fun i => (b⁻¹).val *ᵥ (fun k => (((V.shift ds).val *ᵥ v i) k : DigitRing m)), ?_⟩
    intro τ t dt c hc i
    obtain ⟨φ,q,eq⟩ := frame_conjugate F hb hc
    have u : O.Along φ (y s) (y t) := by
      intro j
      ext d
      change φ ((O.U j).loc ((a j).lift s) d) = (O.U j).loc ((a j).lift t) d
      rw [(a j).loc_lift, (a j).loc_lift]
      exact q _
    have route : (fun j => (a j).sendLift s t (H.via φ q)) = u.route :=
      funext fun j => (a j).send_via ((a j).loc_lift s).symm ((a j).loc_lift t).symm φ q
    rw [eq, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_right, proj, route]
    exact invariant_level V ds dt u (fixed i) m
  · refine ⟨0, ?_⟩
    intro σ s d b hb
    exact (seen ⟨σ,s,d,b,hb⟩).elim

variable {J : Hall} {C : Cage J} {T : Type} [TopologicalSpace T]
    {P : MarkedLines T} {loc : T → J.A →+* ℂ}

/-- A landed mark on the placed line lies on the section of the cage. -/
theorem composite_landing (p : Placement C P loc) (z : P.Y) (hz : z ∈ P.landing) :
    C.W.loc (p.mark z) = C.originHom.pt (C.baseHom.pt (C.W.loc (p.mark z))) := by
  apply C.pt_ext
  · change _ = (C.baseHom.comp C.originHom).pt (C.baseHom.pt (C.W.loc (p.mark z)))
    rw [C.retract]
    rfl
  · change C.W.loc (p.mark z) C.w =
      C.baseHom.pt (C.W.loc (p.mark z)) (C.retraction C.w)
    rw [C.retraction_w, p.val]
    change P.z z = C.W.loc (p.mark z) (algebraMap J.A C.B C.aux)
    rw [p.base, p.aux]
    exact hz

/-- The integral generators of the placed composite block agree with
the arithmetic columns in the actual tower at every embedding of β. -/
theorem composite_notes (a : ∀ j, Pass C.W (O.U j))
    {X : ArithmeticSystem 2 C.W I} {h : X.Integral}
    (proj : ∀ s t (r : C.W.Route (C.W.loc s) (C.W.loc t)), h.trZ s t r =
      V.tr (x := fun j => (a j).lift s) (y := fun j => (a j).lift t)
        (fun j => (a j).sendLift s t r))
    (F : ArithmeticSystem.TorsorFrame h) (p : Placement C P loc) (B : MarkedBlock P I)
    (v : B.gen.Name → I → ℤ) (fixed : ∀ i, V.InvariantVector (v i))
    (δ : ∀ s, C.W.loc s = C.originHom.pt (C.baseHom.pt (C.W.loc s)) →
      O.Same O.cp (fun j => (a j).lift s))
    (note : ∀ i z, z ∈ P.landing → ∀ e,
      B.gen.note i z = (V.shift (δ (p.mark z) e)).val *ᵥ v i)
    (cusp : C.cusp) (large : C.large) (β : J.A →+* qbar) :
    ∃ notes : (p.block F B cusp large).Notes,
      ∀ (σ : qbar →+* ℂ) (t : T), loc t = σ.comp β →
        (p.block F B cusp large).MatchesFrame notes β σ t (p.frames F B cusp large) := by
  let : Countable qbar := show (qbar : Set ℂ).Countable from
    (Algebraic.countable ℚ ℂ).mono (fun _ h => mem_algebraicClosure_iff.mp h)
  obtain ⟨col,hc⟩ := composite_columns V a proj F v fixed (K := qbar)
  refine ⟨col, ?_⟩
  intro σ t _ m r _ b z _ hz hb i
  have e := composite_landing p z hz
  change b.val *ᵥ col m r i = fun k => (B.gen.note i z k : DigitRing m)
  rw [note i z hz e]
  exact hc m r σ (p.mark z) (δ (p.mark z) e) b hb i

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
