import OAI.NumberTheory.Transcendence.Fields.CountableImages
import SectionConjecture.LogBound.SeedEstimates.PairedBells
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFrame

/-!
# The arithmetic identity column on the auxiliary section

For trmark 164–220 the two detector arms restrict to the same morphism
on the auxiliary base. Transport along this base therefore preserves
the identity, including between distinct arithmetic realizations of the
same algebraic point. Work in the two given markings on each end.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.Diagonal

open OAI.AlgebraicGeometry.ZilberPink Transport HodgeMetric
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix
open SectionConjecture.LogBound.LegendreBlock

local instance : Digit := ⟨2, Nat.prime_two⟩

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
    {n : Type} [DecidableEq n] [Fintype n]
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {H J : Hall}
    {a : Marking P H} {V : PeriodVariation B n} {f g : Pass H B.U}
    (D : Diagonal a V f g)

private theorem sectionQ₂ (x : P.Y) (hx : x ∈ P.landing) :
    GeneralLinearGroup.map (algebraMap ℤ ℚ_[2]) (D.sectionZ x hx) =
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) (V.shift _ _ (D.same x hx)) := by
  rw [← D.shiftQ]
  apply Units.ext
  ext i j
  change algebraMap ℤ ℚ_[2] _ = algebraMap ℚ ℚ_[2] (algebraMap ℤ ℚ _)
  simp [sectionZ]

variable (l : MarkedSystems.Hom J H) (eq : g.toHom.comp l = f.toHom.comp l)
    {x y : P.Y} (hx : x ∈ P.landing) (hy : y ∈ P.landing)
    {s t : J.Pt} (i : l.pt s = H.loc (a.mark x)) (j : l.pt t = H.loc (a.mark y))
    (r : J.Route s t)

include eq in
/-- The two transports are intertwined by the actual changes of marking
at the two ends of an arbitrary arithmetic path in the auxiliary base. -/
theorem note_tr :
    ((system V f g).tr (a.mark x) (a.mark y) (l.send i j r)).val *ᵥ
      (fun k => (D.note false x hx k : ℚ_[2])) = fun k => (D.note false y hy k : ℚ_[2]) := by
  have sq : (B.U.dock (D.same x hx)).trans (f.sendLift _ _ (l.send i j r)) =
      (g.sendLift _ _ (l.send i j r)).trans (B.U.dock (D.same y hy)) := by
    unfold Pass.sendLift
    rw [← Hom.comp_send, ← Hom.comp_send]
    exact Hom.send_dock_square _ _ eq _ _ _ _ _ _ r
  have path := congrArg (V.tr (g.lift (a.mark x)) (f.lift (a.mark y))) sq
  rw [V.tr_trans (t := f.lift (a.mark x)), V.tr_trans (t := g.lift (a.mark y)),
    V.tr_dock, V.tr_dock, ← D.sectionQ₂ x hx, ← D.sectionQ₂ y hy] at path
  let A := (V.toArithmeticSystem.pull f).tr (a.mark x) (a.mark y) (l.send i j r)
  let M := (V.toArithmeticSystem.pull g).tr (a.mark x) (a.mark y) (l.send i j r)
  let C := GeneralLinearGroup.map (algebraMap ℤ ℚ_[2]) (D.sectionZ x hx)
  let C' := GeneralLinearGroup.map (algebraMap ℤ ℚ_[2]) (D.sectionZ y hy)
  change A * C = C' * M at path
  change (glTens (A, glDual M)).val *ᵥ (fun k => C.val k.1 k.2) = fun k => C'.val k.1 k.2
  rw [acting, path, mul_inv_cancel_right]

variable {h : (system V f g).Integral}

include eq in
theorem note_level (h : (system V f g).Integral) (m : ℕ) :
    (ArithmeticSystem.toDigitRing m (h.trZ (a.mark x) (a.mark y) (l.send i j r))).val *ᵥ
      (fun k => (D.note false x hx k : DigitRing m)) =
        fun k => (D.note false y hy k : DigitRing m) := by
  let Z := h.trZ (a.mark x) (a.mark y) (l.send i j r)
  have hz : Z.val *ᵥ (fun k => (D.note false x hx k : ℤ_[2])) =
      fun k => (D.note false y hy k : ℤ_[2]) := by
    funext k
    apply IsFractionRing.injective ℤ_[2] ℚ_[2]
    let up := algebraMap ℤ_[2] ℚ_[2]
    rw [RingHom.map_mulVec, map_intCast]
    have he := D.note_tr l eq hx hy i j r
    rw [← h.up_trZ] at he
    simpa only [Function.comp_def, map_intCast] using!
      (congrFun he k : (Z.val.map up *ᵥ _) k = _)
  funext k
  have he := congrArg (PadicInt.toZModPow m) (congrFun hz k)
  rw [RingHom.map_mulVec] at he
  simpa only [Function.comp_def, map_intCast] using! he

private theorem free {R G : Type} [CommRing R] [Group G]
    (U : Torsor R G) (p : U →+* ℂ) {b c : G} (e : U.push b p = U.push c p) : b = c := by
  let v : Sol (p.comp (algebraMap R U)) U := ⟨p, fun _ => rfl⟩
  apply (U.bijective_pushSol v).injective
  ext u
  exact DFunLike.congr_fun e u

variable (F : ArithmeticSystem.TorsorFrame h) {K : Type} [Field K] [Countable K]

include eq i j in
/-- The same algebraic frame and the same base point in two embeddings.
The two changes to the marked frames differ by the actual reduction
of the arithmetic transport. -/
private theorem same_frame (β : J.A →+* K) (m : ℕ) (p : F.T m →+* K)
    (σ τ : K →+* ℂ) (hs : s.toRingHom = σ.comp β) (ht : t.toRingHom = τ.comp β)
    (b c : GL (n × n) (DigitRing m))
    (hb : (F.T m).push b (σ.comp p) = (F.frame m (a.mark x)).toRingHom)
    (hc : (F.T m).push c (τ.comp p) = (F.frame m (a.mark y)).toRingHom) :
    c.val *ᵥ ((b⁻¹).val *ᵥ (fun k => (D.note false x hx k : DigitRing m))) =
      fun k => (D.note false y hy k : DigitRing m) := by
  obtain ⟨e,he⟩ := Fields.conjugate_of_countable σ τ (Set.countable_range _)
    (fun k => (map_eq_zero_iff _ σ.injective).trans (map_eq_zero_iff _ τ.injective).symm)
  have q : ∀ a, e.toRingHom (s a) = t a := by
    intro d
    change e (s.toRingHom d) = t.toRingHom d
    rw [hs, ht]
    exact he _
  let u := J.via e.toRingHom q
  let M := ArithmeticSystem.toDigitRing m (h.trZ _ _ (l.send i j u))
  have htr : (F.T m).push M ((F.T m).push b (τ.comp p)) =
      (F.frame m (a.mark y)).toRingHom := by
    have tr := congrArg Sol.toRingHom (F.tr_frame m (a.mark x) (a.mark y) (l.send i j u))
    rw [Torsor.pushSol_toRingHom] at tr
    refine Eq.trans (congrArg ((F.T m).push M) ?_) tr
    unfold u
    rw [Hom.send_via, Hall.sol_via, ← hb]
    ext d
    exact (he _).symm
  have ec : c = M * b := free (F.T m) (τ.comp p) (by rw [Torsor.push_mul, hc, htr])
  rw [ec, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_right]
  exact D.note_level l eq hx hy i j u h m

include eq in
/-- Choose all columns at an algebraic base point before the embedding,
the mark on the auxiliary section and the change to its tagged frame.
No choice of column depends on a distinguished embedding. -/
theorem columns (β : J.A →+* K) :
    ∃ col : ∀ m, (F.T m →+* K) → n × n → DigitRing m,
      ∀ m p (σ : K →+* ℂ) (s : J.Pt), s.toRingHom = σ.comp β →
      ∀ x (hx : x ∈ P.landing), l.pt s = H.loc (a.mark x) →
      ∀ b, (F.T m).push b (σ.comp p) = (F.frame m (a.mark x)).toRingHom →
        b.val *ᵥ col m p = fun k => (D.note false x hx k : DigitRing m) := by
  classical
  suffices all : ∀ m (p : F.T m →+* K), ∃ v : n × n → DigitRing m,
      ∀ (σ : K →+* ℂ) (s : J.Pt), s.toRingHom = σ.comp β →
      ∀ x (hx : x ∈ P.landing), l.pt s = H.loc (a.mark x) →
      ∀ b, (F.T m).push b (σ.comp p) = (F.frame m (a.mark x)).toRingHom →
        b.val *ᵥ v = fun k => (D.note false x hx k : DigitRing m) by
    choose v hv using all
    exact ⟨v, hv⟩
  intro m p
  by_cases seen : ∃ (σ : K →+* ℂ) (s : J.Pt), s.toRingHom = σ.comp β ∧
      ∃ x, x ∈ P.landing ∧ l.pt s = H.loc (a.mark x) ∧
        ∃ b, (F.T m).push b (σ.comp p) = (F.frame m (a.mark x)).toRingHom
  · obtain ⟨σ,s,hs,x,hx,i,b,hb⟩ := seen
    refine ⟨(b⁻¹).val *ᵥ (fun k => (D.note false x hx k : DigitRing m)), ?_⟩
    intro τ t ht y hy j c hc
    exact D.same_frame l eq hx hy i j F β m p σ τ hs ht b c hb hc
  · refine ⟨0, ?_⟩
    intro σ s hs x hx i b hb
    exact (seen ⟨σ,s,hs,x,hx,i,b,hb⟩).elim

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.Diagonal
