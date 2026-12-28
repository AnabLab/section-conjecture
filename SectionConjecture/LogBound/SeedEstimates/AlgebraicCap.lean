import SectionConjecture.LogBound.SeedEstimates.CapTransport
import SectionConjecture.LogBound.SeedEstimates.HealedRoom
import SectionConjecture.LogBound.SeedEstimates.IssuedReturn
import SectionConjecture.LogBound.TraceCharts.RoomMarks
import SectionConjecture.LogBound.TraceCharts.SheetAlgebras
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFibers

/-!
# The cap on the full ordered frame level

Trmark 155–174, 187–220. Keep the full frame on the punctured line.
Reduction to a lower label level occurs only in the program, after
reading the chosen level. At identical levels the read and deck maps
can both be the identity.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds PuiseuxBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open scoped Alphabet

local instance : Digit := ⟨2, Nat.prime_two⟩

open scoped TensorProduct

private theorem tensor_side {B S : Type} [CommRing B] [CommRing S]
    (f : B →+* S) (U : Type) [CommRing U] [Algebra B U]
    [Module.Finite B U] [Algebra.Etale B U] :
    ∃ (K : Type) (_ : CommRing K) (_ : Algebra S K)
      (_ : Module.Finite S K) (_ : Algebra.Etale S K) (i : U →+* K),
      i.comp (algebraMap B U) = (algebraMap S K).comp f ∧
      ∀ {P : Type} [CommRing P] (x : S →+* P),
        ∃ a : Sol x K ≃ Sol (x.comp f) U,
          ∀ m, (a m).toRingHom = m.toRingHom.comp i := by
  let := f.toAlgebra
  let K := S ⊗[B] U
  let i : U →ₐ[B] K := Algebra.TensorProduct.includeRight
  refine ⟨K, inferInstance, inferInstanceAs (Algebra S K), inferInstance, inferInstance,
    i.toRingHom, RingHom.ext fun b => ?_, fun x => ⟨Sol.tensorEquiv, fun _ => rfl⟩⟩
  exact (i.commutes b).trans (IsScalarTower.algebraMap_apply B S K b)

/-- At a faithful level, the issued reading determines the full frame. -/
theorem read_injective
    {B D G H : Type} [CommRing B] [CommRing D] [Group G] [Group H]
    (F : Torsor D G) (T : Torsor B H) (read : F →+* T) (deck : H →* G)
    (faithful : Function.Injective deck)
    (push : ∀ g (v : T →+* ℂ), F.push (deck g) (v.comp read) = (T.push g v).comp read)
    {x : B →+* ℂ} (y z : Sol x T)
    (eq : y.toRingHom.comp read = z.toRingHom.comp read) : y = z := by
  obtain ⟨g, rfl⟩ := (T.bijective_pushSol y).surjective z
  let v := y.toRingHom.comp read
  let u : Sol (v.comp (algebraMap D F)) F := ⟨v, fun _ => rfl⟩
  have hg : g = 1 := by
    apply faithful
    rw [map_one]
    apply (F.bijective_pushSol u).injective
    change F.pushSol (deck g) u = F.pushSol 1 u
    rw [F.pushSol_one]
    exact Sol.ext fun a => RingHom.congr_fun ((push g y.toRingHom).trans eq.symm) a
  change y = T.pushSol g y
  rw [hg, T.pushSol_one]

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}

/-- A unit off the face that is already a unit modulo the parameter
is a unit on the entire chart. -/
private theorem unit_across (e : ℕ+) {b : E.A} (hb : IsUnit b)
    (h : IsUnit (E.loc (E.t ^ e.val + b))) : IsUnit (E.t ^ e.val + b) := by
  let := E.loc.toAlgebra
  have : IsLocalization.Away E.t W := E.away
  obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff E.t
    (S := W) (y := E.t ^ e.val + b)).mp h
  have cop : IsCoprime (E.t ^ e.val + b) E.t := by
    apply (IsCoprime.pow_right_iff e.pos).mp
    obtain ⟨a, ha⟩ := isUnit_iff_exists_inv'.mp hb
    exact ⟨a, -a, by rw [mul_add, neg_mul, add_right_comm, add_neg_cancel, zero_add, ha]⟩
  exact cop.pow_right.isUnit_of_dvd hn

variable {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A}
    {c : A} {e : ℕ+} {F : Torsor C.B G}

private theorem shade_unit (h : c ∈ C.holes)
    (rail : Polynomial A →+* E.A) (root : rail Polynomial.X = E.t)
    (p : C.B →+* W)
    (base : ∀ a, p (algebraMap A C.B a) = E.loc (rail (Polynomial.C a)))
    (coord : p C.w = E.loc (rail (Polynomial.C c + Polynomial.X ^ e.val))) :
    IsUnit (rail (shade C c e)) := by
  classical
  rw [shade, map_prod, IsUnit.prod_iff]
  intro i hi
  obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
  rw [map_add, map_pow, root]
  apply unit_across (E := E) e (((C.sep c h i mem ne.symm).map Polynomial.C).map rail)
  have hv := (C.w_clear i mem).map p
  rw [map_sub, coord, base, ← map_sub, ← map_sub] at hv
  rw [← root, ← map_pow, ← map_add, map_sub Polynomial.C, ← add_sub_assoc, add_comm]
  exact hv

private theorem open_map (r : Room c F e) (hr : Reads r)
    (rail : Polynomial A →+* E.A) (root : rail Polynomial.X = E.t)
    (i : r.D →+* E.A) (hi : ∀ t, i (algebraMap (Polynomial A) r.D t) = rail t)
    (p : C.B →+* W)
    (base : ∀ a, p (algebraMap A C.B a) = E.loc (rail (Polynomial.C a)))
    (coord : p C.w = E.loc (rail (Polynomial.C c + Polynomial.X ^ e.val)))
    {K : Type} [CommRing K] [Algebra W K] (v : F →+* K)
    (hv : ∀ b, v (algebraMap C.B F b) = algebraMap W K (p b)) :
    ∃ op : r.M →+* K,
      (∀ a, op (algebraMap r.E r.M (algebraMap r.D r.E a)) =
        algebraMap W K (E.loc (i a))) ∧
      op.comp r.take = v := by
  have unit : IsUnit (E.loc E.t) := by
    let := E.loc.toAlgebra
    have : IsLocalization.Away E.t W := E.away
    exact IsLocalization.Away.algebraMap_isUnit E.t (S := W)
  refine hr ((algebraMap W K).comp (E.loc.comp i)) ?_ v ?_ ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, hi, root]
    exact unit.map _
  · intro a
    rw [hv, base, RingHom.comp_apply, RingHom.comp_apply, hi]
  · rw [hv, coord, RingHom.comp_apply, RingHom.comp_apply, hi]

/-- Read a prescribed punctured sheet in a given room. The choice of
base map precedes the choice of sheet and any change of its frame. -/
theorem on_issued_room (r : Room c F e) (hr : Reads r) (h : c ∈ C.holes)
    (rail : Polynomial A →+* E.A) (root : rail Polynomial.X = E.t) (p : C.B →+* W)
    (base : ∀ a, p (algebraMap A C.B a) = E.loc (rail (Polynomial.C a)))
    (coord : p C.w = E.loc (rail (Polynomial.C c + Polynomial.X ^ e.val))) :
    ∃ i : r.D →+* E.A, (∀ t, i (algebraMap (Polynomial A) r.D t) = rail t) ∧
      ∀ {K : Type} [CommRing K] [Algebra W K] (v : F →+* K),
        (∀ b, v (algebraMap C.B F b) = algebraMap W K (p b)) →
        ∃ op : r.M →+* K,
          (op.comp (algebraMap r.E r.M)).comp (algebraMap r.D r.E) =
            (algebraMap W K).comp (E.loc.comp i) ∧ op.comp r.take = v := by
  have unit := shade_unit h rail root p base coord
  let i : r.D →+* E.A := IsLocalization.Away.lift _ unit
  have hi (t) : i (algebraMap (Polynomial A) r.D t) = rail t :=
    IsLocalization.Away.lift_eq _ unit t
  refine ⟨i, hi, ?_⟩
  intro K _ _ v hv
  obtain ⟨op, along, reads⟩ := open_map r hr rail root i hi p base coord v hv
  exact ⟨op, RingHom.ext along, reads⟩

/-- The exponent of the issued root is the order on the active cusp axis. -/
theorem wire_order {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (w : ArchSlice.Wire L ℓ σ) : ℓ.d = w.M.e := by
  have h := w.orders false
  rw [w.cusp, w.fits.root_kept none w.fits.kept] at h
  exact h.symm

section

open TraceCharts EtalePathAction

private theorem first_sheet (r : Room c F e) (full : FullRoom r)
    {x : r.D →+* ℂ} (s : Sol x r.E) (hs : s r.peg ≠ 0)
    (a : r.M →+* ℂ) (base : ∀ t, a (algebraMap r.E r.M (r.rail t)) =
      x (algebraMap (Polynomial A) r.D t))
    (mark : a.comp r.take = RoomMarks.mark r s.toRingHom hs) :
    s.toRingHom = a.comp (algebraMap r.E r.M) := by
  have punct : RoomMarks.punct r s.toRingHom hs = a := by
    apply full.ext
    · intro t
      exact (RoomMarks.punct_algebraMap r s.toRingHom hs (r.rail t)).trans
        ((s.commutes _).trans (base t).symm)
    · exact fun t => (RingHom.congr_fun mark t).symm
  rw [← punct]
  exact (RingHom.ext (RoomMarks.punct_algebraMap r s.toRingHom hs)).symm

private theorem final_sheet (r : Room c F e) (t : r.E →+* ℂ) (a : r.M →+* ℂ)
    (along : t = a.comp (algebraMap r.E r.M)) :
    ∃ ht : t r.peg ≠ 0, a.comp r.take = RoomMarks.mark r t ht := by
  have : IsLocalization.Away r.peg r.M := r.away
  have ht : t r.peg ≠ 0 := by
    rw [along]
    exact ((IsLocalization.Away.algebraMap_isUnit r.peg (S := r.M)).map a).ne_zero
  have final : RoomMarks.punct r t ht = a := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r.peg)
    exact (RingHom.ext (RoomMarks.punct_algebraMap r t ht)).trans along
  exact ⟨ht, congrArg (fun b => RingHom.comp b r.take) final.symm⟩

private theorem via_open [ConnectedSpace (PrimeSpectrum W)]
    (r : Room c F e) [ConnectedSpace (PrimeSpectrum r.D)] (full : FullRoom r)
    (j : r.D →+* W) {K : Type} [CommRing K] [Algebra W K]
    [Module.Finite W K] [Algebra.Etale W K] (op : r.M →+* K)
    (comm : ∀ a, op (algebraMap r.E r.M (algebraMap r.D r.E a)) =
      algebraMap W K (j a))
    {u v : W →+* ℂ} (q : Tangent.Route u v) (b : Sol u K) (s : Sol (u.comp j) r.E)
    (hs : s r.peg ≠ 0)
    (first : (b.toRingHom.comp op).comp r.take = RoomMarks.mark r s.toRingHom hs) :
    let t := sol (send j rfl rfl q) s
    ∃ ht : t r.peg ≠ 0, ((sol q b).toRingHom.comp op).comp r.take =
      RoomMarks.mark r t.toRingHom ht := by
  have init := first_sheet r full s hs (b.toRingHom.comp op) (fun t =>
    (congrArg b.toRingHom (comm _)).trans (b.commutes _)) first
  have along := natural j (Tangent.seat j rfl) (Tangent.seat j rfl)
    (op.comp (algebraMap r.E r.M)) (RingHom.ext comm) q s b init
  exact final_sheet r _ ((sol q b).toRingHom.comp op) along

/-- Continue the full frame selected on the opening ray along a path
on the punctured chart. Its reading on the level is the marking of
the continued room sheet. Both projections use the same path. -/
theorem projected_frame [ConnectedSpace (PrimeSpectrum W)]
    (r : Room c F e) [ConnectedSpace (PrimeSpectrum r.D)]
    (full : FullRoom r) (hr : Reads r)
    (rail : Polynomial A →+* E.A) (root : rail Polynomial.X = E.t)
    (i : r.D →+* E.A) (hi : i.comp (algebraMap (Polynomial A) r.D) = rail)
    {B T : Type} [CommRing B] [CommRing T] [ConnectedSpace (PrimeSpectrum B)]
    [Algebra B T] [Module.Finite B T] [Algebra.Etale B T]
    (m : B →+* W) (line : C.B →+* B) (read : F →+* T)
    (cover : read.comp (algebraMap C.B F) = (algebraMap B T).comp line)
    (base : ∀ a, m (line (algebraMap A C.B a)) = E.loc (rail (Polynomial.C a)))
    (coord : m (line C.w) = E.loc (rail (Polynomial.C c + Polynomial.X ^ e.val)))
    {u v : W →+* ℂ} {x y : B →+* ℂ} (eu : u.comp m = x) (ev : v.comp m = y)
    (q : Tangent.Route u v) (w : Sol x T) (s : Sol (u.comp (E.loc.comp i)) r.E)
    (hs : s r.peg ≠ 0)
    (first : w.toRingHom.comp read = RoomMarks.mark r s.toRingHom hs) :
    let t := sol (send (E.loc.comp i) rfl rfl q) s
    ∃ ht : t r.peg ≠ 0, (sol (send m eu ev q) w).toRingHom.comp read =
      RoomMarks.mark r t.toRingHom ht := by
  obtain ⟨K, _, _, _, _, lift, hlift, lifts⟩ := tensor_side m T
  have exists_lift : ∃ w₀ : Sol u K, w.toRingHom = w₀.toRingHom.comp lift := by
    subst x
    obtain ⟨a, ha⟩ := lifts u
    exact ⟨a.symm w, (congrArg Sol.toRingHom (a.apply_symm_apply w).symm).trans (ha _)⟩
  obtain ⟨w₀, eq⟩ := exists_lift
  have hv (b) : (lift.comp read) (algebraMap C.B F b) =
      algebraMap W K (m (line b)) :=
    (congrArg lift (RingHom.congr_fun cover b)).trans (RingHom.congr_fun hlift (line b))
  obtain ⟨op, comm, take⟩ := open_map r hr rail root i (RingHom.congr_fun hi)
    (m.comp line) base coord (lift.comp read) hv
  have last : (sol (send m eu ev q) w).toRingHom = (sol q w₀).toRingHom.comp lift :=
    natural m (Tangent.seat m eu) (Tangent.seat m ev) lift hlift q w w₀ eq
  rw [eq, RingHom.comp_assoc, ← take, ← RingHom.comp_assoc] at first
  rw [last, RingHom.comp_assoc, ← take]
  exact via_open r full (E.loc.comp i) op comm q w₀ s hs first

end

private theorem restrict_open (r : Room c F e)
    {K J : Type} [CommRing K] [CommRing J] (cap : r.E →+* J)
    (op : r.M →+* K) (inc : J →+* K)
    (punct : op.comp (algebraMap r.E r.M) = inc.comp cap)
    {y z : K →+* ℂ} (eq : y.comp inc = z.comp inc) : y.comp op = z.comp op := by
  have : IsLocalization.Away r.peg r.M := r.away
  apply IsLocalization.ringHom_ext (Submonoid.powers r.peg)
  rw [RingHom.comp_assoc, RingHom.comp_assoc, punct, ← RingHom.comp_assoc, eq,
    RingHom.comp_assoc]

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (w : ArchSlice.Wire L ℓ σ) [IsDomain w.S.A]
    {Z : Hall} {X : ArithmeticSystem 2 Z L.n} {integral : X.Integral}
    (tower : ArithmeticSystem.TorsorFrame integral) (n : ℕ)

/-- Construct the room and both finite étale algebras on the given line.
The whole tower fibre lifts before the initial mark or the angles are chosen.
All hypotheses are identities of the line and the prescribed full frame level. -/
theorem construction
    (cusp : w.S.c ∈ w.S.C.holes)
    (rail : Polynomial w.S.A →+* E.A) (root : rail Polynomial.X = E.t)
    (line : w.S.C.B →+* Z.A) (map : Z.A →+* W)
    (base : ∀ a, map (line (algebraMap w.S.A w.S.C.B a)) =
      E.loc (rail (Polynomial.C a)))
    (coord : map (line w.S.C.w) =
      E.loc (rail (Polynomial.C w.S.c + Polynomial.X ^ (ℓ.d : ℕ))))
    (read : w.M.F.A →+* tower.T n)
    (cover : read.comp (algebraMap w.S.C.B w.M.F.A) =
      (algebraMap Z.A (tower.T n)).comp line)
    (deck : GL L.n (ZMod (2 ^ n)) →* w.M.G) (faithful : Function.Injective deck)
    (push : ∀ g (v : tower.T n →+* ℂ),
      w.M.F.push (deck g) (v.comp read) = ((tower.T n).push g v).comp read) :
    ∃ (r : Room w.S.c w.M.F w.M.e) (_ : ConnectedSpace (PrimeSpectrum r.D))
    (C : Extension E) (cap : r.E →+* C.J) (op : r.M →+* C.K)
    (lift : tower.T n →+* C.K),
    TraceCharts.FullRoom r ∧ Reads r ∧
    cap.comp r.rail = (algebraMap E.A C.J).comp rail ∧
    op.comp (algebraMap r.E r.M) = C.inc.comp cap ∧
    op.comp r.take = lift.comp read ∧
    lift.comp (algebraMap Z.A (tower.T n)) = (algebraMap W C.K).comp map ∧
    ∀ (u₀ : W →+* ℂ) (y₀ : Z.Mark), u₀.comp map = (Z.loc y₀).toRingHom →
      ∀ z : Sol (Z.loc y₀).toRingHom (tower.T n),
        ∃ m : Sol u₀ C.K, m.toRingHom.comp lift = z.toRingHom := by
  rw [wire_order w] at coord
  obtain ⟨r, hfull, hr⟩ := healed_reads cusp w.M.F w.M.pitch
  have : IsDomain r.D := TraceCharts.SheetAlgebras.isDomain r
  obtain ⟨i, hi, extend⟩ := on_issued_room r hr cusp rail root (map.comp line) base coord
  obtain ⟨J, _, _, _, _, cap, hcap, caps⟩ := tensor_side i r.E
  obtain ⟨K, _, _, _, _, lift, hlift, lifts⟩ := tensor_side map (tower.T n)
  have hv (b) : (lift.comp read) (algebraMap w.S.C.B w.M.F b) =
      algebraMap W K (map (line b)) := by
    exact (congrArg lift (RingHom.congr_fun cover b)).trans (RingHom.congr_fun hlift (line b))
  obtain ⟨op, hop, read_op⟩ :=
    extend (lift.comp read) hv
  let β := (algebraMap W K).comp E.loc
  obtain ⟨a, ha⟩ := caps β
  let s : Sol (β.comp i) r.E := ⟨op.comp (algebraMap r.E r.M), RingHom.congr_fun hop⟩
  let inc := a.symm s
  have punct : op.comp (algebraMap r.E r.M) = inc.toRingHom.comp cap :=
    (congrArg Sol.toRingHom (a.apply_symm_apply s).symm).trans (ha inc)
  have inj (u : W →+* ℂ) (y z : Sol u K)
      (eq : y.toRingHom.comp inc.toRingHom = z.toRingHom.comp inc.toRingHom) : y = z := by
    have he := restrict_open r cap op inc.toRingHom punct eq
    obtain ⟨b, hb⟩ := lifts u
    apply b.injective
    apply read_injective w.M.F (tower.T n) read deck faithful push
    rw [hb, hb, RingHom.comp_assoc, RingHom.comp_assoc, ← read_op, ← RingHom.comp_assoc,
      he, RingHom.comp_assoc]
  refine ⟨r, inferInstance, {
    J := J
    K := K
    inc := inc.toRingHom
    comm := RingHom.ext inc.commutes
    inj := inj
  }, cap, op, lift, hfull, hr, ?_, punct, read_op, hlift, ?_⟩
  · exact RingHom.ext fun t =>
      (RingHom.congr_fun hcap (algebraMap (Polynomial w.S.A) r.D t)).trans
        (congrArg (algebraMap E.A J) (hi t))
  · intro u₀ y₀ hu z
    obtain ⟨b, hb⟩ := lifts u₀
    obtain ⟨m, hm⟩ := b.surjective (z.ofEq hu.symm)
    exact ⟨m, (hb m).symm.trans (congrArg Sol.toRingHom hm)⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
