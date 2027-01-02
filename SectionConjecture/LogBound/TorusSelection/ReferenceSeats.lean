import SectionConjecture.LogBound.TorusSelection.ReferenceReading
import SectionConjecture.LogBound.TraceCharts.HotMark

/-!
# Ordinary seats over the prescribed lift

Trmark 188–211 and 299–318. Choose one mark and one comparison at each
ordinary vertex, including those shared by several comparisons. The
desk of a pair then has the two chosen marks as endpoints. At the
other vertices we keep points of the same fibre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.NumberTheory.Transcendence.OverPoint EtalePathAction

noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} {a : SeedLines C}
  {F : ∀ t, SeedFrames (a.line t).cage.W}
  [Fintype S] {levels : S → ℕ}
  {e₀ : ℕ+} {he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val}
  [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]

local notation "spread" => AtSpread.jointSpread a F levels e₀ he₀

open OAI.AlgebraicGeometry.ZilberPink Transport

variable (a F levels e₀ he₀) (origin : Sol C.P.zeroPoint (C.P.Cover B.ring))

local notation "atF" => markAtFibre a F levels origin
local notation "room" => AtOrder.room a F levels e₀ he₀

/-- Restriction to the base of the cage agrees with evaluation at the
original point of the spread, for every ordinary vertex. -/
theorem reference_base (v : Σ t, J t)
    (hc : (a.line v.1).M.centre v.2 ∉ (a.line v.1).M.line.holes) :
    (((atF).comp ((spread).centre v)).comp (TipRead.line (room v) hc)).comp
      (a.line v.1).cage.baseHom.ψ =
        (σ.comp (C.P.fibreEquiv B.ring origin).toRingHom).comp (a.line v.1).M.D.toSpread := by
  have h := actualDesk_tipBase_base (a := a) (F := F) (levels := levels) (e₀ := e₀)
    (he₀ := he₀) (v₁ := v) (v₂ := v) hc
  rw [← actualDesk_tipBase_at (v₂ := v) hc (atF)]
  refine RingHom.ext fun x => ?_
  refine (congrArg ((atF).comp (AtSpread.deskToW a v v)) (RingHom.congr_fun h x)).trans ?_
  exact (congrArg (atF) (AtSpread.deskToW_algebraMap a v v (a.deskInl v.1 v.1 x))).trans
    (markAtFibre_apply origin _)

/-- Every ordinary vertex of the spread admits a complex mark over
the prescribed fibre. In particular its constants have the given
embedding, even if the lift changed the evaluation of the parameters. -/
theorem exists_reference_mark (v : Σ t, J t)
    (hc : (a.line v.1).M.centre v.2 ∉ (a.line v.1).M.line.holes) :
    ∃ m : (a.line v.1).cage.W.Mark,
      ((atF).comp ((spread).centre v)).comp (TipRead.line (room v) hc) =
        ((a.line v.1).cage.W.loc m).toRingHom := by
  let R := a.line v.1
  let φ := ((atF).comp ((spread).centre v)).comp (TipRead.line (room v) hc)
  have comm (r : R.cage.W.E) : φ (algebraMap R.cage.W.E R.cage.W.A r) = r := by
    refine (congrArg φ (R.cage.baseHom.comm r).symm).trans ?_
    have h := RingHom.congr_fun (reference_base a F levels e₀ he₀ origin v hc)
      (algebraMap R.hall.E R.hall.A r)
    refine h.trans ?_
    change R.M.D.point (σ.comp (C.P.fibreEquiv B.ring origin).toRingHom) (R.M.D.fieldMap _) = _
    rw [R.M.D.point_fieldMap (fibre_point_spreadChart (C.P.fibreEquiv B.ring origin))]
    exact congrArg Subtype.val
      ((IntermediateField.equivMap R.M.A.F σ.toRatAlgHom).apply_symm_apply r)
  obtain ⟨m, hm⟩ := R.cage.W.surjective (⟨φ, comm⟩ : R.cage.W.Pt)
  exact ⟨m, congrArg Sol.toRingHom hm.symm⟩

/-- Use the same ordinary mark wherever the vertex occurs. -/
def referenceMark (v : Σ t, J t)
    (hc : (a.line v.1).M.centre v.2 ∉ (a.line v.1).M.line.holes) :
    (a.line v.1).cage.W.Mark :=
  (exists_reference_mark a F levels e₀ he₀ origin v hc).choose

/-- The reference mark lies over the central section of the room. -/
theorem referenceMark_loc (v : Σ t, J t)
    (hc : (a.line v.1).M.centre v.2 ∉ (a.line v.1).M.line.holes) :
    ((atF).comp ((spread).centre v)).comp (TipRead.line (room v) hc) =
      ((a.line v.1).cage.W.loc (referenceMark a F levels e₀ he₀ origin v hc)).toRingHom :=
  (exists_reference_mark a F levels e₀ he₀ origin v hc).choose_spec

/-- The two endpoints are evaluations of a single desk point. -/
def referenceSeat {v₁ v₂ : Σ t, J t}
    (hc₁ : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes)
    (hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes) :
    a.DeskSeat F levels e₀ he₀ (v₁ := v₁) (v₂ := v₂) hc₁ hc₂ where
  u := (atF).comp (AtSpread.deskToW a v₁ v₂)
  s₁ := referenceMark a F levels e₀ he₀ origin v₁ hc₁
  s₂ := referenceMark a F levels e₀ he₀ origin v₂ hc₂
  hs₁ := (actualDesk_tipBase_at hc₁ (atF)).trans
    (referenceMark_loc a F levels e₀ he₀ origin v₁ hc₁)
  hs₂ := (actualDesk_tipBase₂_at hc₂ (atF)).trans
    (referenceMark_loc a F levels e₀ he₀ origin v₂ hc₂)

/-- Prescribe the comparison at each ordinary vertex once. Repeated
uses of the same vertex therefore have the same room point. At a hole
take a point of its room over the same central section. -/
theorem reference_points
    (b : ∀ v : Σ t, J t, GL (F v.1).I (ZMod (2 ^ levels v.1))) :
    ∃ vertex : ∀ v, Sol ((atF).comp ((spread).centre v)) (room v).E,
      ∀ v hc, RoomFramed a F levels e₀ he₀ v hc (vertex v).toRingHom
        (referenceMark a F levels e₀ he₀ origin v hc) (b v) := by
  classical
  refine Classical.axiomOfChoice (r := fun v p => ∀ hc,
    RoomFramed a F levels e₀ he₀ v hc p.toRingHom
      (referenceMark a F levels e₀ he₀ origin v hc) (b v))
    (β := fun v => Sol ((atF).comp ((spread).centre v)) (room v).E) ?_
  intro v
  by_cases hc : (a.line v.1).M.centre v.2 ∉ (a.line v.1).M.line.holes
  · obtain ⟨p, hp⟩ := exists_roomFramed v hc
      (referenceMark_loc a F levels e₀ he₀ origin v hc) (b v)
    exact ⟨p, fun _ => hp⟩
  · obtain ⟨p⟩ := (room v).full ((atF).comp ((spread).centre v))
    exact ⟨p, fun h => (hc h).elim⟩

end SeedLines
end
end SectionConjecture.LogBound.TraceCharts
