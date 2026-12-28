import SectionConjecture.LogBound.TraceCharts.OrdinaryReturn
import SectionConjecture.LogBound.TraceCharts.SeedVertices
import SectionConjecture.LogBound.TraceCharts.OrdinaryPoint
import SectionConjecture.LogBound.MarkedCharts.OrdinaryFibre

/-!
# The complex ticket at an ordinary seed vertex

Trmark 189–211. Start with the algebraic sheet in the graph and a
specified complex mark above the ordinary centre. The restriction of
the same sheet to the room gives a point of the actual frame torsor at
that mark. On the fibre its formal marking is constant at that point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open VolumeComparison Puiseux MovingGates
open scoped Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

open OAI.AlgebraicGeometry.ZilberPink.Availability

namespace SeedLine

variable [IsAlgClosed k] [IsDomain T]
  {c₀ : T} (R : SeedLine C p q P Q c₀)
  {F : SeedFrames R.cage.W} {b : ℕ} {e : ℕ+} (he : Nat.card (GL F.I (ZMod (2 ^ b))) ∣ e.val)
  (j : J) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (χ : C.P.Cover B.ring →+* qbar)

omit [IsAlgClosed k] [IsDomain T] in
/-- A rebased lift need only agree on the rational chart. The zero section
then gives the same evaluation on the moving hall. -/
theorem on_chart (x : C.P.Cover B.ring →+* ℂ) (u : B.Fibre)
    (hx : x.comp ((C.P.fromSpread B.ring).comp R.M.A.incl) =
      (σ.comp u.toRingHom).comp R.M.A.incl) :
    x.comp R.coverBase = R.M.D.point (σ.comp u.toRingHom) :=
  RingHom.ext fun z => RingHom.congr_fun hx (R.M.D.ev z)

/-- Descend the evaluation of a graph point to the original desk using
the factorization of the base map in the realization. -/
theorem desk_eval {D₀ : Hall} (b : Hom R.hall D₀) (ψ : D₀.A →+* T)
    (hb : R.M.D.incl.comp b.ψ = ψ) (x : C.P.Cover B.ring →+* ℂ)
    (m : D₀.Mark) (u : B.Fibre)
    (hx : x.comp ((C.P.fromSpread B.ring).comp R.M.A.incl) =
      (σ.comp u.toRingHom).comp R.M.A.incl)
    (hm : D₀.eval m = σ.comp (u.toRingHom.comp (q.comp ψ))) :
    D₀.eval m = (x.comp R.coverBase).comp b.ψ := by
  refine hm.trans (RingHom.ext fun z => ?_)
  have he : R.M.D.toSpread (b.ψ z) = q (ψ z) :=
    (RingHom.congr_fun R.M.D.toSpread_eq _).trans (congrArg q (RingHom.congr_fun hb z))
  exact (congrArg (σ.comp u.toRingHom) he.symm).trans (RingHom.congr_fun (R.on_chart x u hx) (b.ψ z)).symm

omit [IsAlgClosed k] [IsDomain T] in
/-- Only transport of the rational chart is needed, since the moving
chart is evaluated on its zero section. -/
theorem cover_transport (x y : C.P.Cover B.ring →+* ℂ) (φ : ℂ →+* ℂ)
    (h : φ.comp (x.comp ((C.P.fromSpread B.ring).comp R.M.A.incl)) =
      y.comp ((C.P.fromSpread B.ring).comp R.M.A.incl)) :
    φ.comp (x.comp R.coverBase) = y.comp R.coverBase :=
  RingHom.ext fun z => RingHom.congr_fun h (R.M.D.ev z)

local notation "r" => R.seedRoom he j

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)

/-- A chosen sheet, with both its central values and the full formal
marking on the fibre, on the specified lift of the ordinary vertex. -/
theorem ordinary_ticket (h : R.M.centre j ∉ R.M.line.holes)
    (δ : Sol χ (R.seedSheet he j)) (τ : qbar →+* ℂ) (v : R.cage.W.Mark)
    (base : ∀ u : R.M.D.R,
      R.cage.W.loc v (algebraMap R.M.D.R R.M.line.B u) = τ (χ (R.coverBase u)))
    (coord : R.cage.W.loc v R.M.line.w = τ (χ (R.coverBase (R.M.centre j)))) :
    ∃ (t : (r).M →+* qbar) (x : R.cage.W.Fiber v (F.level b)),
      (∀ z, t (algebraMap (r).E (r).M z) = δ (R.seedRes he j z)) ∧
      (∀ f, x f = τ (t ((r).take f))) ∧
      ∀ f, (TateSeeds.fibre U₀).run ((R.seedSampledVertex he j h₀ hb χ δ).1 f) =
        HahnSeries.C (t ((r).take f)) := by
  obtain ⟨t, ht, heq⟩ := ordinary_point r (SheetAlgebras.clear_comp (R.seedClear F b j) χ) h
    (δ.toRingHom.comp (R.seedRes he j)) (R.seedSheet_over he j h₀ hb χ δ)
  have hbase : (τ.comp (t.comp (r).take)).comp (algebraMap R.M.line.B (R.seedLevel F b).A) =
      (R.cage.W.loc v).toRingHom := by
    rw [RingHom.comp_assoc, heq]
    apply R.M.line.hom_ext
    · intro u
      rw [RingHom.comp_apply, PuncturedLineData.ptHom_base]
      exact (base u).symm
    · rw [RingHom.comp_apply, PuncturedLineData.ptHom_w]
      exact coord.symm
  let x : R.cage.W.Fiber v (F.level b) :=
    ⟨τ.comp (t.comp (r).take), RingHom.congr_fun hbase⟩
  refine ⟨t, x, ht, fun _ => rfl, ?_⟩
  have hx (z : (r).E) : t (algebraMap (r).E (r).M z) =
      MvPowerSeries.constantCoeff ((R.seedRoomLift he j h₀ hb χ δ).δ z) :=
    (ht z).trans (R.seedRoomLift_constant he j h₀ hb χ δ z).symm
  exact (R.seedRoomLift he j h₀ hb χ δ).ordinary_fibre h t hx

omit [IsAlgClosed k] [IsDomain T] in
/-- The central point of a graph above a fibre lift has the correct constants
for the moving hall, even though the lift is taken on the translated cover. -/
theorem cover_constants (x : C.P.Cover B.ring →+* ℂ) (u : B.Fibre)
    (hx : x.comp ((C.P.fromSpread B.ring).comp R.M.A.incl) =
      (σ.comp u.toRingHom).comp R.M.A.incl) (c : R.M.A.F) :
    x (R.coverBase (R.M.D.fieldMap c)) = σ c := by
  exact (RingHom.congr_fun (R.on_chart x u hx) (R.M.D.fieldMap c)).trans
    (R.M.D.point_fieldMap (fibre_point_spreadChart u) c)

/-- Start with the embedding on the cover. Use the very same embedding
on the prescribed desk marks and the ordinary vertex, retaining the
endpoint equations for both tickets. -/
theorem graph_return {D₀ : Hall} (b : Hom R.hall D₀) (ψ : D₀.A →+* T)
    (hb : R.M.D.incl.comp b.ψ = ψ)
    (h : R.M.centre j ∉ R.M.line.holes)
    (clear : SheetAlgebras.ClearOver R.M.line (R.M.centre j) R.coverBase)
    (x y : C.P.Cover B.ring →+* ℂ) (u v : B.Fibre)
    (hx : x.comp ((C.P.fromSpread B.ring).comp R.M.A.incl) =
      (σ.comp u.toRingHom).comp R.M.A.incl)
    (hy : y.comp ((C.P.fromSpread B.ring).comp R.M.A.incl) =
      (σ.comp v.toRingHom).comp R.M.A.incl)
    (φ : ℂ →+* ℂ) (hφ : φ.comp (x.comp R.coverBase) = y.comp R.coverBase)
    (m n : D₀.Mark)
    (hm : D₀.eval m = σ.comp (u.toRingHom.comp (q.comp ψ)))
    (hn : D₀.eval n = σ.comp (v.toRingHom.comp (q.comp ψ))) :
    φ.comp (D₀.eval m) = D₀.eval n ∧
    ∃ p₀ : EmbeddingReturn R.cage.W, p₀.φ = φ ∧
      D₀.eval m = (R.cage.W.eval p₀.x).comp (R.cage.baseHom.ψ.comp b.ψ) ∧
      (∀ z : R.M.D.R, R.cage.W.loc p₀.x (algebraMap R.M.D.R R.M.line.B z) =
        x (R.coverBase z)) ∧
      R.cage.W.loc p₀.x R.M.line.w = x (R.coverBase (R.M.centre j)) ∧
      (∀ z : R.M.D.R, R.cage.W.loc p₀.y (algebraMap R.M.D.R R.M.line.B z) =
        y (R.coverBase z)) ∧
      R.cage.W.loc p₀.y R.M.line.w = y (R.coverBase (R.M.centre j)) := by
  have hs := R.desk_eval b ψ hb x m u hx hm
  have ht := R.desk_eval b ψ hb y n v hy hn
  obtain ⟨p₀, hp, hbase, rest⟩ := R.ordinary_return j h clear x y
    (R.cover_constants x u hx) (R.cover_constants y v hy) φ hφ
  refine ⟨?_, p₀, hp, ?_, hbase, rest⟩
  · rw [hs, ht]
    exact RingHom.ext fun z => RingHom.congr_fun hφ (b.ψ z)
  · have hbase' : (R.cage.W.eval p₀.x).comp R.cage.baseHom.ψ = x.comp R.coverBase :=
      RingHom.ext hbase
    exact hs.trans (RingHom.ext fun z => (RingHom.congr_fun hbase' (b.ψ z)).symm)

end SeedLine
end SectionConjecture.LogBound.TraceCharts
