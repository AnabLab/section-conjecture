import SectionConjecture.LogBound.TraceCharts.TipFrames
import SectionConjecture.LogBound.TraceCharts.FibreDecks

/-!
# One point of the spread from the frames of all vertices

Each vertex has one frame over the central section of its room.
Construct the point of the product from this family before inspecting
any of the edges. A coordinate read on its original geometric fibre
is the registered value, independently of the transport path.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors
open OAI.NumberTheory.Transcendence.OverPoint AlgebraicGeometry


namespace RoomPoints
variable {R A : Type} [CommRing R] [CommRing A] [ConnectedSpace (PrimeSpectrum R)]
  [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
  {x : (EtSite (Sp R)).pt} {V : Type}

/-- Read a coordinate by a prescribed path from its raw geometric fibre.
For an incidence on two frames this is one path on the pair. -/
theorem coordAt_path {c : Sol x.rv A → V}
    (hc : ∀ (g : EtPath x x) p, c (g.trSol p) = c p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (p : Sol x.rv A)
    {t : A →+* Ω} (q : EtPath x (ofRing (t.comp (algebraMap R A))))
    (ht : q.trSol p = point t) : coordAt x c t = c p := by
  rw [coordAt_eq_coordOf, ← ht, coordOf_trSol hc]
  unfold coordOf
  generalize Classical.choice (EtSite.path_nonempty x x) = g
  simpa only [Equiv.apply_symm_apply] using (hc g (g.trSol.symm p)).symm

end RoomPoints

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

/-- The complex mark of the original fibre, before any transport in the joint cover. -/
def markAtFibre (a : SeedLines C) (F : ∀ t, SeedFrames (a.line t).cage.W) (levels : S → ℕ)
    (x : Sol C.P.zeroPoint (C.P.Cover B.ring)) : AtSpread.W a →+* ℂ :=
  σ.comp (x.toRingHom.comp (AtSpread.toCover a F levels))

omit [Nontrivial (C.P.Cover B.ring)] [DecidableEq S] [∀ i, DecidableEq (J i)] in
theorem markAtFibre_apply (x : Sol C.P.zeroPoint (C.P.Cover B.ring)) (b : B.ring) :
    markAtFibre a F levels x (algebraMap B.ring (AtSpread.W a) b) =
      σ (C.P.fibreEquiv B.ring x b) := by
  simp only [markAtFibre, RingHom.comp_apply, AtSpread.toCover, IsLocalization.Away.lift_eq]
  rfl

local notation "spread" => AtSpread.jointSpread a F levels e₀ he₀

/-- Every occurrence of a vertex has this one prescribed projection on
the assembled tuple. This also covers vertices shared by two arrows. -/
theorem reference_tuple (w : AtSpread.W a →+* ℂ)
    (p : ∀ v, Sol (w.comp ((spread).centre v)) (AtOrder.room a F levels e₀ he₀ v).E) :
    ∃ t : Sol w (AtSpread.T a F levels e₀ he₀),
      ∀ v, t.toRingHom.comp ((spread).frame v) = (p v).toRingHom := by
  let s := fun v => (SheetAlgebras.solEquiv (AtOrder.room a F levels e₀ he₀ v)
    (AtSpread.clearW a v) w).symm (p v)
  let t := (MarkingAlgebra.solEquiv (A := AtSpread.sheet a F levels e₀ he₀) w).symm s
  refine ⟨t, fun v => RingHom.ext fun z => ?_⟩
  have hs : MarkingAlgebra.solEquiv w t = s :=
    (MarkingAlgebra.solEquiv w).apply_symm_apply s
  change MarkingAlgebra.solEquiv w t v
    (SheetAlgebras.res _ (AtSpread.clearW a v) z) = p v z
  rw [hs]
  exact congrArg (fun q : Sol (w.comp ((spread).centre v)) (AtOrder.room a F levels e₀ he₀ v).E =>
    q z) ((SheetAlgebras.solEquiv _ (AtSpread.clearW a v) w).apply_symm_apply (p v))

end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
