import SectionConjecture.LogBound.TraceCharts.FibreDecks

/-!
# The loop orbit of a room point

Part of #2120 (H instruction (c), one orbit). An incidence written in the frame of one vertex is
read on the room of that vertex (`SpreadIncidence.ofRoom`). Its coordinate is a finite
coordinate on the geometric points of the room over a base point, constant along étale loops.
The finest such coordinate is the loop orbit of the point (`RoomPoints.orbit`): every
loop-invariant coordinate is a function of it (`RoomPoints.eq_of_orbit_eq`).

A change of frame `roomDeck v γ` commutes with étale transport (`trSol_comp` of openai/math), so
it carries loop orbits to loop orbits (`RoomPoints.orbit_comp`). The incidence of the loop orbit
at a vertex (`SpreadIncidence.ofRoomOrbit`) is therefore equivariant
(`SpreadIncidence.ofRoomOrbit_equivariant`), and `JointSpread.fibreOrbit_of_decks` applies to it.

The same holds on the actual desk of two vertices (`SpreadIncidence.ofActualPairOrbit`). With
both vertices equal it reads one frame on its central sheet over the desk. Its loops are those of
the desk, fewer than those of the room base, so its orbit is the finer coordinate.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.NumberTheory.Transcendence.OverPoint

/-! ### Loop orbits -/

namespace RoomPoints

variable {R A : Type} [CommRing R] [CommRing A] [ConnectedSpace (PrimeSpectrum R)]
  [Algebra R A] [Algebra.Etale R A] [Module.Finite R A] (x : (EtSite (Sp R)).pt)

/-- The loop orbit of a geometric point over `x`: its images under transport along the étale
loops at `x`. -/
def orbit (s : Sol x.rv A) : Set (Sol x.rv A) :=
  Set.range fun g : EtPath x x => g.trSol s

/-- The loop orbit is constant along étale loops. -/
theorem orbit_trSol (g : EtPath x x) (s : Sol x.rv A) : orbit x (g.trSol s) = orbit x s := by
  ext s'
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨g.trans h, by beta_reduce; rw [Site.FPath.trSol_trans]; rfl⟩
  · rintro ⟨h, rfl⟩
    refine ⟨g.symm.trans h, ?_⟩
    beta_reduce
    rw [Site.FPath.trSol_trans, Equiv.trans_apply, Site.FPath.trSol_symm,
      Equiv.symm_apply_apply]

/-- A point lies in its own loop orbit. -/
theorem mem_orbit (s : Sol x.rv A) : s ∈ orbit x s :=
  ⟨.refl x, by beta_reduce; rw [Site.FPath.trSol_refl]; rfl⟩

/-- An automorphism over the base carries loop orbits to loop orbits. -/
theorem orbit_comp (f : A →ₐ[R] A) (s : Sol x.rv A) :
    orbit x (s.comp f) = (fun s' => s'.comp f) '' orbit x s := by
  rw [orbit, orbit, ← Set.range_comp]
  congr 1
  funext g
  exact Site.FPath.trSol_comp g s f

/-- **The loop orbit is the finest invariant coordinate.** A coordinate on the geometric points
over `x` that is constant along étale loops takes the same value at two points with the same loop
orbit. -/
theorem eq_of_orbit_eq {V : Type} (c : Sol x.rv A → V)
    (hc : ∀ (g : EtPath x x) s, c (g.trSol s) = c s) {s s' : Sol x.rv A}
    (h : orbit x s = orbit x s') : c s = c s' := by
  obtain ⟨g, hg⟩ : s' ∈ orbit x s := h ▸ mem_orbit x s'
  rw [← hg, hc]

instance finite_orbits : Finite (Set (Sol x.rv A)) :=
  haveI := (EtSite.lisse_sol (A := A)).finite x
  inferInstance

end RoomPoints

/-! ### The incidence of the loop orbit at a vertex -/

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

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

namespace SpreadIncidence

variable [Nontrivial (C.P.Cover B.ring)]

variable (a F levels e₀ he₀) in
/-- **The loop orbit at a vertex**, read on its room through the spread. Its coordinate is the
loop orbit of the room point, and a change of frame moves it by `roomDeck`. -/
def ofRoomOrbit (v : Σ t, J t) (kind : DiagramKind)
    [ConnectedSpace (PrimeSpectrum (AtOrder.room a F levels e₀ he₀ v).D)]
    (base : (EtSite (Sp (AtOrder.room a F levels e₀ he₀ v).D)).pt) :
    SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀) :=
  ofRoom (AtSpread.jointSpread a F levels e₀ he₀) v kind base (RoomPoints.orbit base)
    (RoomPoints.orbit_trSol base)
    (fun γ X => (fun s => s.comp (a.roomDeck F levels e₀ he₀ v γ)) '' X)

/-- **The loop orbit at a vertex is equivariant.** -/
theorem ofRoomOrbit_equivariant (v : Σ t, J t) (kind : DiagramKind)
    [ConnectedSpace (PrimeSpectrum (AtOrder.room a F levels e₀ he₀ v).D)]
    (base : (EtSite (Sp (AtOrder.room a F levels e₀ he₀ v).D)).pt) :
    (ofRoomOrbit a F levels e₀ he₀ v kind base).Equivariant
      (AtSpread.decks a F levels e₀ he₀) :=
  ofRoom_equivariant v kind base _ _ _ fun _ s => RoomPoints.orbit_comp base _ s

variable (a F levels e₀ he₀) in
/-- **The loop orbit on the actual desk of two vertices.** Its coordinate is the loop orbit of
the point of the product of the two sheets over the desk, and a change of frames moves it by
`PairDesk.deck`. For `v₁ = v₂ = v` this is the single frame of `v` on its central sheet over the
desk: the loops are those of the desk, not of the room base. -/
def ofActualPairOrbit (v₁ v₂ : Σ t, J t) (kind : DiagramKind)
    (base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)).pt) :
    SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀) :=
  ofActualPair v₁ v₂ kind base (RoomPoints.orbit base) (RoomPoints.orbit_trSol base)
    (fun γ₁ γ₂ X => (fun s => s.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).deck γ₁ γ₂)) '' X)

/-- **The loop orbit on the actual desk is equivariant.** -/
theorem ofActualPairOrbit_equivariant (v₁ v₂ : Σ t, J t) (kind : DiagramKind)
    (base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)).pt) :
    (ofActualPairOrbit a F levels e₀ he₀ v₁ v₂ kind base).Equivariant
      (AtSpread.decks a F levels e₀ he₀) :=
  ofActualPair_equivariant v₁ v₂ kind base _ _ _ fun _ _ s => RoomPoints.orbit_comp base _ s

end SpreadIncidence

end SeedLines

end SectionConjecture.LogBound.TraceCharts
