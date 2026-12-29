import SectionConjecture.LogBound.PlaneAnchor.TrackPacking

/-!
# One neighbourhood for all legs and both logarithmic sheets

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Choose the
neighbourhood and raw representatives before choosing a radius or a
turn. This preserves the comparison on a sheet common to two paths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.TraceCharts

open Filter Topology Set MvPolynomial
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {ι S G J : Type} [Fintype J] [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {P Q : MvPolynomial (Fin 2) ℂ} {a : ι → ℂ × ℂ}
    {T : TraceCharts F p a B w P Q}
    {xy : ℝ → Fin 2 → ℂ} {h : ∀ t : I, F.central (p, (xy t 0, xy t 1)) = 0}

local notation "Block" => PeriodBlock J (0 : ℂ) id (0 : ℂ)

/-- A fixed central trace and clock with continuous realizations for
every sufficiently small path of parameters. -/
def Admits (T : TraceCharts F p a B w P Q) (g : I → ℂ × ℂ)
    (l r : Arc.Endpoint F p 0) (D : Block) : Prop :=
  ∃ (U : Set ℂ) (raw : ℂ → ℂ → I → ℂ × ℂ), U ∈ 𝓝 (0 : ℂ) ∧
    ∀ {time logTime : I → ℂ}, CrossingChain.Parameters time logTime →
      (∀ i, time i ∈ U) → Nonempty (T.Track g l r D time logTime raw)

/-- Affine coordinates on an original arc, using its own parameter. -/
def coords (xy : ℝ → Fin 2 → ℂ) (s : I) : ℂ × ℂ := (xy s 0, xy s 1)

/-- The real integration parameter on a piece is the clock of the
corresponding topological subpath. -/
theorem coords_piece (xy : ℝ → Fin 2 → ℂ) (l r : I) :
    ((fun t => (xy t 0, xy t 1)) ∘ Arc.legTime l r) = Track.portion (coords xy) l r := by
  funext s
  simp only [Track.portion, coords, Function.comp_apply, Set.Icc.coe_convexComb,
    Arc.legTime, AffineMap.lineMap_apply_module, smul_eq_mul]

private theorem admit_portion {D : Block} (h : ∀ t : I, F.central (p, (xy t 0, xy t 1)) = 0)
    (l r : I) (step : T.Piece ((fun t => (xy t 0, xy t 1)) ∘ Arc.legTime l r)
      (T.ends.vertex _ (h l)) (T.ends.vertex _ (h r)) D) :
    T.Admits (Track.portion (coords xy) l r)
      (T.ends.vertex _ (h l)) (T.ends.vertex _ (h r)) D := by
  rw [coords_piece] at step
  let g := Track.portion (coords xy) l r
  have he : ∀ s, F.central (p,g s) = 0 := fun s => h (Set.Icc.convexComb l r s)
  have hh (x y : ℂ × ℂ) (hx : F.central (p,x) = 0) (hy : F.central (p,y) = 0)
      (eq : x = y) : T.ends.vertex x hx = T.ends.vertex y hy := by
    subst y
    rfl
  have el := hh _ _ (h l) (he 0) (by simp [g, Track.portion, coords])
  have er := hh _ _ (h r) (he 1) (by simp [g, Track.portion, coords])
  rw [el, er] at step ⊢
  exact Piece.track he step

set_option maxHeartbeats 400000 in
/-- Use one common neighbourhood for a whole subdivision. It is the
intersection of finitely many local time domains. -/
theorem Subdivision.admits (D : T.Subdivision xy h) :
    T.Admits (coords xy) (T.ends.vertex _ (h 0)) (T.ends.vertex _ (h 1)) D.block := by
  classical
  let v (i : Fin (D.n + 1)) := T.ends.vertex _ (h (D.cut i))
  let γ := fun i : Fin D.n => Track.portion (coords xy) (D.cut i.castSucc) (D.cut i.succ)
  have legs (i : Fin D.n) :
      T.Admits (γ i) (v i.castSucc) (v i.succ) (D.blocks i) :=
    admit_portion h _ _ (D.leg i)
  unfold Admits at legs
  choose U raw good run using legs
  have ha : T.Admits (coords xy) (v 0) (v (Fin.last D.n)) D.block := by
    refine ⟨⋂ i, U i, fun t τ =>
      Track.assemble ((v 0).moving (p,0,t)) (fun j => raw j t τ), iInter_mem.mpr good, ?_⟩
    intro time logTime params inside
    let L := fun i => Classical.choice (run i params (fun j => mem_iInter.mp (inside j) i))
    exact ⟨Track.pack L D.nonempty (coords xy) D.cut D.start D.finish (fun _ => rfl)⟩
  simpa only [v, D.start, D.finish] using ha

end SectionConjecture.LogBound.PlaneAnchor.Node.TraceCharts
