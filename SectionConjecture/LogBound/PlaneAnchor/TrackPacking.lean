import SectionConjecture.LogBound.PlaneAnchor.PackRead
import SectionConjecture.LogBound.PlaneAnchor.SmoothBetti

/-!
# A continuous sweep of a subdivision

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. The varying paths
are glued in the common affine plane. On any one fibre lift each edge
with the actual common vertices, and concatenate in that fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.TraceCharts.Track

open AlgebraicGeometry Filter Topology Set MvPolynomial
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {ι S G J : Type} [Fintype J] [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {P Q : MvPolynomial (Fin 2) ℂ} {a : ι → ℂ × ℂ} {n : ℕ}
    {T : TraceCharts F p a B w P Q} {time logTime : I → ℂ}
    {E : Fin n → PeriodBlock J (0 : ℂ) id (0 : ℂ)}
    {v : Fin (n + 1) → Arc.Endpoint F p 0}
    {raw : Fin n → ℂ → ℂ → I → ℂ × ℂ} {γ : Fin n → I → ℂ × ℂ}

variable (L : ∀ i : Fin n, T.Track (γ i) (v i.castSucc) (v i.succ)
    (E i) time logTime (raw i))

/-- Lift a whole row of adjacent tracks to one specified fibre.
Formulate the time by equality so this also handles the central fibre. -/
theorem lift_row (hn : 0 < n) (i : I) {t : ℂ} (ht : time i = t) :
    ∃ (x : Fin (n + 1) → F.fibre (p,0,t)) (q : ∀ j : Fin n, Path (x j.castSucc) (x j.succ)),
      (∀ j, (x j).val = (v j).moving (p,0,time i)) ∧
      (∀ j s, (q j s).val = (L j).path i s) ∧
      ∀ s, (Path.concat x q s).val =
        Path.concat (fun j => (v j).moving (p,0,time i)) (fun j => (L j).path i) s := by
  subst t
  have mem (j : Fin (n + 1)) : (v j).moving (p,0,time i) ∈ F.fibre (p,0,time i) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · have h := (L ⟨0, hn⟩).fibre i 0
      rw [Path.source] at h
      exact h
    · have h := (L k).fibre i 1
      rw [Path.target] at h
      exact h
  let x := fun j => (⟨_, mem j⟩ : F.fibre (p,0,time i))
  let q : ∀ j : Fin n, Path (x j.castSucc) (x j.succ) := fun j =>
    (L j).lift i (x := x j.castSucc) (y := x j.succ) rfl rfl
  refine ⟨x, q, fun _ => rfl, fun _ _ => rfl, fun s => ?_⟩
  change ((Path.concat x q).map continuous_subtype_val) s = _
  rw [ReadsBlock.mapped_concat x q Subtype.val continuous_subtype_val]
  rfl

/-- Each of the continuous lifted paths reads the packed analytic
block and is homotopic to the fixed raw representative. -/
theorem read_row (hn : 0 < n) (i : I) (hi : time i ≠ 0) :
    ∃ (x y : F.fibre (p,0,time i)) (q : Path x y),
      ReadsBlock F p B (PeriodBlock.pack E) (time i) (logTime i) q ∧
      (∀ s, (q s).val =
        Path.concat (fun j => (v j).moving (p,0,time i)) (fun j => (L j).path i) s) ∧
      ∃ q₀ : Path x y, q.Homotopic q₀ ∧ ∀ s, (q₀ s).val =
        assemble ((v 0).moving (p,0,time i)) (fun j => raw j (time i) (logTime i)) s := by
  obtain ⟨x, q, hx, hq, val⟩ := lift_row L hn i rfl
  have edge (j : Fin n) : ReadsBlock F p B (E j) (time i) (logTime i) (q j) ∧
      ∃ l : Path (x j.castSucc) (x j.succ), (q j).Homotopic l ∧
        ∀ s, (l s).val = raw j (time i) (logTime i) s := by
    have h := (L j).lift_reads i hi (hx j.castSucc) (hx j.succ)
    have eq : q j = (L j).lift i (hx j.castSucc) (hx j.succ) :=
      Path.ext (funext fun s => Subtype.ext (hq j s))
    rw [eq]
    exact h
  choose l hom agree using fun j => (edge j).2
  refine ⟨_, _, Path.concat x q, ReadsBlock.concat E x q (fun j => (edge j).1), val,
    Path.concat x l, Path.Homotopic.concat_hcomp x q l hom, ?_⟩
  intro s
  rw [← hx 0]
  exact assemble_eq Subtype.val x l _ agree s

/-- The original intervals of the normalization path may be clocked
with the straight line between the cut times. -/
def portion (g : I → ℂ × ℂ) (l r : I) : I → ℂ × ℂ :=
  g ∘ Set.Icc.convexComb l r

private theorem subpath_sum {X : Type} [TopologicalSpace X] {x y : X} (q : Path x y)
    (cut : Fin (n + 1) → I) (h₀ : cut 0 = 0) (h₁ : cut (Fin.last n) = 1)
    {c : (cochain ℚ X).E 1} (hc : (cochain ℚ X).Cycle c) :
    pathEval q c = ∑ j : Fin n, pathEval (q.subpath (cut j.castSucc) (cut j.succ)) c :=
  Clock.path_sum (u := fun j : Fin n => q (cut j.castSucc))
    (v := fun j => q (cut j.succ)) q _ cut h₀ h₁ id continuous_id rfl rfl (fun _ _ => rfl) hc

set_option maxHeartbeats 400000 in
/-- Subdivision changes the central reading only by the corrections at
the two outer endpoints. Interior vertices may have moved. -/
theorem compare_row (hn : 0 < n) (g : I → ℂ × ℂ) (cut : Fin (n + 1) → I)
    (h₀ : cut 0 = 0) (h₁ : cut (Fin.last n) = 1)
    (agree : ∀ j : Fin n, γ j = portion g (cut j.castSucc) (cut j.succ))
    (zero : time 0 = 0) {x y x' y' : F.fibre (p,0,0)}
    (q : Path x y) (u : Path x' y')
    (hq : ∀ s, (q s).val = Path.concat (fun j => (v j).moving (p,0,time 0))
      (fun j => (L j).path 0) s) (hu : ∀ s, (u s).val = g s)
    {c : (cochain ℚ (F.fibre (p,0,0))).E 1} (hc : (cochain ℚ _).Cycle c)
    (R : T.Primitives (ContinuousMap.id _) c) :
    pathEval q c = pathEval u c + (R.correction (g 1) - R.correction (g 0)) := by
  obtain ⟨v', l, _, edge, val⟩ := lift_row L hn 0 zero
  have eq (s) : q s = Path.concat v' l s := Subtype.ext ((hq s).trans (val s).symm)
  rw [pathEval_congr eq, Arc.pathEval_concat _ _ hc, subpath_sum u cut h₀ h₁ hc]
  have h := R.sum_corrections (n := n) (g ∘ cut)
    (fun j => pathEval (u.subpath (cut j.castSucc) (cut j.succ)) c)
    (fun j => pathEval (l j) c) (fun j => by
      have step (s) : ((u.subpath (cut j.castSucc) (cut j.succ)) s).val = γ j s := by
        rw [agree]
        exact hu _
      have h := (L j).compare zero (l j) _ (edge j) step hc R
      simpa only [agree, portion, Function.comp_apply, Set.Icc.convexComb_zero,
        Set.Icc.convexComb_one] using h)
  simpa only [Function.comp_apply, h₀, h₁] using h

/-- Pack the geometric tracks in their given order. -/
def pack (L : ∀ i : Fin n, T.Track (γ i) (v i.castSucc) (v i.succ)
    (E i) time logTime (raw i)) (hn : 0 < n) (g : I → ℂ × ℂ) (cut : Fin (n + 1) → I)
    (h₀ : cut 0 = 0) (h₁ : cut (Fin.last n) = 1)
    (agree : ∀ j : Fin n, γ j = portion g (cut j.castSucc) (cut j.succ)) :
    T.Track g (v 0) (v (Fin.last n)) (PeriodBlock.pack E) time logTime
      (fun t τ => assemble ((v 0).moving (p,0,t)) (fun j => raw j t τ)) where
  path i := Path.concat (fun j => (v j).moving (p,0,time i)) (fun j => (L j).path i)
  cont := by
    have h : Continuous (fun i => (v 0).moving (p,0,time i)) := by
      have start := (L ⟨0, hn⟩).cont.comp (continuous_id.prodMk (continuous_const (y := (0 : I))))
      simp only [Function.comp_def, id_eq, Path.source] at start
      exact start
    exact Arc.continuous_concat (X := fun _ => ℂ × ℂ) (fun _ => ContinuousMap.id _)
      (fun i j => (v j).moving (p,0,time i)) (fun i j => (L j).path i) h (fun j => (L j).cont)
  fibre i s := by
    obtain ⟨_, q, _, _, val⟩ := lift_row L hn i rfl
    rw [← val]
    exact (Path.concat _ q s).property
  reads := read_row L hn
  compare := by
    intro zero x y x' y' q u hq hu c hc R
    exact compare_row L hn g cut h₀ h₁ agree zero q u hq hu hc R

end SectionConjecture.LogBound.PlaneAnchor.Node.TraceCharts.Track
