import SectionConjecture.LogBound.PlaneAnchor.JoinTrack
import SectionConjecture.LogBound.PlaneAnchor.ReturnParameters

/-!
# Closed tracks on the radius and the turn

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. At the pinched
end, the cochain corrections telescope to zero. At positive radii,
compare two lifts of the same sheet through their common representative
and use the actual reading with logarithm increased by one at the far end.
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
    {l : Arc.Endpoint F p 0} {D : PeriodBlock J (0 : ℂ) id (0 : ℂ)}
    {γ : I → ℂ × ℂ} {time logTime : I → ℂ} {raw : ℂ → ℂ → I → ℂ × ℂ}

namespace Track

/-- At time zero, the central loop has the original evaluation on
every closed cochain of the affine fibre. -/
theorem central {x : F.fibre (p,0,0)} (u : Path x x)
    (L : T.Track (fun s => (u s).val) l l D time logTime raw) (zero : time 0 = 0) :
    ∃ (y : F.fibre (p,0,0)) (q : Path y y), (∀ s, (q s).val = L.path 0 s) ∧
      ∀ c : (cochain ℚ (F.fibre (p,0,0))).E 1, (cochain ℚ _).Cycle c →
        pathEval q c = pathEval u c := by
  obtain ⟨b, d, q, eq⟩ := L.on_fibre 0 zero
  have h : b = d := Subtype.ext (by simpa using
    ((eq 0).trans ((L.path 0).source.trans ((L.path 0).target.symm.trans (eq 1).symm))))
  subst d
  refine ⟨b, q, eq, fun c hc => ?_⟩
  obtain ⟨R⟩ := T.primitives (ContinuousMap.id _) hc
  simpa only [Path.target, Path.source, sub_self, add_zero] using
    L.compare zero q u eq (fun _ => rfl) hc R

variable (L : T.Track γ l l D time logTime raw)

private theorem at_log (i : I) {t τ : ℂ}
    (ht : time i = t) (hτ : logTime i = τ) (ne : t ≠ 0) :
    ∃ (x : F.fibre (p,0,t)) (q : Path x x),
      ReadsBlock F p B D t τ q ∧ (∀ s, (q s).val = L.path i s) ∧
      ∃ f : Path x x, q.Homotopic f ∧ ∀ s, (f s).val = raw t τ s := by
  subst t τ
  obtain ⟨x, y, q, read, eq, f, hom, val⟩ := L.reads i ne
  have h : x = y := Subtype.ext (by simpa using
    ((eq 0).trans ((L.path i).source.trans ((L.path i).target.symm.trans (eq 1).symm))))
  subst y
  exact ⟨x, q, read, eq, f, hom, val⟩

/-- Three loops in the same actual affine fibre, comprising the radial reading,
the start of the turn and its end on the next sheet. -/
theorem on_turn (i : I) (hi : time i ≠ 0)
    (K : T.Track γ l l D (turnParameter (time i))
      (fun j : I => logTime i + (j : ℂ)) raw) :
    ∃ (x : F.fibre (p,0,time i)) (q : Path x x)
      (y : F.fibre (p,0,time i)) (u : Path y y)
      (z : F.fibre (p,0,time i)) (v : Path z z),
      (∀ s, (q s).val = L.path i s) ∧
      (∀ s, (u s).val = K.path 0 s) ∧ (∀ s, (v s).val = K.path 1 s) ∧
      ReadsBlock F p B D (time i) (logTime i) u ∧
      ReadsBlock F p B D (time i) (logTime i + 1) v ∧
      ∀ (X : Type) [TopologicalSpace X] (k : C(F.fibre (p,0,time i), X))
        (c : (cochain ℚ X).E 1), (cochain ℚ X).Cycle c →
        pathEval (q.map k.continuous) c = pathEval (u.map k.continuous) c := by
  obtain ⟨x, q, _, hq, f, hf, ef⟩ := L.at_log i rfl rfl hi
  obtain ⟨y, u, read, hu, g, hg, eg⟩ :=
    K.at_log 0 (turnParameter_zero _) (show logTime i + ((0 : I) : ℂ) = logTime i by simp) hi
  obtain ⟨z, v, last, hv, _⟩ :=
    K.at_log 1 (turnParameter_one _) (show logTime i + ((1 : I) : ℂ) = logTime i + 1 by simp) hi
  refine ⟨x, q, y, u, z, v, hq, hu, hv, read, last, ?_⟩
  intro X _ k c hc
  have eq (s : I) : f s = g s := Subtype.ext ((ef s).trans (eg s).symm)
  rw [pathEval_homotopic hc (hf.map k), pathEval_homotopic hc (hg.map k)]
  have mapped (s : I) : (f.map k.continuous) s = (g.map k.continuous) s := congrArg k (eq s)
  rw [pathEval_congr mapped]

end Track

/-- Choose a single shortened radial path and a compatible family for
each turn. This choice is made before picking the marks over the turn. -/
theorem Admits.short (L : T.Admits γ l l D)
    (h : CrossingChain.Parameters time logTime) (h₀ : time 0 = 0)
    {V : Set ℂ} (hV : V ∈ 𝓝 (0 : ℂ)) :
    ∃ (ε : I) (raw : ℂ → ℂ → I → ℂ × ℂ), 0 < ε ∧
      Nonempty (T.Track γ l l D (fun i => time (ε * i)) (fun i => logTime (ε * i)) raw) ∧
      ∀ i : I, 0 < i → time (ε * i) ≠ 0 ∧
        (∀ j, turnParameter (time (ε * i)) j ∈ V) ∧
        Nonempty (T.Track γ l l D (turnParameter (time (ε * i)))
          (fun j : I => logTime (ε * i) + (j : ℂ)) raw) := by
  obtain ⟨U, raw, hU, run⟩ := L
  have := nhdsGT_neBot_of_exists_gt ⟨1, (zero_lt_one : (0 : I) < 1)⟩
  obtain ⟨ε, pos, short, near, turns⟩ := (h.short_turn h₀ (inter_mem hU hV)).exists
  refine ⟨ε, raw, pos, run short (fun i => (near i).1), fun i hi => ?_⟩
  obtain ⟨ne, params, small⟩ := turns i hi
  exact ⟨ne, fun j => (small j).2, run params (fun j => (small j).1)⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.TraceCharts
