import SectionConjecture.LogBound.LocalSplitting.TwoCentres
import SectionConjecture.LogBound.LocalSplitting.Identities
import SectionConjecture.LogBound.TorusLevels.ReceiverMatching

/-!
# The full receiver matching at the actual tuple

Doubt 4b of the doubts register (#3672) and test 2 of section 4 of the review on #2721:
matching one chosen lift could hide a permutation of the rest of the fibre. Following
`blueprint/Proof-MarkedFibres.md` ("Equality of germs and weights") and
`blueprint/Proof-InternalSpecialization.md` §1 (trmark 126–150, trmean 197–274), take the full
lists of marking families at the two centres, each enumerated arbitrarily. At the assigned time
and error roots (zero error allowed, no equality of error radii), one bijection of the full
lists matches every arc family with a common family after specialization. The same bijection
matches the evaluated moving gates for every gate, shared tuple, phase and fill. It is chosen
from the draw data before all of these, and it may depend on the embedding.

* `FullList`: a full list of marking families over one centre.
* `exists_full_matching`: the bijection of the two full lists and the evaluated identity.
* `ofMatching`, `arrays_forward`: the receiver lists of the bijection; the negative arrays agree
  after `ReceiverLists.forward`.

The bijection depends on the root tuple: base and line coordinate fix the specialized sheet
only up to the deck group. So the roots must be fixed once per success before the order and the
strike, as in the paper.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize PadicMatch

section Full

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {W : Type} [NormedField W] [CompleteSpace W] (σ : qbar →+* W) (a : A → W)
  {S : Bottom} {M : MarkedChart S} {q : ℕ}

/-- **A full list of marking families over one centre** (Proof-MarkedFibres, "Equality of germs
and weights"; Proof-InternalSpecialization §1). Each element is a family of vertex markings over
the centre `q₀`, one sheet per vertex, with the base series at `q₀` and the line coordinate with
the cusp polynomials. The list is closed under re-marking by deck elements at each vertex, and
each family occurs once. The enumeration itself is arbitrary. -/
structure FullList (M : MarkedChart S) (U : Coords S) (q₀ : S.A →+* qbar)
    (c : Fin (q + 1) → S.A) (cusp : Fin (q + 1) → Polynomial qbar) (e : ℕ) (L : Type) where
  /-- The family of markings of each element. -/
  γ : L → Fin (q + 1) → (M.F.A →+* Puiseux U.Var qbar)
  /-- Each family occurs once. -/
  inj : Function.Injective γ
  /-- The markings lie over the centre `q₀`. -/
  base : ∀ x i y, γ x i (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B y)) = U.baseSeries q₀ y
  /-- The line coordinate at each vertex, with the same cusp polynomials and root order. -/
  line : ∀ x i, γ x i (algebraMap S.C.B M.F.A S.C.w) =
    U.baseSeries q₀ (c i) + (cusp i).eval₂ HahnSeries.C (U.zRoot ^ e)
  /-- Re-marking an element at the vertices by deck elements gives an element of the list. -/
  closed : ∀ x (g : Fin (q + 1) → M.G), ∃ x', γ x' = fun i => M.F.push (g i) (γ x i)

/-- **Doubt 4b, the full receiver matching at the actual tuple** (Proof-MarkedFibres, "Equality
of germs and weights"; Proof-InternalSpecialization §1; trmark 126–150, trmean 197–274). The arc
list `Fa` (markings over `qa`, substituted by `s` in the time and error variables `A` and the
common variables `B`) and the common list `Fb` (markings over `qb`, substituted by `s'`) are
full lists, enumerated arbitrarily. The time and error roots take the values `a` (the assigned
roots: the time power is the image of the chosen time and the error powers are actual minus
truncated entries; zero error is allowed), and the hypotheses of `spec_base_eq` hold there.

Then one bijection `ρ` of the full lists, chosen from these data alone, matches every arc family
with a common family after specialization. With the same `ρ`, for every gate (template
permutation, depth, multiplicity and shears), every pair of shared tuples `y, y'` agreeing on
the common variables, every phase and both cusp determinations equal, the evaluated moving gates
of `x` and `ρ x` agree. No equality of error radii is assumed, no last gates occur, and `ρ` may
depend on the embedding `σ`. -/
theorem exists_full_matching {La Lb : Type} [Fintype La] [Fintype Lb] [Nonempty La]
    [Nonempty Lb] (U : Coords S) (qa qb : S.A →+* qbar) (c : Fin (q + 1) → S.A)
    (cusp : Fin (q + 1) → Polynomial qbar) (e : ℕ) (s : Subst U.Var (A ⊕ B) qbar)
    (s' : Subst U.Var B qbar) (hm : s.moved = s'.moved)
    (hι : ∀ v, v ∉ s.moved → s.ι v = .inr (s'.ι v)) (hnone : none ∉ s.moved)
    (Fa : FullList M U qa c cusp e La) (Fb : FullList M U qb c cusp e Lb)
    (hγ : ∀ x i f, Fa.γ x i f ∈ s.Rooted) (hγ' : ∀ x i f, Fb.γ x i f ∈ s'.Rooted)
    (hU : ∀ j, some j ∈ s.moved → spec σ a (s.U (some j)) =
      HahnSeries.C (σ (qb (U.u j)) - σ (qa (U.u j))) + up σ (s'.U (some j)))
    (hkept : ∀ j, some j ∉ s.moved → qa (U.u j) = qb (U.u j))
    (hlift : ∀ x, (spec σ a (s.run (U.baseSeries qa x))).coeff 0 = σ (qb x))
    {b₀ : B → W} (hb₀ : ∀ y, b₀ y ≠ 0)
    (hconv₀ : ∀ x i f, RunConv s σ (Sum.elim a b₀) (Fa.γ x i f)) :
    ∃ ρ : La ≃ Lb,
      (∀ x i f, spec σ a (substMarking s (Fa.γ x i) (hγ x i) f) =
        up σ (substMarking s' (Fb.γ (ρ x) i) (hγ' (ρ x) i) f)) ∧
      ∀ {L : Type} [Fintype L] [DecidableEq L] (τ : M.G → Equiv.Perm L) (D m : ℕ)
        (shear : Fin (q + 1) → Equiv.Perm L) {J J' : Type} [DecidableEq J] [DecidableEq J']
        (js jc : J) (js' jc' : J') (n d : ℕ) {ω θ θ' : W} (_ : ‖ω‖ = 1) (_ : ‖θ‖ = 1)
        (_ : θ = θ') {y : J → W} {y' : J' → W} {ψ : A ⊕ B → J} {ψ' : B → J'}
        (_ : ∀ x, y (ψ (.inl x)) = a x) (_ : ∀ i, y (ψ (.inr i)) = y' (ψ' i))
        (_ : ∀ x, ψ (.inl x) ≠ js) (_ : ∀ x, ψ (.inl x) ≠ jc)
        (_ : ∀ i, ψ (.inr i) = js ↔ ψ' i = js') (_ : ∀ i, ψ (.inr i) = jc ↔ ψ' i = jc')
        (x : La) (_ : ∀ i f, RunConv s σ (y ∘ ψ) (Fa.γ x i f))
        (_ : ∀ i f, RunConv s' σ (y' ∘ ψ') (Fb.γ (ρ x) i f)) (u : Fin n) (b : Fin d),
        evalM σ (FourierPump.phase js jc n d ω θ y u b ∘ ψ)
            (gate HahnSeries.C τ D m shear fun i => substMarking s (Fa.γ x i) (hγ x i)).val =
          evalM σ (FourierPump.phase js' jc' n d ω θ' y' u b ∘ ψ')
            (gate HahnSeries.C τ D m shear fun i =>
              substMarking s' (Fb.γ (ρ x) i) (hγ' (ρ x) i)).val := by
  classical
  have := CompositeHeights.coreDomain B W
  have := CompositeHeights.coreDomain U.Var qbar
  have habs : ∀ x i f, Absolute σ (Sum.elim a b₀) (s.run (Fa.γ x i f)) :=
    fun x i f => ((hconv₀ x i f).value (hγ x i f)).1
  -- the specialized arc markings and the common markings, as ring maps
  let Y : La → Fin (q + 1) → (M.F.A →+* Puiseux B W) := fun x i =>
    (specHom σ a hb₀).comp ((substMarking s (Fa.γ x i) (hγ x i)).codRestrict _ (habs x i))
  let Z : Lb → Fin (q + 1) → (M.F.A →+* Puiseux B W) := fun y i =>
    (up σ).comp (substMarking s' (Fb.γ y i) (hγ' y i))
  -- re-marking commutes with substitution and specialization
  have hY : ∀ x x' i (g : M.G), Fa.γ x' i = M.F.push g (Fa.γ x i) →
      Y x' i = M.F.push g (Y x i) := by
    intro x x' i g h
    refine RingHom.ext fun f => ?_
    change spec σ a (s.run (Fa.γ x' i f)) = spec σ a (s.run (Fa.γ x i (M.F.act g⁻¹ f)))
    rw [h]
    rfl
  have hZ : ∀ y y' i (g : M.G), Fb.γ y' i = M.F.push g (Fb.γ y i) →
      Z y' i = M.F.push g (Z y i) := by
    intro y y' i g h
    refine RingHom.ext fun f => ?_
    change up σ (s'.run (Fb.γ y' i f)) = up σ (s'.run (Fb.γ y i (M.F.act g⁻¹ f)))
    rw [h]
    rfl
  -- a ring map into a domain is fixed only by the identity
  have fix_one : ∀ (φ : M.F.A →+* Puiseux B W) (h : M.G), M.F.push h φ = φ → h = 1 := by
    intro φ h hφ
    exact (existsUnique_push_eq M (y := φ) (z := φ) (fun _ => rfl) rfl).unique hφ
      (M.F.push_one φ)
  -- two families of one full list differ by deck elements
  have relA : ∀ x x' i, ∃ h : M.G, M.F.push h (Fa.γ x i) = Fa.γ x' i := fun x x' i =>
    (existsUnique_push_eq M (y := Fa.γ x i) (z := Fa.γ x' i)
      (fun z => by rw [Fa.base, Fa.base]) (by rw [Fa.line, Fa.line])).exists
  have relB : ∀ y y' i, ∃ h : M.G, M.F.push h (Fb.γ y i) = Fb.γ y' i := fun y y' i =>
    (existsUnique_push_eq M (y := Fb.γ y i) (z := Fb.γ y' i)
      (fun z => by rw [Fb.base, Fb.base]) (by rw [Fb.line, Fb.line])).exists
  -- one re-marking against a fixed common family
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Lb)
  have hbase : ∀ x i z, spec σ a (s.run (U.baseSeries qa z)) =
      up σ (s'.run (U.baseSeries qb z)) := fun x i z =>
    spec_base_eq U σ a hb₀ qa qb s s' hm hι (fun z => Fa.base x i z ▸ habs x i _) hU hkept
      hlift z
  have hre : ∀ x, ∃ g : Fin (q + 1) → M.G, ∀ i, M.F.push (g i) (Y x i) = Z y₀ i := by
    intro x
    obtain ⟨g, hg⟩ := exists_remark_spec_eq σ a hb₀ s s' (hγ x) (hγ' y₀) (habs x)
      (fun i z => by rw [Fa.base, Fb.base]; exact hbase x i z)
      (fun i => by
        rw [Fa.line, Fb.line]
        exact spec_line_eq U σ a hb₀ qa qb s s' hm hι hnone (c i) (cusp i) e
          (hbase x i (c i)) (Fa.base x i (c i) ▸ habs x i _) (Fa.line x i ▸ habs x i _))
    exact ⟨g, fun i => RingHom.ext fun f => hg i f⟩
  choose g hg using hre
  choose ρ' hρ' using fun x => Fb.closed y₀ fun i => (g x i)⁻¹
  have hYZ : ∀ x i, Y x i = Z (ρ' x) i := by
    intro x i
    rw [hZ y₀ (ρ' x) i _ (congrFun (hρ' x) i), ← hg x i, ← Torsor.push_mul, inv_mul_cancel,
      Torsor.push_one]
  have hinj : Function.Injective ρ' := by
    intro x x' hxx
    refine Fa.inj (funext fun i => ?_)
    obtain ⟨h, hh⟩ := relA x x' i
    have h1 : M.F.push h (Y x i) = Y x i := by
      rw [← hY x x' i h hh.symm, hYZ, hYZ, hxx]
    rw [← hh, fix_one _ h h1, Torsor.push_one]
  have hsurj : Function.Surjective ρ' := by
    intro y
    obtain ⟨x₀⟩ := (inferInstance : Nonempty La)
    choose k hk using relB (ρ' x₀) y
    obtain ⟨x, hx⟩ := Fa.closed x₀ k
    refine ⟨x, (Fb.inj (funext fun i => ?_)).symm⟩
    have hZy : Z y i = Z (ρ' x) i := by
      rw [← hYZ, hY x₀ x i (k i) (congrFun hx i), hYZ, ← hZ _ _ i (k i) (hk i).symm]
    obtain ⟨l, hl⟩ := relB (ρ' x) y i
    have h1 : M.F.push l (Z (ρ' x) i) = Z (ρ' x) i := by
      rw [← hZ (ρ' x) y i l hl.symm]
      exact hZy
    rw [← hl, fix_one _ l h1, Torsor.push_one]
  refine ⟨Equiv.ofBijective ρ' ⟨hinj, hsurj⟩, fun x i f => RingHom.congr_fun (hYZ x i) f, ?_⟩
  intro L _ _ τ D m shear J J' _ _ js jc js' jc' n d ω θ θ' hω hθ hθθ y y' ψ ψ' ha hb hsA hcA
    hs hc x hconv hconv' u b
  exact evalM_phase_gate_spec_eq σ a τ D m shear s s' (hγ x) (hγ' _)
    (fun i f => RingHom.congr_fun (hYZ x i) f) js jc js' jc' n d hω hθ hθθ ha hb hsA hcA hs hc
    hconv hconv' u b

end Full

/-! ## The receiver lists of a matching -/

section Lists

open TorusLevels.PricePlan.WindowPrograms

/-- The receiver lists given by a bijection `ρ` from the arc list to the common list: the
common list is enumerated by `oa`, the arc list by `ob`, both with the window last, and the
sections are the arc elements. -/
def ofMatching {La Lb : Type} (ρ : La ≃ Lb) {m : ℕ} (windows : ℕ)
    (oa : Fin m ≃ Lb × Fin windows) (ob : Fin m ≃ La × Fin windows) : ReceiverLists m where
  La := Lb
  Lb := La
  Sec := La
  windows := windows
  ea := ρ.symm
  eb := id
  ha := ρ.symm.bijective
  hb := Function.bijective_id
  oa := oa
  ob := ob

/-- **The negative arrays agree after `forward`.** If the value of the arc array at every arc
element and window is the value of the common array at the matched common element and the same
window, then reading the arc array at `forward i` gives the common array at `i`. -/
theorem arrays_forward {La Lb : Type} (ρ : La ≃ Lb) {m : ℕ} (windows : ℕ)
    (oa : Fin m ≃ Lb × Fin windows) (ob : Fin m ≃ La × Fin windows) {X : Type}
    (arc : La × Fin windows → X) (common : Lb × Fin windows → X)
    (h : ∀ x w, arc (x, w) = common (ρ x, w)) (i : Fin m) :
    arc (ob ((ofMatching ρ windows oa ob).forward i)) = common (oa i) := by
  simp only [ReceiverLists.forward, ofMatching, Equiv.trans_apply, Equiv.apply_symm_apply]
  generalize oa i = p
  obtain ⟨l, w⟩ := p
  rw [windowMatch_apply]
  have hl : listMatch ρ.symm.bijective Function.bijective_id l = ρ.symm l :=
    listMatch_spec (ea := ρ.symm) (eb := id) _ _ l
  rw [hl, h, Equiv.apply_symm_apply]

end Lists

end SectionConjecture.LogBound.LocalSplitting
