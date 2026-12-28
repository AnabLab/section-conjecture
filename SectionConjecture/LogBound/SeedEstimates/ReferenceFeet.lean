import SectionConjecture.LogBound.SeedEstimates.WireFrames
import SectionConjecture.LogBound.SeedEstimates.StopClearance
import SectionConjecture.LogBound.TorusCharts.FixedSections
import SectionConjecture.LogBound.TraceCharts.OverSpread

/-!
# Common regular vertices and the horizontal feet

Trmark 143–149, 163–186 and trcal 238–258.
The finite family of named paths, integral matrices, short runs at the
reference lifts and the order of visits are inputs. No frame or return
comparison enters the choice of the common regular functions.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds ShearCalibration Transport MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open TorusCharts TraceCharts SAV AV Vertical Filter Topology
open scoped Grid Alphabet UpperHalfPlane

section Perturb

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {Z : Type} {I : Type} [Fintype I] [DecidableEq I] {B : Bell P I} {x : P.Y}
    {Q : Type} [TopologicalSpace Q] {u : Q} {f : Q → Z → ℂ}

/-- Adapt OAI's Stem.Run.moving (ShearRoutesProof) to a fixed initial
mark and an independent parameter for the intermediate sections. -/
private theorem perturb_run {s : Stem Z} (hf : ∀ z, ContinuousAt (fun q => f q z) u)
    (r : s.Run (f u) x) (hr : r.Short) {G : P.Y → Prop}
    (hg : ∀ᶠ y in 𝓝 r.target, G y) :
    ∀ᶠ q in 𝓝 u, ∃ r' : s.Run (f q) x, r'.Short ∧ G r'.target := by
  have node (i) : ∃ y : Q → P.Y, Tendsto y (𝓝 u) (𝓝 (r.node i)) ∧
      (∀ᶠ q in 𝓝 u, P.co (y q) =
        (P.base x, Stop.read (f q) (P.z x) (P.aux (P.base x)) (s.stop i))) ∧
      (i = 0 → ∀ q, y q = x) := by
    rcases eq_or_ne i 0 with rfl | hi
    · refine ⟨fun _ => x, by rw [r.source]; exact tendsto_const_nhds, ?_, fun _ _ => rfl⟩
      rw [s.start]
      exact .of_forall fun _ => rfl
    obtain ⟨e, he, co⟩ := P.local_co (r.node i)
    let g (q : Q) := (P.base x, Stop.read (f q) (P.z x) (P.aux (P.base x)) (s.stop i))
    have ht : Tendsto g (𝓝 u) (𝓝 (e (r.node i))) := by
      rw [← co, P.co_eq, r.over, r.coord]
      change ContinuousAt g u
      unfold g
      refine continuousAt_const.prodMk ?_
      cases s.stop i with
      | start | aux => exact continuousAt_const
      | mid z => exact hf z
    refine ⟨e.symm ∘ g, ?_, ?_, fun eq => (hi eq).elim⟩
    · have h := (e.symm.continuousAt (e.map_source he)).tendsto.comp ht
      rw [e.left_inv he] at h
      exact h
    · rw [co]
      filter_upwards [ht.eventually (e.open_target.mem_nhds (e.map_source he))] with q hq
      exact e.right_inv hq
  choose y ht hy hy₀ using node
  have short (i : Fin s.n) :
      ∀ᶠ q in 𝓝 u, Stride P.co (y i.castSucc q) (y i.succ q) :=
    ((ht _).prodMk_nhds (ht _)).eventually (stride_abides (hr i))
  filter_upwards [eventually_all.mpr hy, eventually_all.mpr short, (ht _).eventually hg]
    with q h h' land
  exact ⟨⟨fun i => y i q, hy₀ _ rfl q, fun i => (Prod.mk.inj (h i)).1,
    fun i => congrArg Prod.snd (h i)⟩, h', land⟩

private theorem perturb_sings (hf : ∀ z, ContinuousAt (fun q => f q z) u)
    {c : ShearRoutes B Z} (h : c.Sings (f u) x) :
    ∀ᶠ q in 𝓝 u, c.Sings (f q) x := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨r, hr, note⟩ := h i
  filter_upwards [perturb_run hf r hr (B.local_note (c.name i) r.target r.lands)] with q hq
  obtain ⟨v, hv, eq⟩ := hq
  exact ⟨v, hv, (eq v.lands).trans note⟩

end Perturb

variable {k : Type} [Field k] {G : AbVar k} {g N : ℕ} {U₀ : Universal G g}
    {U : ScalarOpen U₀.family} {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} {A Edge Hole : Type} (D : H.Paths A Edge Hole)
    (σ₀ : k →+* ℂ) {O : OriginChart G} (r₀ : U₀.family.Normalized O)
    {ι : Type} (z₀ : ι → O.R)
    {J : Type} {T : J → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {I : Type} [Fintype I] [DecidableEq I]
    {B : ∀ j, MarkedBlock (P j) I} {Z : J → Type}
    (c : ∀ j, ShearRoutes (B j).gen (Z j))
    (ρ : J → H.Fibre) (mid : ∀ j, Z j → A) (x : ∀ j, (P j).Y)

/-- Retain the prescribed integral columns on one translated cover.
Several tests can use the same geometric lift and the same named vertex.
Only the movable vertices are perturbed. -/
theorem interpolate [Finite J] [CharZero k] [IsAlgClosed k] [Finite A]
    [Fintype Edge] [Fintype Hole] (fixed : A → H.ring) (v : H.Fibre → A → ℂ)
    (hz : Algebra.adjoin k (Set.range z₀) = ⊤)
    (hfixed : ∀ t : H.Fibre, ∀ a ∉ D.move, t (fixed a) = D.fixed t a)
    (region : ∀ t, ∀ a ∈ D.move, v t a ∈ D.region t a)
    (moves : ∀ j b, mid j b ∈ D.move)
    (sings : ∀ j, (c j).Sings (v (ρ j) ∘ mid j) (x j)) :
    ∃ C : D.OnCover r₀ z₀ σ₀, (∀ a ∉ D.move, C.w a = fixed a) ∧
      ∀ j, (c j).Sings (fun b => σ₀ (ρ j (C.w (mid j b)))) (x j) := by
  classical
  let := Fintype.ofFinite A
  let : Finite H.Fibre := CentreFibre.finite H.chart.centre H.ring
  let := Fintype.ofFinite H.Fibre
  have good : ∀ᶠ w in 𝓝 v, ∀ j, (c j).Sings (w (ρ j) ∘ mid j) (x j) := by
    refine eventually_all.mpr fun j => ?_
    apply perturb_sings (f := fun w : H.Fibre → A → ℂ => w (ρ j) ∘ mid j) _ (sings j)
    exact fun b => ((continuous_apply (mid j b)).comp (continuous_apply (ρ j))).continuousAt
  obtain ⟨δ, hδ, near⟩ := Metric.mem_nhds_iff.mp good
  let D' : H.Paths A Edge Hole :=
    { D with
      region := fun t a => D.region t a ∩ Metric.ball (v t a) δ
      opens := fun t a ha => (D.opens t a ha).inter Metric.isOpen_ball
      inhabited := fun t a ha => ⟨v t a, region t a ha, Metric.mem_ball_self hδ⟩ }
  obtain ⟨R, _, hf, _⟩ := D'.translate_fixed σ₀ r₀ z₀ hz fixed hfixed
  refine ⟨⟨R.w, R.P, R.presentation, R.endpoint, fun t a ha => (R.interior t a ha).1,
    R.edge, R.puncture⟩, hf, ?_⟩
  let w (t : H.Fibre) (a : A) := if a ∈ D.move then σ₀ (t (R.w a)) else v t a
  have hw : w ∈ Metric.ball v δ := by
    apply (dist_pi_lt_iff hδ).mpr
    intro t
    apply (dist_pi_lt_iff hδ).mpr
    intro a
    unfold w
    split
    · next ha =>
      obtain ⟨u, rfl⟩ := (R.P.fibreEquiv H.ring).surjective t
      exact (R.interior u a ha).2
    · rwa [dist_self]
  intro j
  have eq : w (ρ j) ∘ mid j = fun b => σ₀ (ρ j (R.w (mid j b))) :=
    funext fun b => ite_eq_left (moves j b)
  exact eq ▸ near hw j

variable {S : Bottom} {W : Coords S} {n : ℕ}
    (o : ∀ j, ExcursionOrder (fun i => ((c j).line i).n) n)

/-- The name of the read instruction, before evaluating the regular
functions. An interior return to the origin is a displacement-one stop. -/
def instruction (j : J) (i : Fin (n + 1)) : Stop (Z j) :=
  ExcursionOrder.read (d := fun l => ((c j).line l).n) .start
    (fun l h => ((c j).line l).stop h) ((o j).atStep i)

variable (a : ∀ j, T j → S.A →+* ℂ) (V : ∀ j, Set (T j))
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (π : X → Y) (y₀ : Y) (p : J → X) (t : ∀ j, X × ℂ → T j)
    (N : J → Set (X × ℂ))
    (read : X × ℂ → S.A →+* ℂ)

/-- The data supplied to Actual on one and the same chart fibre.
The equalities with t and read are retained for the later frame comparison. -/
def AtFoot (centre : Fin (n + 1) → S.A) (pos : I ↪ Fin n)
    (f₀ : ∀ j, Z j → S.A) (Ddet : ℕ) (D₀ r : ℝ)
    (q : X × ℂ) (b : S.A →+* ℂ) : Prop :=
  ∃ (j : J) (y : (P j).Y) (f : Z j → ℂ)
    (o' : ExcursionOrder (fun i => ((c j).line i).n) n),
    q ∈ N j ∧ (P j).base y = t j q ∧ a j ((P j).base y) = b ∧
    f = (fun z => b (f₀ j z)) ∧ o' = o j ∧ o'.pos = pos ∧
    o'.AtStops S b f y Ddet D₀ r ∧
    (∀ z : ℂ, z ∈ (P j).U ((P j).base y) ↔ ∀ h ∈ S.C.holes, z ≠ b h) ∧
    (∀ i, i ≠ 0 → i ≠ Fin.last n →
      b (centre i) = o'.coord ((P j).z y) ((P j).aux ((P j).base y)) f i) ∧
    (P j).base y ∈ V j

private theorem coord_instruction (j : J) (z u : ℂ) (f : Z j → ℂ) (i : Fin (n + 1)) :
    (o j).coord z u f i = Stop.read f z u (instruction c o j i) := by
  unfold ExcursionOrder.coord instruction
  cases (o j).atStep i <;> rfl

/-- Shrink downstairs to treat every lift at once, retaining a common
radius for the sampling coordinate. -/
private theorem tube (hπ : IsProperMap π) (cover : π ⁻¹' {y₀} ⊆ Set.range p)
    {Q : X × ℂ → Prop} (h : ∀ j, ∀ᶠ q in 𝓝 (p j, 0), Q q) :
    ∃ ε > 0, ∃ U ∈ 𝓝 y₀, ∀ q : X × ℂ, π q.1 ∈ U → ‖q.2‖ < ε → Q q := by
  have local₀ : ∀ q ∈ Prod.map π (id : ℂ → ℂ) ⁻¹' {(y₀, 0)}, ∀ᶠ z in 𝓝 q, Q z := by
    rintro ⟨x, s⟩ (hx : (π x, s) = (y₀, (0 : ℂ)))
    obtain ⟨hπx, rfl⟩ := Prod.mk.inj hx
    obtain ⟨j, rfl⟩ := cover (show x ∈ π ⁻¹' {y₀} from hπx)
    exact h j
  have near := (hπ.prodMap isProperMap_id).isClosedMap.eventually_nhds_fiber _ local₀
  obtain ⟨U, hU, V, hV, inside⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨ε, hε, U, hU, fun q hu hv => ?_⟩
  exact inside (show (π q.1, q.2) ∈ U ×ˢ V from ⟨hu, hball (by simpa using hv)⟩) q rfl

local notation "base₀" => (fun j => MarkedLines.base (P j) (x j))

/-- Reserve the stops from the values at each reference point. In
particular the chart can be an étale lift of the original spread. -/
theorem reserve_centres [Finite J]
    (centre : A → S.A) (pr : Fin (n + 1) → A) (pos : I ↪ Fin n)
    (origin aux : A)
    (sings : ∀ j, (c j).Sings (fun b => a j (base₀ j) (centre (mid j b))) (x j))
    (hpos : ∀ j, (o j).pos = pos)
    (horigin : centre origin = S.c + 1) (haux : centre aux = S.C.aux)
    (word : ∀ j i, i ≠ 0 → i ≠ Fin.last n →
      pr i = Stop.read (mid j) origin aux (instruction c o j i))
    (cusp : S.c ∈ S.C.holes)
    (s : ∀ j, HyperbolicMarking (P j) (base₀ j))
    (start : ∀ j, (P j).z (x j) = a j (base₀ j) S.c + 1)
    (cont : ∀ j h, Continuous (fun u => a j u h))
    (mem : ∀ j, V j ∈ 𝓝 (base₀ j))
    (line : ∀ j, ∀ᶠ u in 𝓝 (base₀ j),
      (P j).aux u = a j u S.C.aux ∧
      (∀ z : ℂ, z ∈ (P j).U u ↔ ∀ h ∈ S.C.holes, z ≠ a j u h))
    (hπ : IsProperMap π) (_over : ∀ j, π (p j) = y₀) (cover : π ⁻¹' {y₀} ⊆ Set.range p)
    (near : ∀ j, N j ∈ 𝓝 (p j, 0))
    (ht : ∀ j, Tendsto (t j) (𝓝 (p j, 0)) (𝓝 (base₀ j)))
    (hread : ∀ j, ∀ᶠ q in 𝓝 (p j, 0), a j (t j q) = read q) :
    ∃ (Ddet : ℕ) (D₀ r ε : ℝ) (U : Set Y), 0 ≤ D₀ ∧ 0 < r ∧ 0 < ε ∧ U ∈ 𝓝 y₀ ∧
      ∀ (q : X × ℂ), π q.1 ∈ U → ‖q.2‖ < ε →
        AtFoot c o a V t N (centre ∘ pr) pos (fun j => centre ∘ mid j)
          Ddet D₀ r q (read q) := by
  let f (j : J) (u : T j) (z : Z j) := a j u (centre (mid j z))
  have fixed (j : J) : (c j).Sings (f j (base₀ j)) (x j) := sings j
  have clear : ExcursionOrder.Clearance (S := fun _ => S) (I := fun _ => I)
      (B := B) (c := c) (n := fun _ => n) o a f x := by
    intro vertex avoids step
    exact stop_clearance (S := fun _ => S) (n := fun _ => n) (base₀) a
      (fun j => (o j).stops (a j) (f j)) (fun j h => (cont j h).continuousAt)
      vertex (fun _ => cusp) avoids step
  obtain ⟨Ddet, D₀, r, nonneg, posr, stops⟩ :=
    ExcursionOrder.reserve_stops (S := fun _ => S) (I := fun _ => I)
      (B := B) (c := c) (n := fun _ => n) o a f x s
      (fun j h => (cont j h).continuousAt) (fun j z => cont j _)
      (fun _ => cusp) start (fun j => (line j).self_of_nhds.2) fixed clear
  have at_lift (j : J) : ∀ᶠ q in 𝓝 (p j, 0),
      AtFoot c o a V t N (centre ∘ pr) pos (fun j => centre ∘ mid j)
        Ddet D₀ r q (read q) := by
    filter_upwards [(ht j).eventually (stops j), (ht j).eventually (line j),
      (ht j) (mem j), hread j, near j] with q ⟨y, hy, atStops⟩ ⟨aux', holes⟩ hV eq hN
    rw [← eq]
    refine ⟨j, y, f j (t j q), o j, hN, hy, congrArg (a j) hy, rfl, rfl, hpos j,
      atStops, by rw [hy]; exact holes, ?_, by rw [hy]; exact hV⟩
    intro i h₁ h₂
    rw [Function.comp_apply, word j i h₁ h₂, coord_instruction, atStops.origin, hy, aux']
    cases instruction c o j i with
    | start => simp only [Stop.read, horigin, map_add, map_one]
    | aux => rw [Stop.read, Stop.read, haux]
    | mid => rfl
  obtain ⟨ε, hε, U, hU, all⟩ := tube π y₀ p hπ cover at_lift
  exact ⟨Ddet, D₀, r, ε, U, nonneg, posr, hε, hU, all⟩

/-- For the interpolated cover and its actual bottom, choose the constants
and a tube over the base. The proper projection includes all lifts.
Here p enumerates the central fibre and t is the local chart at p j.
The hole and auxiliary laws come from ShownOn and the punctured line.
The given symbolic order may visit the same section many times. -/
theorem reserve [Finite J] {D : H.Paths A Edge Hole} {r₀ : U₀.family.Normalized O}
    {z₀ : ι → O.R} {σ₀ : k →+* ℂ} {C : D.OnCover r₀ z₀ σ₀}
    (M : OverSpread S W C) (pr : Fin (n + 1) → A) (pos : I ↪ Fin n)
    (origin aux : A)
    (sings : ∀ j, (c j).Sings (fun b => σ₀ (ρ j (C.w (mid j b)))) (x j))
    (hpos : ∀ j, (o j).pos = pos)
    (horigin : M.centre origin = S.c + 1) (haux : M.centre aux = S.C.aux)
    (word : ∀ j i, i ≠ 0 → i ≠ Fin.last n →
      pr i = Stop.read (mid j) origin aux (instruction c o j i))
    (cusp : S.c ∈ S.C.holes)
    (s : ∀ j, HyperbolicMarking (P j) (base₀ j))
    (start : ∀ j, (P j).z (x j) = a j (base₀ j) S.c + 1)
    (central : ∀ j, a j (base₀ j) = (σ₀.comp (ρ j).toRingHom).comp M.toSpread)
    (cont : ∀ j h, Continuous (fun u => a j u h))
    (mem : ∀ j, V j ∈ 𝓝 (base₀ j))
    (line : ∀ j, ∀ᶠ u in 𝓝 (base₀ j),
      (P j).aux u = a j u S.C.aux ∧
      (∀ z : ℂ, z ∈ (P j).U u ↔ ∀ h ∈ S.C.holes, z ≠ a j u h))
    (hπ : IsProperMap π) (_over : ∀ j, π (p j) = y₀) (cover : π ⁻¹' {y₀} ⊆ Set.range p)
    (near : ∀ j, N j ∈ 𝓝 (p j, 0))
    (ht : ∀ j, Tendsto (t j) (𝓝 (p j, 0)) (𝓝 (base₀ j)))
    (hread : ∀ j, ∀ᶠ q in 𝓝 (p j, 0), a j (t j q) = read q) :
    ∃ (Ddet : ℕ) (D₀ r ε : ℝ) (U : Set Y), 0 ≤ D₀ ∧ 0 < r ∧ 0 < ε ∧ U ∈ 𝓝 y₀ ∧
      ∀ (q : X × ℂ), π q.1 ∈ U → ‖q.2‖ < ε →
        AtFoot c o a V t N (M.centre ∘ pr) pos (fun j => M.centre ∘ mid j)
          Ddet D₀ r q (read q) := by
  refine reserve_centres (B := B) c mid x o a V π y₀ p t N read M.centre pr pos
    origin aux ?_ hpos horigin haux word cusp s start cont mem line hπ _over cover near ht hread
  intro j
  have eq : (fun z => a j (base₀ j) (M.centre (mid j z))) =
      fun z => σ₀ (ρ j (C.w (mid j z))) := by
    funext z
    rw [central, RingHom.comp_apply, M.centre_eq]
    rfl
  rw [eq]
  exact sings j

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Specialize the tube to arbitrary actual wire feet, before either
angle is chosen. Instantiate the first hypothesis by reserve. -/
theorem wire_feet {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} {u : w.Letters} (wet : w.Wet) (prog : u.Program)
    {B : ∀ j, MarkedBlock (P j) b.n} (c : ∀ j, ShearRoutes (B j).gen (Z j))
    (o : ∀ j, ExcursionOrder (fun i => ((c j).line i).n) w.r.n)
    (a : ∀ j, T j → w.S.A →+* ℂ) (read : X × ℂ → w.S.A →+* ℂ)
    (f₀ : ∀ j, Z j → w.S.A) (Ddet : ℕ) (D₀ r ε : ℝ) (U : Set Y)
    (all : ∀ q : X × ℂ, π q.1 ∈ U → ‖q.2‖ < ε →
      AtFoot c o a V t N w.r.centre prog.pos f₀ Ddet D₀ r q (read q))
    (q : Circle → X × ℂ) (hq : ∀ x, π (q x).1 ∈ U) (hs : ∀ x, ‖(q x).2‖ < ε)
    (h : ∀ x, foot wet x = read (q x)) :
    ∀ x, AtFoot c o a V t N w.r.centre prog.pos f₀ Ddet D₀ r (q x) (foot wet x) := by
  intro x
  rw [h x]
  exact all (q x) (hq x) (hs x)

omit [TopologicalSpace X] in
/-- Apply the two comparisons at the same selected foot. The first
uses the actual finite frames at the chosen level. The second returns
to that very frame table for each angle, using a single fixed shift.
The neighbourhood N retains any local conditions needed on the lift. -/
theorem actual {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} {u : w.Letters} (wet : w.Wet) (prog : u.Program)
    {B : ∀ j, MarkedBlock (P j) b.n} (c : ∀ j, ShearRoutes (B j).gen (Z j))
    (o : ∀ j, ExcursionOrder (fun i => ((c j).line i).n) w.r.n)
    (a : ∀ j, T j → w.S.A →+* ℂ) (f₀ : ∀ j, Z j → w.S.A)
    (Ddet : ℕ) (D₀ r : ℝ) (q : Circle → X × ℂ) (shift : w.M.G)
    (E : ∀ j, ArchChart (B j)) (v : Spin → Smooth b.n)
    (fr : ∀ j, (P j).Y → w.M.F.A →+* ℂ)
    (feet : ∀ x, AtFoot c o a V t N w.r.centre prog.pos f₀ Ddet D₀ r (q x) (foot wet x))
    (columns : ∀ x j, q x ∈ N j → a j (t j (q x)) = foot wet x → t j (q x) ∈ V j →
      ∃ F : u.Frames wet prog x (B j) (t j (q x)), F.fr = fr j ∧ u.Columns wet F (c j).name)
    (returns : ∀ x j, q x ∈ N j → a j (t j (q x)) = foot wet x → t j (q x) ∈ V j →
      ∀ F : u.Frames wet prog x (B j) (t j (q x)), F.fr = fr j →
        ∀ θ, u.Return wet shift F (E j) θ (v (pair x θ))) :
    u.Actual wet (c := c) E v V prog shift Ddet D₀ r := by
  intro x θ
  obtain ⟨j, y, f, order, near, base, atBase, _, _, pos, stops, holes, centres, mem⟩ := feet x
  refine ⟨j, y, f, order, ?_⟩
  rw [base] at atBase mem holes centres ⊢
  obtain ⟨F, table, cols⟩ := columns x j near atBase mem
  exact ⟨F, pos, stops, holes, centres, mem, cols, returns x j near atBase mem F table θ⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
