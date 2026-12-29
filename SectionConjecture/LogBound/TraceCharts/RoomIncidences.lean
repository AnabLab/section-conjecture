import SectionConjecture.LogBound.TraceCharts.JointDiagram
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois

/-!
# Incidences read on a finite étale descent are readable

Trmark 189–220 and #3672 comment 8151502652 ("Exact producer obligation"). Many incidences of
the finite diagram are written in the frame of one system at one vertex. The room of a vertex
is finite étale over its connected base. So a finite coordinate on its geometric points that is
constant along étale paths is cut out by idempotents of the room (`EtSite.invariant_idem` of
openai/math). Their images in the joint algebra are readable. This gives an arrow of the finite
diagram with its readability (`SeedLines.JointDiagram.ofIncidences_readable`).

The same holds for an incidence between central systems (#3672 8157434443): descend its
finite étale diagram to a common connected base, the desk, and take the product of the frame
torsors of its endpoints there. Its map into the joint algebra is readable when it is on the
coefficients of the desk and on the separate frame generators (`Subring.productMap_mem`),
which are room functions (`SeedLines.roomMap_readable`) and seed bases
(`SeedLines.coverBase_readable`).

What stays for each kind is the descent itself, the coordinate and its action of the frames.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors
open OAI.NumberTheory.Transcendence.OverPoint AlgebraicGeometry

/-! ### Idempotents for an invariant coordinate -/

namespace RoomPoints

open scoped Classical

variable {R A : Type} [CommRing R] [CommRing A] [ConnectedSpace (PrimeSpectrum R)]
  [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
  {x : (EtSite (Sp R)).pt} {V : Type}

/-- **Idempotents for an invariant coordinate.** A coordinate on the geometric points over `x`
that is constant along étale loops is cut out by idempotents, at every geometric point. -/
theorem exists_idem (c : Sol x.rv A → V)
    (hc : ∀ (g : EtPath x x) s, c (g.trSol s) = c s) :
    ∃ a : V → A, (∀ d, IsIdempotentElem (a d)) ∧
      ∀ d y (g : EtPath x y) s, g.trSol s (a d) = if c s = d then 1 else 0 := by
  have h (d : V) := EtSite.invariant_idem (A := A) (x := x) (fun s => c s = d)
    (fun g s => by simp only [hc])
  choose a ha using h
  exact ⟨a, fun d => (ha d).1, fun d => (ha d).2⟩

/-- The geometric solution given by a map to an algebraically closed field. -/
def point {Ω : Type} [Field Ω] [IsAlgClosed Ω] (t : A →+* Ω) :
    Sol (ofRing (t.comp (algebraMap R A))).rv A :=
  ⟨t, fun r => (RingHom.congr_fun (rv_ofRing (t.comp (algebraMap R A))) r).symm⟩

variable (x) in
/-- The coordinate of a map to an algebraically closed field: transport its point to `x`. -/
def coordAt (c : Sol x.rv A → V) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (t : A →+* Ω) : V :=
  c ((Classical.choice (EtSite.path_nonempty x (ofRing (t.comp (algebraMap R A))))).trSol.symm
    (point t))

/-- The idempotents read the coordinate of every map to an algebraically closed field. -/
theorem apply_idem {c : Sol x.rv A → V} {a : V → A}
    (ha : ∀ d y (g : EtPath x y) s, g.trSol s (a d) = if c s = d then 1 else 0)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (t : A →+* Ω) (d : V) :
    t (a d) = if coordAt x c t = d then 1 else 0 := by
  have h := ha d _ (Classical.choice (EtSite.path_nonempty x (ofRing (t.comp (algebraMap R A)))))
    ((Classical.choice (EtSite.path_nonempty x (ofRing (t.comp (algebraMap R A))))).trSol.symm
      (point t))
  rw [Equiv.apply_symm_apply] at h
  exact h

end RoomPoints

/-! ### Arrows read in the room of one vertex -/

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

/-- **An incidence read on a finite étale descent.** A connected base, a finite étale algebra
over it, and a map of that algebra into the joint algebra with readable image. In practice the
base is the common desk and the algebra is the product of the frame torsors of the endpoints of
the incidence over it. A finite coordinate on the geometric points over a base point, constant
along étale loops, and its change under the frame changes at the vertices of the incidence. -/
structure ReadIncidence where
  kind : DiagramKind
  /-- The vertices in whose frames the incidence is written. -/
  vertices : Set (Σ t, J t)
  /-- The connected base of the descent. -/
  R₀ : Type
  [ring₀ : CommRing R₀]
  [conn : ConnectedSpace (PrimeSpectrum R₀)]
  /-- The finite étale algebra of the descent. -/
  P : Type
  [ringP : CommRing P]
  [alg : Algebra R₀ P]
  [etale : Algebra.Etale R₀ P]
  [finite : Module.Finite R₀ P]
  /-- The map into the joint algebra: the coefficients and the frame generators of the
  endpoints, each through its named section. -/
  ψ : P →+* AtOrder.joint a F levels e₀ he₀
  /-- It lands in the subring that `SameReadings` keeps. -/
  readable : ∀ p, ψ p ∈ a.readable F levels e₀ he₀
  /-- The possible coordinates. -/
  Value : Type
  [fin : Finite Value]
  /-- The base point where the coordinate is given. -/
  base : (EtSite (Sp R₀)).pt
  /-- The coordinate on the geometric points over the base point. -/
  coord : Sol base.rv P → Value
  /-- It is constant along étale loops. -/
  invariant : ∀ (g : EtPath base base) s, coord (g.trSol s) = coord s
  /-- The change of the coordinate under a change of the frames. -/
  act : a.VertexChanges F levels → Value → Value
  /-- Only the frames at the vertices of the incidence act. -/
  act_local : ∀ g g', (∀ v ∈ vertices, g v.1 v.2 = g' v.1 v.2) → act g = act g'

attribute [instance] ReadIncidence.ring₀ ReadIncidence.conn ReadIncidence.ringP
  ReadIncidence.alg ReadIncidence.etale ReadIncidence.finite ReadIncidence.fin

variable {a F levels e₀ he₀}

/-- The coordinate of a raw joint ticket: the point of the descent that it gives, transported
to the base point. -/
def ReadIncidence.read (inc : a.ReadIncidence F levels e₀ he₀)
    (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) : inc.Value :=
  RoomPoints.coordAt inc.base inc.coord (u.comp inc.ψ)

variable (a F levels e₀ he₀)

/-- **The finite diagram of finitely many incidences read on descents.** -/
def JointDiagram.ofIncidences {Λ : Type} [Fintype Λ]
    (inc : Λ → a.ReadIncidence F levels e₀ he₀) : a.JointDiagram F levels e₀ he₀ where
  Arrow := Λ
  kind α := (inc α).kind
  vertices α := (inc α).vertices
  Value α := (inc α).Value
  coord u α := (inc α).read u
  act g α := (inc α).act g
  act_local g g' α h := (inc α).act_local g g' h

variable {a F levels e₀ he₀}

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- **Incidences read on descents are readable.** The idempotents of the descent that cut out
the coordinate are carried into the readable subring. -/
theorem JointDiagram.ofIncidences_readable {Λ : Type} [Fintype Λ]
    (inc : Λ → a.ReadIncidence F levels e₀ he₀) :
    (JointDiagram.ofIncidences a F levels e₀ he₀ inc).Readable := by
  intro α d
  obtain ⟨e, he, hv⟩ := RoomPoints.exists_idem (inc α).coord (inc α).invariant
  refine ⟨(inc α).ψ (e d), (he d).map (inc α).ψ, (inc α).readable (e d), fun u => ?_⟩
  have h := RoomPoints.apply_idem hv (u.comp (inc α).ψ) d
  change (u.comp (inc α).ψ) (e d) = 1 ↔
    RoomPoints.coordAt (inc α).base (inc α).coord (u.comp (inc α).ψ) = d
  rw [h]
  split_ifs with hd
  · exact iff_of_true rfl hd
  · exact iff_of_false zero_ne_one hd

/-! ### The two sources of readable maps -/

variable (a F levels e₀ he₀) in
/-- The functions of the room of a vertex, on the joint algebra. -/
def roomMap (v : Σ t, J t) :
    (AtOrder.room a F levels e₀ he₀ v).E →+* AtOrder.joint a F levels e₀ he₀ :=
  (PiTensorProduct.singleAlgHom (R := C.P.Cover B.ring)
    (A := AtOrder.sheet a F levels e₀ he₀) v).toRingHom.comp
      ((a.line v.1).seedRes (he₀ v.1) v.2)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- Every function of the room of a vertex is readable. -/
theorem roomMap_readable (v : Σ t, J t) (x : (AtOrder.room a F levels e₀ he₀ v).E) :
    a.roomMap F levels e₀ he₀ v x ∈ a.readable F levels e₀ he₀ :=
  Subring.subset_closure (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨v, x, rfl⟩))

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- Every function of the base of a seed is readable. -/
theorem coverBase_readable (t : S) (x : (a.line t).M.D.R) :
    algebraMap (C.P.Cover B.ring) (AtOrder.joint a F levels e₀ he₀) (a.coverBase t x) ∈
      a.readable F levels e₀ he₀ :=
  Subring.subset_closure (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨t, x, rfl⟩))

variable (a F levels e₀ he₀) in
/-- **An incidence written in the frame of one vertex**, read on its room. -/
def ReadIncidence.ofRoom (v : Σ t, J t) (kind : DiagramKind)
    [ConnectedSpace (PrimeSpectrum (AtOrder.room a F levels e₀ he₀ v).D)] {Value : Type}
    [Finite Value] (base : (EtSite (Sp (AtOrder.room a F levels e₀ he₀ v).D)).pt)
    (coord : Sol base.rv (AtOrder.room a F levels e₀ he₀ v).E → Value)
    (invariant : ∀ (g : EtPath base base) s, coord (g.trSol s) = coord s)
    (act : GL (F v.1).I (ZMod (2 ^ levels v.1)) → Value → Value) :
    a.ReadIncidence F levels e₀ he₀ where
  kind := kind
  vertices := {v}
  R₀ := (AtOrder.room a F levels e₀ he₀ v).D
  P := (AtOrder.room a F levels e₀ he₀ v).E
  ψ := a.roomMap F levels e₀ he₀ v
  readable := a.roomMap_readable v
  Value := Value
  base := base
  coord := coord
  invariant := invariant
  act g := act (g v.1 v.2)
  act_local _ _ h := congrArg act (h v (Set.mem_singleton _))

end SeedLines

/-- **A product of readable maps is readable.** The map from a relative tensor product is
readable when it is on both factors. This reduces readability of a product of frame torsors to
the coefficients and the separate frame generators. -/
theorem Subring.productMap_mem {R₀ A₁ A₂ T : Type} [CommRing R₀] [CommRing A₁] [CommRing A₂]
    [CommRing T] [Algebra R₀ A₁] [Algebra R₀ A₂] [Algebra R₀ T] (Q : Subring T)
    (f : A₁ →ₐ[R₀] T) (g : A₂ →ₐ[R₀] T) (hf : ∀ x, f x ∈ Q) (hg : ∀ x, g x ∈ Q)
    (x : TensorProduct R₀ A₁ A₂) : Algebra.TensorProduct.productMap f g x ∈ Q := by
  induction x with
  | tmul x y =>
    rw [Algebra.TensorProduct.productMap_apply_tmul]
    exact Q.mul_mem (hf x) (hg y)
  | add x y hx hy => rw [map_add]; exact Q.add_mem hx hy

/-- **Readable on generators.** A map whose values on a set of ring generators lie in a subring
has all its values there. -/
theorem Subring.map_mem_of_closure {P T : Type} [CommRing P] [CommRing T] (Q : Subring T)
    (ψ : P →+* T) {G : Set P} (hG : Subring.closure G = ⊤) (h : ∀ g ∈ G, ψ g ∈ Q) (p : P) :
    ψ p ∈ Q := by
  have hle : Subring.closure G ≤ Q.comap ψ := Subring.closure_le.mpr h
  exact hle (hG ▸ Subring.mem_top p)

end SectionConjecture.LogBound.TraceCharts
