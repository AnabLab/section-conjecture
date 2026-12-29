import SectionConjecture.LogBound.BoundaryCosts.SampledLeaves
import SectionConjecture.LogBound.MarkedWindows.TemplateIdentification
import SectionConjecture.LogBound.PassiveWindows.MarkedSource

/-!
# The leaves of the sampled operand at infinity

Lemma 22.1 (`lem:compile5`, trmean.tex 53–58 and 74–88), trwindow.tex 209–221 ("Conjugate their
direct sums in this index by the unitary Fourier matrix … Apply these gates to repeated products of
templates"), addendum W1 and W5 (lines 1198, 1202, 1213, 1215), Proof-TemplateProducts §§2 and
4–6. This is the at-infinity side of the O5 leaf identification of #2100. It ties the sampled
leaves of a chart (`Factors.SampledLeaves`) to the template leaves of the operand pair at infinity
and to the stored full-array units of the marked windows.

* `PassiveWindows.ArchLeaves`: the sampled leaf gates on the template register; the evaluation of
  their Fourier conjugates from the stored units; the placed letter gates as evaluated atoms with
  the actual preparations, and the preparations as the transported digit shears; the port order
  and spectator of the sampled operand, with the link of every sampled leaf to its template leaf
  and the resulting full operand.
* `ArchLeaves.U`: the full-array leaf gate, the Fourier conjugate of the sampled leaf gate.
* `ArchLeaves.full`: the sampled operand is the tree of the extended sampled leaf gates at the
  padded template points (the field `Terms.full`), derived from the leafwise `link`; through
  `SignalTerms.Tree.map_value` (isometries carry trees to trees) and `isometry_transfer`.
* `ArchLeaves.back`: the inverses of the extended leaf gates are evaluated from the inverse units.
* `ArchLeaves.letters`, `ArchLeaves.hV`: the letter gates are evaluated from the atoms of
  `ArchProducts.templates_evaluated`, hence the hypothesis `hV` of `ArchProducts.templates_pair`
  and of `OperandLetters.at_infinity` (#2914).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignalTerms.Tree

open OAI.NumberTheory.Transcendence.Schanuel.CAT

/-- **An isometry carries the value of a geodesic tree to the value at the images of the leaves**
(W2, addendum line 1199: tensoring with a fixed factor is an isometry in each argument, so it
commutes with geodesics, as do the gates). -/
theorem map_value {α : Type} {X Y : Type*} [MetricSpace X] [Space X] [MetricSpace Y] [Space Y]
    {f : X → Y} (hf : Isometry f) (g : α → X) (T : Tree α) :
    f (T.value g) = T.value (f ∘ g) := by
  induction T with
  | leaf a => rfl
  | mix u v t hu hv => rw [value, value, hf.map_chord, hu, hv]

end SectionConjecture.LogBound.SignalTerms.Tree

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks

local instance : InterpolationSystem := recovery.sky

open Schanuel.Pairing WindowErrors FinitePanels ArchDecay
open PlacementMean ArchProducts VolumeComparison
open scoped Classical

variable {P d : ℕ} {r : Regime} {k : ℝ}

attribute [local instance] Arch.nonzero

/-- The transfer of a full array to a register of the supplied length is an isometry. -/
theorem isometry_transfer {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale} {M N : ℕ}
    [NeZero M] [NeZero N] {m : ι → ℕ} [∀ i, NeZero (m i)] (h : M = N) :
    Isometry (transfer (W := W) (m := m) (X := X) h) := by
  subst h
  exact isometry_id

/-- **The leaves of one marked chart at infinity** (the at-infinity side of the O5 leaf
identification of #2100; trmean.tex 53–58, 74–88; trwindow.tex 209–221; addendum W1, W5, lines
1198, 1202, 1213, 1215; Proof-TemplateProducts §§2, 4–6). The inputs are the sampled leaves `SL`
of the chart on the factors `p`, the depth `n` and fractions `θ` of the design, the GHZ system `T`,
the template register `Xt` with its digit registers `Dt`, bit charts `cf` and digit coordinates
`φ`, the width `τ`, the stored full-array units `entry q l` of the moving leaves with the
preparations `prep q` of the placed letters, at the raw rows `q : R`, the enumeration `enum` of the
windows of the chart in these rows, the archimedean ports `port`, the port equivalences `rel` of
the padded register with the unit ports, and the placed letter gates `V`. The reference leaves
carry the identity unit (`Sum.elim (entry q) 1`). Required:
* `g₀`, `absolute`, `eval`: the sampled leaf gates; the Fourier conjugate of each, extended by the
  identity on the padding, is the evaluation of the stored unit (the `hU` of
  `ArchProducts.templates_evaluated`), with absolute convergence of the unit and its inverse. The
  inverse follows (`ArchLeaves.back`).
* `atoms`, `prep_eq`, `clip`: every placed letter `(ℓ, some r)` is evaluated from the leaf unit
  followed by its actual preparation (the letter form of the target `same_atoms` of the O5
  proposal), the actual preparations are the port permutations `templatesPorts` of the digit
  shears carried along `rel`, and the clipping letters, which the code does not read, carry the
  leaf gate. Hence `ArchLeaves.hV`.
* `S`, `j`, `s`, `link`: the port order `j` and spectator `s` of the sampled operand. For every
  leaf, the sampled block diagonal `SL.v ℓ` at the template point `SL.x ℓ`, joined with the scalar
  factor and transferred, is the extended `g₀ ℓ` at the padded template point (`link`). The sampled
  operand is then the tree of these (`ArchLeaves.full`, the field `Terms.full` for
  `Terms.X := Xt ◇ ampR Xt n`), since joining, `toCell`, `transfer` and `augment j s` are
  isometries and preserve the chords of the tree (W2, addendum line 1199).

Plug-in of the stored rows of #2924 (`OperandSheets`). At a raw index and label,
`A : Banks D h o` gives `Jv := A.L`, `Kv := A.K`, `R := Fin h`,
`Pr i := (A.B i).W.gen.portLayout.port`, `entry i := (A.row i).placement.motion` and
`prep i := (A.row i).placement.prep`, of type `(Block (A.B i).W.gen.portLayout A.L A.K)ˣ` and
`Equiv.Perm` of its ports; `enum` is the actual enumeration of the windows of the chart in the rows.
Then the leaf unit `Sum.elim (entry i) 1` is `(A.row i).placement.leaf`, the atom of `atoms` is
`(A.row i).placement.gates (letter (ℓ, some r))` (`Placement.placed`,
`Banks.Fits.registered_placed`), so that `atoms` gives the target `same_atoms`
`(D.copies idG V a).mat k = ((port k).evalM ((A.row (enum k)).placement.gates a).val).submatrix …`
on the point and reference letters (`OperandLetters.copies_point`, `copies_ref` of #2914; at the
base letter both sides are the identity). The receiver (`MarkedWindows.FrozenLeaves`) uses the
same entries, read along its own window enumeration, so the two port maps land on the same port
set `Pr (enum k)`. If the raw bank changes along the windows, first normalize the units to one field
and variable set (as `placed_unit` does with `upU`), since the evaluation lemmas of `FullRows` use
one series ring. The digit charts `φ` of the moving leaves come from the moving preparation and are
the same for the four ordinary readings; those of the reference leaves come from the reference of
the test (answers 1 and 4 of adamtopaz on #2098, 26 Dec). -/
structure ArchLeaves {c : ProductDisks.Chart r k P d} [NeZero P] {p : Factors c}
    {z : UnitAddTorus (Fin d)} {Ip Jr : Type} {E : SignalTerms.Tree (Ip ⊕ Jr)}
    {Jc Kc : Type} [Field Kc] [Fintype Jc] {Pc : c.ι → Type} [∀ i, Fintype (Pc i)]
    [∀ i, DecidableEq (Pc i)] {unitc : Ip ⊕ Jr → ∀ i, (Matrix (Pc i) (Pc i) (Puiseux Jc Kc))ˣ}
    {portc : Circle → Port Jc Kc .arch}
    (SL : Factors.SampledLeaves p z E Pc unitc portc) (n : ℕ)
    {g : Ip ⊕ Jr → ℕ} (θ : ∀ ℓ, Fin (g ℓ) → unitInterval)
    (T : GHZ.System c.F.W) (Xt : ThermalReg c.F.W.thermalScale) (τ : ℝ)
    (Dt : ∀ ℓ, Fin (g ℓ) → ThermalReg c.F.W.thermalScale)
    (cf : ∀ ℓ j i, GHZ.Config (Dt ℓ j i)) (φ : ∀ ℓ i, Xt i ≃ ∀ j, Dt ℓ j i)
    {Jv Kv : Type} [Field Kv] [Fintype Jv] {R : Type} (Pr : R → Type)
    [∀ q, Fintype (Pr q)] [∀ q, DecidableEq (Pr q)]
    (entry : ∀ q, Ip → (Matrix (Pr q) (Pr q) (Puiseux Jv Kv))ˣ)
    (prep : ∀ q, Ip ⊕ Jr → Slot n × List Bool → Equiv.Perm (Pr q))
    (enum : c.ι → R) (port : c.ι → Port Jv Kv .arch)
    (rel : ∀ k, (beltP P c.w.m ◇ (Xt ◇ ampR Xt n)) k ≃ Pr (enum k))
    (V : (Ip ⊕ Jr) × Option (Slot n × List Bool) →
      (beltP P c.w.m ◇ (Xt ◇ ampR Xt n) ⇝ beltP P c.w.m ◇ (Xt ◇ ampR Xt n))) where
  /-- The sampled leaf gates, in sample coordinates on the template register. -/
  g₀ : Ip ⊕ Jr → (beltP P c.w.m ◇ Xt ⇝ beltP P c.w.m ◇ Xt)
  /-- The leaf units and their inverses converge absolutely at the archimedean ports. -/
  absolute : ∀ ℓ : Ip ⊕ Jr, ∀ᶠ k in c.F.W.U,
    (port k).Absolute (Sum.elim (entry (enum k)) (fun _ => 1) ℓ).val ∧
      (port k).Absolute (Sum.elim (entry (enum k)) (fun _ => 1) ℓ).inv
  /-- The Fourier conjugate of the sampled leaf gate, extended by the identity on the padding, is
  the evaluation of the leaf unit (the `hU` of `ArchProducts.templates_evaluated`). -/
  eval : ∀ ℓ : Ip ⊕ Jr, ∀ᶠ k in c.F.W.U,
    (invG assocG ⨟ ((invG (dftGate (fun i => P * c.w.m i) ⨷ idG) ⨟ g₀ ℓ ⨟
      (dftGate (fun i => P * c.w.m i) ⨷ idG)) ⨷ idG) ⨟ assocG :
        beltP P c.w.m ◇ (Xt ◇ ampR Xt n) ⇝ _).mat k =
      ((port k).evalM (Sum.elim (entry (enum k)) (fun _ => 1) ℓ).val).submatrix (rel k) (rel k)
  /-- **The atoms** (the target `same_atoms`): each placed letter is evaluated from the leaf unit
  followed by the actual preparation of the letter. -/
  atoms : ∀ (ℓ : Ip ⊕ Jr) (r : Slot n × List Bool), ∀ᶠ k in c.F.W.U,
    (V (ℓ, some r)).mat k =
      ((port k).evalM (Sum.elim (entry (enum k)) (fun _ => 1) ℓ *
        glPerm (Puiseux Jv Kv) (prep (enum k) ℓ r)).val).submatrix (rel k) (rel k)
  /-- **The actual preparations are the transported shears**: the port permutation of the digit
  shears of the letter, carried to the unit ports along `rel`. -/
  prep_eq : ∀ (ℓ : Ip ⊕ Jr) (r : Slot n × List Bool), ∀ᶠ k in c.F.W.U,
    prep (enum k) ℓ r = (rel k).permCongr (templatesPorts φ cf n (ℓ, some r) k)
  /-- The clipping letters, which the code does not read (`copies_o`), carry the leaf gate. -/
  clip : ∀ ℓ : Ip ⊕ Jr, ∀ᶠ k in c.F.W.U, (V (ℓ, none)).mat k =
    ((port k).evalM (Sum.elim (entry (enum k)) (fun _ => 1) ℓ).val).submatrix (rel k) (rel k)
  /-- The spectator register of the sampled operand. -/
  S : ThermalReg c.F.W.thermalScale
  /-- The order of the combined registers. -/
  j : (Xt ◇ ampR Xt n) ◇ S ⇝ ((c.X ◇ c.Y) ◇ (c.join.tray p.t p.q).reg).post
  /-- The spectator. -/
  s : Cell c.F.W S
  /-- **The link of each sampled leaf with its template leaf** (Proof-TemplateProducts §2: "For a
  sampled matrix `U_l` the gate on the full array is the Fourier conjugate of the block diagonal
  matrix"): the sampled block diagonal at the template point, joined with the scalar factor and
  transferred, is the extended sampled leaf gate at the padded template point, behind the
  spectator and the order `j`. -/
  link : ∀ ℓ : Ip ⊕ Jr, transfer (width c)
      (joined c.w c.join p.t p.q (run (SL.v ℓ) (hallO c.F.C (c.w.Belt c.F) ⊠ SL.x ℓ))
        p.a).toCell =
    augment j s ((invG assocG ⨟ (g₀ ℓ ⨷ idG) ⨟ assocG).enter
      (cellO c.F.W (beltP P c.w.m) ⊠
        (run (MatrixIso.perm (X := row (Dt ℓ)) (Y := Xt) fun i => (φ ℓ i).symm)
          (templates T (Dt ℓ) fun j => (θ ℓ j : ℝ) * τ) ⊠ amp (cellO c.F.W Xt) n)))

namespace ArchLeaves

variable {c : ProductDisks.Chart r k P d} [NeZero P] {p : Factors c} {z : UnitAddTorus (Fin d)}
    {Ip Jr : Type} {E : SignalTerms.Tree (Ip ⊕ Jr)} {Jc Kc : Type} [Field Kc] [Fintype Jc]
    {Pc : c.ι → Type} [∀ i, Fintype (Pc i)] [∀ i, DecidableEq (Pc i)]
    {unitc : Ip ⊕ Jr → ∀ i, (Matrix (Pc i) (Pc i) (Puiseux Jc Kc))ˣ}
    {portc : Circle → Port Jc Kc .arch} {SL : Factors.SampledLeaves p z E Pc unitc portc}
    {n : ℕ} {g : Ip ⊕ Jr → ℕ} {θ : ∀ ℓ, Fin (g ℓ) → unitInterval} {T : GHZ.System c.F.W}
    {Xt : ThermalReg c.F.W.thermalScale} {τ : ℝ}
    {Dt : ∀ ℓ, Fin (g ℓ) → ThermalReg c.F.W.thermalScale}
    {cf : ∀ ℓ j i, GHZ.Config (Dt ℓ j i)} {φ : ∀ ℓ i, Xt i ≃ ∀ j, Dt ℓ j i}
    {Jv Kv : Type} [Field Kv] [Fintype Jv] {R : Type} {Pr : R → Type}
    [∀ q, Fintype (Pr q)] [∀ q, DecidableEq (Pr q)]
    {entry : ∀ q, Ip → (Matrix (Pr q) (Pr q) (Puiseux Jv Kv))ˣ}
    {prep : ∀ q, Ip ⊕ Jr → Slot n × List Bool → Equiv.Perm (Pr q)}
    {enum : c.ι → R} {port : c.ι → Port Jv Kv .arch}
    {rel : ∀ k, (beltP P c.w.m ◇ (Xt ◇ ampR Xt n)) k ≃ Pr (enum k)}
    {V : (Ip ⊕ Jr) × Option (Slot n × List Bool) →
      (beltP P c.w.m ◇ (Xt ◇ ampR Xt n) ⇝ beltP P c.w.m ◇ (Xt ◇ ampR Xt n))}
    (A : ArchLeaves SL n θ T Xt τ Dt cf φ Pr entry prep enum port rel V)

/-- **The full-array leaf gate** of a leaf: the Fourier conjugate of its sampled gate (trwindow.tex
211–212; trmean.tex 55–57). This is the `U` of `ArchProducts.templates_pair` and of
`OperandLetters.at_infinity` (#2914). -/
def U (ℓ : Ip ⊕ Jr) : beltP P c.w.m ◇ Xt ⇝ beltP P c.w.m ◇ Xt :=
  invG (dftGate (fun i => P * c.w.m i) ⨷ idG) ⨟ A.g₀ ℓ ⨟ (dftGate (fun i => P * c.w.m i) ⨷ idG)

/-- **The sampled operand is the tree of the extended sampled leaf gates at the padded template
points** (the field `Terms.full` for `Terms.X := Xt ◇ ampR Xt n`; Proof-TemplateProducts §2: "The
full-array equality `Terms.full` must use the same sample expression in `Factors.x`"). From `link`
and `SL.hx`: joining with the scalar factor, `toCell`, `transfer` and `augment` are isometries, so
they carry the tree of the gated leaves to the tree of their images (`SignalTerms.Tree.map_value`;
W2, addendum line 1199). -/
theorem full : transfer (width c) p.program.x.toCell = augment A.j A.s
    (E.value fun ℓ => (invG assocG ⨟ (A.g₀ ℓ ⨷ idG) ⨟ assocG).enter
      (cellO c.F.W (beltP P c.w.m) ⊠
        (run (MatrixIso.perm (X := row (Dt ℓ)) (Y := Xt) fun i => (φ ℓ i).symm)
          (templates T (Dt ℓ) fun j => (θ ℓ j : ℝ) * τ) ⊠ amp (cellO c.F.W Xt) n))) := by
  have hF : Isometry fun x : Hall c.F.C (c.w.Belt c.F ◇ c.X ◇ p.t.reg) =>
      transfer (width c) (joined c.w c.join p.t p.q x p.a).toCell :=
    (isometry_transfer (width c)).comp (Zone.isometry_toCell.comp
      ((isometry_run _).comp ((isometry_run _).comp (isometry_pack_right p.a))))
  have h := SignalTerms.Tree.map_value hF
    (fun l => run (SL.v l) (hallO c.F.C (c.w.Belt c.F) ⊠ SL.x l)) E
  rw [← SL.hx] at h
  refine h.trans (Eq.trans ?_ (SignalTerms.Tree.map_value (preserves A.j A.s) _ E).symm)
  exact congrArg E.value (funext A.link)

/-- **The inverses of the extended leaf gates are evaluated from the inverse units** (W5: "Every
gate and inverse"; from convergence and the unit law, `FullRows.back_eq_evalM_inv`). -/
theorem back (ℓ : Ip ⊕ Jr) : ∀ᶠ k in c.F.W.U,
    (invG assocG ⨟ (A.U ℓ ⨷ idG) ⨟ assocG : beltP P c.w.m ◇ (Xt ◇ ampR Xt n) ⇝ _).back k =
      ((port k).evalM (Sum.elim (entry (enum k)) (fun _ => 1) ℓ).inv).submatrix (rel k) (rel k) :=
  ((A.absolute ℓ).and (A.eval ℓ)).mono fun k hk =>
    FullRows.back_eq_evalM_inv _ k (port k) (rel k) _ hk.1.1 hk.1.2 hk.2

include A in
/-- **The letter gates are evaluated atoms** in the form of `ArchProducts.templates_evaluated`:
from `atoms` and `prep_eq` at the placed letters, and from `clip` at the clipping letters, where
the port permutation `templatesPorts` is the identity. -/
theorem letters (ci : (Ip ⊕ Jr) × Option (Slot n × List Bool)) :
    ∀ᶠ k in c.F.W.U, (V ci).mat k =
      ((port k).evalM (Sum.elim (entry (enum k)) (fun _ => 1) ci.1 *
        glPerm (Puiseux Jv Kv) ((rel k).permCongr (templatesPorts φ cf n ci k))).val).submatrix
          (rel k) (rel k) := by
  obtain ⟨ℓ, _ | r⟩ := ci
  · filter_upwards [A.clip ℓ] with k hk
    have e : (rel k).permCongr (templatesPorts (P := P) (m := c.w.m) φ cf n (ℓ, none) k) = 1 := by
      ext x
      simp [templatesPorts, ArchProducts.expansionPorts]
    rw [e, map_one, mul_one]
    exact hk
  · filter_upwards [A.atoms ℓ r, A.prep_eq ℓ r] with k hk he
    rw [← he]
    exact hk

/-- **The hypothesis `hV` of `ArchProducts.templates_pair`** (and of `OperandLetters.at_infinity`,
#2914) for the placed letter gates, with the full-array leaf gates `A.U` and the digit shears. -/
theorem hV [Presentation.Sound] (ci : (Ip ⊕ Jr) × Option (Slot n × List Bool))
    (w : Cell c.F.W (beltP P c.w.m ◇ (Xt ◇ ampR Xt n))) :
    (V ci).enter w = (templatesGate A.U (fun ℓ => shearGate (φ ℓ) (cf ℓ)) n ci).enter w :=
  templates_evaluated A.U φ cf n port rel (fun ℓ k => Sum.elim (entry (enum k)) (fun _ => 1) ℓ)
    (fun ℓ => (A.absolute ℓ).mono fun _ hk => hk.1) A.eval V A.letters ci w

end ArchLeaves

end
end SectionConjecture.LogBound.PassiveWindows
