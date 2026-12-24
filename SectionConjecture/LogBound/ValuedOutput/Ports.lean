import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.GeneratorVolume
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixLaws

/-!
# The valued volume under relabellings of the rows and the ports

Two generators have the same valued volume when equivalences of their rows and of their ports
carry one coefficient matrix to the other, and the equivalence of the ports is local for the
vertical sites: it maps ports that are related at a site to ports that are related at the same
site (`Layout.Local`). The scene of a generator at a hub is the atom at the hub on the rows times
the sites of the ports (`PortLayout.scene`). Both relabellings together are local on the scene
(any relabelling of the rows is local for the atom), and the nonarchimedean price does not change
under a local relabelling (`NonarchimedeanPrice.equiv`).

This compares readings whose ports are the same sites in another order. Examples are the bands of
a test, `(Y → C) × M.port`, and the layout of a bank, `M.port × (Y → C)`. Their ports differ by
`Equiv.prodComm`, which is local because the relation of a product is the conjunction of the
relations of its factors. OpenAI/math has only the reindexing of the rows (`vol_reindexₚ`).

* `faceₚ_equiv`, `feeₚ_equiv`, `volₚ_equiv`: the price at every hub, the prelimit expression and
  the volume agree.
* `local_prodComm`: `Equiv.prodComm` is local from `m.prod n` to `n.prod m`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ValuedOutput

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel.Presentation PadicSchanuel.LocalWeights Schanuel.Presentation.Gen
open Schanuel.ThermalPrice (vec)
open scoped Classical

variable {X X' : Type}

/-- Relabellings of the rows and of the ports, the latter local, are local on the scene at every
point `p`. -/
theorem local_scene {m m' : PortLayout} (r : X ≃ X') (e : m.port ≃ m'.port)
    (he : m.net.Local m'.net e) (p : Plane) :
    (m.scene p X).Local (m'.scene p X') (Equiv.prodCongr r e) :=
  fun a _ _ h => ⟨fun hp => congrArg r (h.1 hp), he.map wall a h.2⟩

/-- Interchanging the factors of a product of port layouts is local. -/
theorem local_prodComm (m n : PortLayout) :
    (m.prod n).net.Local (n.prod m).net (Equiv.prodComm m.port n.port) :=
  fun _ _ _ h => ⟨h.2, h.1⟩

variable [HasFullValueGroup] (g : Gen X) (g' : Gen X') (r : X ≃ X')
  (e : g.portLayout.port ≃ g'.portLayout.port) (he : g.portLayout.net.Local g'.portLayout.net e)
  (hm : ∀ x q, g'.mat (r x) (e q) = g.mat x q) (b : ValuedVolumeData)

include he hm

/-- **The price at a hub under a relabelling of the rows and a local relabelling of the
ports.** -/
theorem faceₚ_equiv [Finite X] [Finite X'] (h : ℝ) : g.faceₚ b h = g'.faceₚ b h := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty X' := r.symm.isEmpty
    rw [face_emptyₚ, face_emptyₚ]
  · have : Nonempty X' := r.symm.nonempty
    rw [face_eqₚ, face_eqₚ, ← b.price.equiv (local_scene r e he (b.hub h)) (vec g'.mat)]
    congr 1
    funext q
    exact (hm q.1 q.2).symm

/-- The prelimit expression under a relabelling of the rows and a local relabelling of the
ports. -/
theorem feeₚ_equiv [Fintype X] [Fintype X'] (h : ℝ) : g.feeₚ b h = g'.feeₚ b h := by
  rw [feeₚ, feeₚ, faceₚ_equiv g g' r e he hm, Fintype.card_congr r]

/-- **The valued volume under a relabelling of the rows and a local relabelling of the ports.**
Two generators have the same volume when equivalences of their rows and of their ports, the
latter local for the sites, carry one coefficient matrix to the other. -/
theorem volₚ_equiv [Fintype X] [Fintype X'] : g.volₚ b = g'.volₚ b := by
  rw [volₚ, volₚ]
  exact iInf_congr fun h => feeₚ_equiv g g' r e he hm b h

end

end SectionConjecture.LogBound.ValuedOutput
