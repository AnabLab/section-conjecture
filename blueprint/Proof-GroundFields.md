# Which embedding is fixed when the path vertices are chosen?

[All mathematical checks](ProofChecks.md) · [Prescribed rows](Proof-PrescribedRows.md) · [Selection](Proof-Selection.md)

25 December 2026 · §§12, 20, 22 and 23.8 · trperiod 388–413 and 594–612, trmark 95–149 and 153–220, trmean 205–274, trsync 6–34 and 100–110

**Conclusion.** In the paper one may put the finite geometric data in the fixed ground field before sampling. In the Lean construction, including constants in the coefficient field at the receiver does not by itself fix their complex images. The two statements about the ground field need different proofs. Below, the identity on the included constants is exact. The last section gives sufficient conditions for using a finite list when the complex law has a smaller fixed field. Realizing these conditions for the actual diagrams remains a formalization obligation.

## 1. The order in the paper

Write $F$ for a field over which the abelian variety is defined and $K$ for a fixed finite extension containing the additional ground data. These letters denote fields throughout this note. Distinguish the choice of a complex embedding on $K$ from the choice of a lift to the coefficient field used at a particular scale.

Choose the coordinates and the finite geometric spread, then $T$ in the open of constant ranks, then the lifts and path vertices. The short step condition in [M] 7161–7172 concerns disks in one complex realization at a fixed nonzero line parameter. In trmark 153–186 one interpolates the vertices over the finite fibre and shrinks the open while keeping the fibre. Only finitely many coefficients are involved. Include the constant seed systems, sections and paths as well. In [S] 13247–13254 it is exactly this kind of ground data whose embedding is fixed. The fixed choices precede the smallness requirement on the initial multiple.

For an extension $L/K$ of number fields, precisely $[L:K]$ embeddings into $\mathbb C$ extend a given embedding of $K$, by separability. Thus, even if $L$ grows with the scale, the cost of imposing the fixed restriction among all embeddings over $F$ is $[K:F]$. Under the unrestricted law the cost is $[K:\mathbb Q]$. Both are constants. For a nonnegative contribution $X$ and the event $E$ of the prescribed restriction,
$$
 \mathbb E(X\mid E)=\mathbb E(X1_E)/\Pr(E)\le\mathbb E(X)/\Pr(E).
$$
The same calculation applies to the joint law with the local functionals. The translated grid gives the lower bound for the working box at **every** permitted embedding by trperiod 594–612. The finite-place laws conditional on the record still have total mass one. This proves the required bound under the order in trsync 6–34 and 83–110. Fixing the restrictions on the larger *scale-dependent* coefficient field occurs later by passing to a subsequence at fixed scale. It would be unjustified to charge its full degree as a fixed constant.

## 2. The identity available before applying either embedding

Use $k$ for the algebraically closed field of algebraic numbers of the formalization, $i_p:k\to\mathbb C_p$ for its given map, $E$ for the included finite field at the receiver and $E'$ for the larger fixed field of the marked sample. Write $L$ for the sample field over $E'$, $j:L\to\overline{\mathbb Q}$ for its chosen map. This is the notation of [MarkedCentres.Constants](../SectionConjecture/LogBound/MarkedCentres/Constants.lean) and [Receivers](../SectionConjecture/LogBound/MarkedCentres/Receivers.lean) with the field names separated.

For each record $a$ let $u_a:L\to k$ and $v_a:k\to\overline{\mathbb Q}$ be the two maps of its [chosen extension](../SectionConjecture/LogBound/MarkedCentres/Centre.lean). The marked equality is $v_a u_a=j$. The other compatibility says that $i_pu_a$ restricts to the given inclusion of $E'$. For $c\in k$ with $i_p(c)\in E$, let $b$ denote this element of $E'$. Then
$$
 i_p(u_a(b))=i_p(c),\qquad u_a(b)=c,\qquad v_a(c)=j(b).
$$
The middle equality uses injectivity. The last equality is independent of $a$. It is the intermediate equality in the proof of *constant*, lines 49–56, before applying the receiver embedding.

* At a receiver $w$, the event giving the required record also imposes $wj|_{E'}=\mathrm{incl}$. Hence $wv_a(c)=i_p(c)$, exactly *Centre.on_ground*. This applies to every request with its own $w$.
* At infinity the conclusion is $\sigma v_a(c)=\sigma j(b)$. This still gives a single restriction on the included field for all records at that draw. It says nothing about which complex extension of the ground embedding was chosen.

For a constant seed defined on a dummy line over $K\subset k$, use the fixed $k$-valued centre at parameter zero followed by $v_a$. The restrictions on its coefficients then agree over the records. A common embedding of the field of the final matrices alone would not ensure this if the constant systems had originally been evaluated at unrelated centres.

## 3. A check on the current selection interface

[PeriodBoxes.accepted](../SectionConjecture/LogBound/PeriodBoxes/Embedding.lean) asks for an $F$-algebra embedding and membership of the point in the working set. [PeriodBoxes.Draw](../SectionConjecture/LogBound/PeriodBoxes/Draw.lean) uses the corresponding law over $F$. Here $F$ is the projector field. [Contains](../SectionConjecture/LogBound/TorusCharts/Transfer.lean) is a condition at the finite place. If $F=\mathbb Q$ and $K=\mathbb Q(\sqrt 2)$, the two possible images of $\sqrt 2$ already demonstrate the distinction. The step from $0$ to $3-2\sqrt 2$ satisfies $4|3-2\sqrt 2|<1$ in one embedding and fails in the other. Algebraic nonvanishing is insufficient to transport a short step bound.

There is a second quantifier to check. [Before](../SectionConjecture/LogBound/JointInputs/Schedule.lean) ranges over **every** permitted schedule. A claim that one may restrict to a favourable embedding of $K$ with positive probability proves less than this. An additional rejection event of fixed positive probability also fails the vanishing condition in [Cloud.Caps](../SectionConjecture/LogBound/RowAssembly/Cloud.lean).

## 4. A finite construction for the smaller ground law

Here is the field argument for one way to supply the missing alternatives. It uses the provision for a finite list in trperiod 395–398 and the simultaneous prescriptions in trchoice 378–421.

1. Fix the finite field $K_b/F$ of the underlying target data, including the prescribed coordinates, before auxiliary generation. For each embedding of $K_b$ over the fixed embedding of $F$, perform generation for that complex realization. Enclose the resulting algebraic diagrams in a common finite normal extension $K_1/K_b$. Include all their conjugate algebraic diagrams over $K_b$.
2. Intersect the finitely many required dense opens on the target over $k$. Choose **one** prime-to-$2p$ torsion point $T$ in the intersection by trperiod 400–410. Put $T$ and the lifts in a larger finite field $K_2$ containing $K_1$. For any embedding of $K_2$, the restriction to $K_1$ differs from the designed extension of its $K_b$ embedding by a member of $\mathrm{Gal}(K_1/K_b)$. Use the copy giving the designed diagram there. The point $T$ was chosen after taking all conjugates of the opens, so its image lies in that diagram's open.
3. At each such embedding of $K_2$ choose paths through **all** the corresponding lifts by trmark 153–186. Include the constant paths. Put the remaining coefficients in a finite normal extension $K_3/K_2$. Include all conjugates of these new choices over $K_2$. This second operation fixes the target, $T$, the lifts and the chosen diagram.
4. For an actual embedding $\sigma$ of $K_3$ and the intended extension $\tau$ of $\sigma|_{K_2}$, normality gives $g\in\mathrm{Gal}(K_3/K_2)$ with $\sigma g=\tau$. For each path coefficient $b$ use the prepared copy $g(b)$. Evaluation at $\sigma$ gives exactly $\tau(b)$. This terminates the construction even if algebraic path vertices have enlarged the field. It never uses an assertion that applying an arbitrary automorphism preserves a complex inequality.

In applying this argument, choose the copy by the ground restriction alone. By §2 it is common to all the records, and by [RowAssembly.Outcome](../SectionConjecture/LogBound/RowAssembly/Outcome.lean) the base embedding at a stage is independent of the replica, cloud index and private angle. Thus the copy may not be chosen anew for a request, a window or a marking. The same index must govern the actual arithmetic tests and their geometric interpretation.

**Remaining checks for a Lean implementation.** A construction using this list must supply a fixed register format accommodating every alternative, one finite set of tests before selection and the analytic and arithmetic bounds for *all registered tests*. They include the internal trace bound even for a copy whose paths are used for geometric approximation at another embedding. The distinction in trmark 439–483 is useful here. On the larger open the norm bound uses regular functions, pole orders, the local chart radii and bounded Taylor translations. It does not require short-step approximation there. Take the union of the finitely many excluded divisors, keeping the origin, and the maximum of the resulting constants. Shrink the working neighbourhood and the preassigned local radii for all the alternatives before the initial multiple. The finite list adds a fixed factor to the error estimates. The [trace calculation](Proof-InternalTrace.md) still uses the complete uniform fibre for each test.

The field argument does not identify a particular set of Lean gates with these diagrams. A reduction using it needs the actual registration, constant-field equality, common addresses and the interpretation on the selected copy. An alternative implementation that genuinely conditions on the larger fixed field from the beginning must show that its schedules meet the same input interface.
