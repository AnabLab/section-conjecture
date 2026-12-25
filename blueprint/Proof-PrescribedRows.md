# Which data can be fixed before choosing the marked rows?

[All mathematical checks](ProofChecks.md) · [Errata](../manuscript/ERRATA.md)

25 December 2026 · §§20–23 · trmark 188–309, trwindow 199–214, trchoice 219–246 and 351–405, trsync 1–48

**Question.** A reduction of [jointInputs](../SectionConjecture/LogBound/JointInputs/Existence.lean) may specify the tests before sampling and ask for their geometric interpretation later. What has to be shared between those assertions?

**Conclusion.** The prescription can be chosen in advance as a rule with the arguments below. Several of its values have to vary. The following checks give necessary identifications for such a reduction and ways to obtain them from the construction in the paper. They do not supply the geometric instance in Lean.

## 1. Order of the finite choices

Use $K$ for the manuscript scale $k$, $n$ for the physical dyadic replica number, and $B$ for the manuscript cloud size. In the [receiver convention](Proof-ReceiverUnits.md) these are $K=w^2$, $n=2^{m+3}$, $B=b+1$. The indices of a [PriceRows.Suite](../SectionConjecture/LogBound/PriceRows/Block.lean) are $K,b,m$.

| When | What the choice may involve |
|---|---|
| Fixed geometric diagram | Open sets and finite étale spread, paths with their vertices, bottom covers, maps of lattices, scalar seed families and the rule assigning shears |
| Fixed accuracy and format | Uniform bounds, cutoff, accuracy of meshes, the templates of the expressions and a bound on the number of tests |
| At the packet scale, before sampling | Closed point, alternatives, genuine lifts, frame torsors at all required levels, coherent cusp roots, field for the coefficients, all the retained prescriptions |
| At a prescribed replica and cloud index | Replicated label actions, jet cutoffs, positions, number of windows, the actual scored rows for each allowed list and order |
| On the selected cloud | The constant values of finitely valued counts, the actual successful entries and their identification with the readings at the selected units |

The rule for the fourth row of the table is specified before sampling. This is compatible with one common law for every replica in trsync 1–34. The rule has to supply the data at every required replica. It cannot depend on which rotations or units subsequently succeed. The [selection check](Proof-Selection.md) explains why the successful replica itself may be chosen late.

### What changes with the level

The cover $U'\to U$ in trmark 95–121 has fixed degree. This counts lifts, before choosing frames. The set $\mathcal T_K$ in trmark 193–220 is obtained from the frames of the systems and vertices at the required binary levels. Take all frames at each distinct vertex and reuse the chosen frame at every occurrence of that vertex. On the connected spread the degree of each finite étale marking cover is constant at **that level**. This supplies equal cardinalities for both centres and all lifts there. Its field at a given centre is independent of $n,B$.

A level-independent frame count would fail even for the full frames of a free module of rank one over $\mathbb Z/2^a$, with $2^{a-1}$ frames for $a\ge1$. The actual joint frame set also includes systems and maps other than the frame at a single vertex. The type [MarkedChart.Marking](../SectionConjecture/LogBound/MarkedCharts/Basic.lean) describes the sheets of one level at a centre. A count for this type alone cannot certify that the product list uses each simultaneous choice with the correct multiplicity. The arithmetic list must enumerate the full fibre, or repeat each entry with the same multiplicity. This is the weight used in trchoice 235–246.

### What changes with the replica or cloud index

At fixed $K>1$, positive amplitude $\epsilon_K$ and replica $n$, trmark 296–298 requires

$$
 \epsilon_K\sqrt{\log K}\sqrt{nB}
 \le D_* < 2\epsilon_K\sqrt{\log K}\sqrt{nB}.
$$

A fixed Taylor order fails the lower bound as $B$ tends to infinity. Taking the next dyadic order works for sufficiently large $B$. The label type may grow too. A fixed nontrivial alphabet of size $d$ gives $d^{nB}$ strings before including modes. Fixing a scalar family in fxstart 47–80 fixes its geometric law and its independence from the moving centre. It does not fix the size of every matrix representing that law.

For a formal interface, [Route.withShear](../SectionConjecture/LogBound/MovingGates/Route.lean) keeps the centres and arcs of a route initially on the singleton label set. It inserts the permutations on the actual labels at realization. The two [uniform price lemmas](../SectionConjecture/LogBound/FullRows/Uniform.lean) put the common bound before the varying label types and cutoffs. Finite maxima or directed upper bounds on the fixed-level offsets are taken before the cloud limit. The common slopes and the coefficients multiplying $D_*$ must retain their original bounds. Summing either over every marking would introduce a new factor.

## 2. Identifying a gate over the chosen field

Let $\phi:F\to\overline{\mathbb Q}$ be the selected coefficient embedding. Let $g$ be the prescribed invertible matrix of series over $\overline{\mathbb Q}$ and $a$ the stored matrix over $F$. Require

$$
 \operatorname{upU}(\phi)(a)=g .
$$

In the pinned [scalar restriction code](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/ScalarRestriction.lean), downU is a total inverse choice. The equation $a=\operatorname{downU}(\phi)(g)$ alone gives no range assertion. Take the one-by-one unit with constant coefficient $\sqrt 2$ and $F=\mathbb Q$. The inverse choice exists, but the constant coefficient of the image of any candidate would be rational. The displayed equation is impossible.

One sufficient route is to prove [Stored](../SectionConjecture/LogBound/FullRows/Interface.lean) for the prescribed gate, set $a$ by descent and apply Stored.upU_downU. If the raw gate has already been constructed as a product of images under upU, use multiplicativity and the left inverse directly. Budget control of the descended object alone does not imply the displayed identity.

For the moving input first substitute the actual base increments. With $s$ the substitution, $\psi_M,\psi_S$ the two renamings and $j_c$ the pumped cusp slot, the single cusp convention requires

$$
 \psi_M(s.\iota(\mathrm{none}))=j_c=\psi_S(()) .
$$

Retain the corresponding root orders, using cusp_root in the uniform price file. Take the scalar input from the constant systems of fxstart. Tensor the inputs at the same rotation before the Fourier operation. The [leaf and last gates](../SectionConjecture/LogBound/FullRows/Leaf.lean) have different roles. The nominated permutation and final scalar motions belong to the positive calculation. For the common side the extra arc motion is the identity. On the arc side the first motion acts before the second. For left actions this gives the matrix product $T_2T_1$. In the negative calculation retain the same scores, pivots and fills without those final motions. For the negative H term retain both the [finite-place continuation](Proof-MarkedFibres.md) and the [complex mean comparison](Proof-InternalTrace.md).

## 3. The window count determines the exact price weight

Set $S=K^s$. Write $x=HR_*/(\lambda S)$, $y=\vartheta R_*/(\lambda K)$ and let $N_*,m_*$ be their upward dyadic roundings. On the cloud tail both arguments exceed one. Then

$$
 P=N_*/m_*,\qquad
 \frac{H}{2\vartheta}K^{1-s}<P<\frac{2H}{\vartheta}K^{1-s}.
$$

This follows separately from $x\le N_*<2x$ and $y\le m_*<2y$. The open interval has ratio four, hence contains at most two dyadic powers. The same ultrafilter can fix all the required counts by finite intersection at a fixed scale, prescription list and replica. There is no intersection of countably many sets of full ultrafilter measure here. For fixed $s<1$ the lower bound diverges as $K$ increases.

In [Output.Family.weight](../SectionConjecture/LogBound/Output/Price.lean) the weight is $W=\#\mathrm{Rows}\,P$, as in trchoice 351. This differs from the receiver temperature factor. A constant upper bound on the number of rows does not make $W$ independent of $K$. In the budget inequality $5W\le A Z$, where $A>0$ is the allowed error, one may replace $W$ by an upper bound when choosing $Z$. See [Four.Reads](../SectionConjecture/LogBound/SignedSamples/Four.lean) and [Five.Reads](../SectionConjecture/LogBound/SignedSamples/Five.lean). But [Table.Sees](../SectionConjecture/LogBound/MarkedCatalogue/Trials.lean) tests **equality** with the registered weight. Record the weight for the actual number of windows at each index. After choosing the cloud take its constant value there, as in trwindow 203–207. The same restriction fixes the length of the list when the other multiplicities are already fixed.

## 4. What a registered threshold identifies

With $R_p=R_c=R$, a normalized threshold $q$ gives the following two different arguments.

| Consumer | Argument |
|---|---|
| Table.Sees and the probe of [Lookup](../SectionConjecture/LogBound/OperandTests/Register.lean) | $q$ |
| [Programs.direct and inverse](../SectionConjecture/LogBound/OperandTests/Programs.lean), hence the strike argument of [canonicalScore](../SectionConjecture/LogBound/FullRows/ColumnScores.lean) | $Rq$ |

The second fill is $C_2-Rq$. For $C_2=0,R=2,q=1$ it is $-2$. Passing the bare catalogue label to canonicalScore gives $-1$. This discrepancy affects an actual column before taking a limit.

Fixing a threshold rule before sampling is compatible with exact scores. For example, put $\Gamma=\mathbb Q A_p\log p$ with $A_p>0$ the common receiver weight in the temperature. Fix a cutoff $M>0$ and an error $e>0$. Choose an integer $L>M(1+M)/e$. At each $K,m$ choose

$$
 h\in\frac{\Gamma}{R}\ \cap
 \left(\frac{M}{L+1},\frac{M}{L}\right).
$$

Density gives such a step. The mesh through $Lh$ has exactly $L+1$ points and every argument in $[0,M]$ lies at distance less than $h<e/(1+M)$ above a mesh point. These raw strikes all lie in $\Gamma$. Its cardinal bound is independent of $K,m$. Requiring the *same nonzero normalized step* at two consecutive replica exponents at a fixed scale and weight would give two nonzero elements of $\Gamma$ in ratio $\sqrt2$, impossible. This restriction arises from the exact score construction. The paper's approximation in trchoice 219–228 only needs consistent shared rounding.

Use one unstruck pair for the whole mesh. Reversal swaps the two operands. Apply the raw strike to the second operand in that order. Share the block enumeration across signs and keep the actual request index. The equality for the H internal list at the receiver is over the full continued fibre. Before selecting a successful rotation, provide the registered entries for all prescriptions at the cloud indices where they are needed. At fixed data an eventual condition in $b$ suffices when the thinned indices tend to infinity. For finitely many thresholds take the maximum of their starting indices. [Table.Displays](../SectionConjecture/LogBound/MarkedCatalogue/Trials.lean) uses exactly the retained tail. A single starting index depending only on the precision would require a stronger uniformity assertion.

These tests check how the lists enter the proof. An implication from lists satisfying them still needs to construct the ranks and short registers on the very same geometric family. Neither the cardinal estimates nor equality of the arithmetic row values alone identifies that family.
