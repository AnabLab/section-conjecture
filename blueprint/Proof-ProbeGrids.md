# Can the two profiles measure the distances of the supplied thermal layer?

[All mathematical checks](ProofChecks.md) · [Extension to every rate](Proof-ProbeRate.md) · [Errata](../manuscript/ERRATA.md)

25 December 2026 · §§14, 17, 21 and 23.8 · [Measured sample](https://github.com/AnabLab/section-conjecture/issues/2118)

**Result.** On the actual thermal sequence, mark a finite square as in the paper. There is a choice of sheets for the two profiles such that the representatives from **any supplied marked layer** of sufficient radius give the required cells in both profiles. One can choose the ordinary points and reference rays before the stage ultrafilter and the finite sample. At almost every stage of each admissible ultrafilter the squares of the two readings agree exactly with the prescribed stage values, including in slots of weight zero.

This is a paper argument for the geometric part of [`Frame.Samples`](../SectionConjecture/LogBound/JointPlan/Centres.lean#L49-L75). The hypotheses on the flags, bands, reference orders and genericity are given below. The [rate argument](Proof-ProbeRate.md) is needed for the quantifier over all positive integral rates. The algebraic construction of the flags, their costs, the rank tests and the accuracy of later finite realizations are separate obligations. The argument makes a joint choice of the profiles and probes. It gives no independence theorem for arbitrary witnesses of [`OnProfile`](../SectionConjecture/LogBound/JointPlan/Centres/Profiles.lean#L95-L106).

## 1. What has to agree

The order in [§23.8](../manuscript/trsync.tex#L100-L131) is thermal data, Hodge grids, generic exponents, ordinary geometric tests, and then sufficiently late successful replica indices. All the moving blocks and constant scalar seeds use the same grid. In [`ComparisonsLeaf`](../SectionConjecture/LogBound/CatalogueLevels/MeasuredLeaf.lean#L199-L226) the distance function is fixed before the table proof and the trial tolerance. [`Observes`](../SectionConjecture/LogBound/FlagLimits/Observed.lean#L45-L51) asks for the prescribed squares at almost every stage. Equality of their final averages would leave this requirement open.

Let $L$ be the ordinary ultrafilter of the thermal sequence. Use the actual [fuel and height](../SectionConjecture/LogBound/ThermalSamples/Grid.lean#L52-L87) for the [schedule](../SectionConjecture/LogBound/Register/Labels.lean#L93-L96). Write

$$
 k_i=u_i=w_i^2,\qquad r_i=\log k_i,\qquad
 I=[1/4,3/4],\qquad T=|I|=1/2.
$$

Here $k_i$ tends to infinity. Use the physical engine $e_i$ of this fuel, with its policy and matched temperature, on the original arena. See [`Engine`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Parameters.lean#L19-L29) and the [radix](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Digit.lean#L15-L18). Use $G_i(p,q)$ for the raw states of the [supplied layer](../SectionConjecture/LogBound/GridInputs/Assembly.lean#L104-L125). Choose a fixed integer $P_0$ covering the grades and grid sites used by either list, including the lower corner for interpolation. Allow radius $N\ge P_0+1$ in the layer. Include any larger range required elsewhere before choosing $N$. This is possible for bounded flags and the fixed format of [§14](../manuscript/trperiod.tex#L1173-L1232).

Let $U$ be any stage ultrafilter with good worlds, index filter $L$ and [`PreservesZero`](../SectionConjecture/LogBound/Active/Vanishing.lean#L110-L162). A star on ordinary data denotes evaluation of their transfer at the stage index. The arithmetic height there is $k=k_i^*$.

## 2. A prescribed sheet

Choose an ordinary depth $n_i\to_L\infty$ sufficiently slowly. The [ellipse construction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/Walk.lean#L169-L180) with its [quadratic bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/QuadraticBound.lean#L29-L33) works at each fixed depth $n$ eventually, since for the fixed constant $P$ it needs

$$
 \operatorname{load}(P,n)(n+1)\le r_i^{2/5}.
$$

For instance take the longest initial segment through depth at most $i$ for which all the bounds hold. Choose a certified path $x_i$ at depth $n_i$ on this event. Values away from an $L$-large set are immaterial. Let $W_i=\operatorname{wave}(x_i)$ at **all** integer sites. The [recursion](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/Depth.lean#L29-L55) starts with the clip of $x_i(p)$ to $I$ when $p+q=1$. Below this line it takes normalized low of the two parents toward the line. Above it takes normalized high.

First use the rate $c_*$ of [`GridRefinement`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Refine/Base.lean#L21-L44). Transfer the certificate with its path and sheet. The transferred depth is huge on one $U$-large event, by `PreservesZero` applied to $1/(1+n_i)$ and transfer of the reciprocal identity. Apply [`Start`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Refine/Start.lean#L49-L88) to this certificate and follow the [remaining construction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Cells/Construction.lean#L25-L36). It gives a grid $m$ with raw sheet $W^*$ and sound representatives at all standard sites. Only finitely many good-world statements were used. Their quantifiers over sites are already in those statements.

## 3. Equality on the required square

Work first in the ordinary limiting space `FullBand` of this one thermal sequence. The weight is $1/r_i$. The two directional defects divided by $r_i$ tend to zero for representatives of the same object. See [the definition](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FullBand/Defs.lean#L78-L86), [transfer](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FullBand/Transfer.lean#L113-L123) and [the trace convention](../SectionConjecture/LogBound/GridInputs/Walk.lean#L40-L52).

### The positive marked cell

Let $b_i$ be the positive beacon `Theta.activation` of $e_i$ on the unit interval. As shown in [the physical optimum argument](Proof-ProbeRate.md#2-identifying-the-positive-beacon), its object is the unit positive object of an actual activation. The mark of $G$ at $(1,0)$ therefore agrees with the clipped beacon. This uses the slicing and clipping rules for the activation, including [seed projection](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/CuspComparison/SeedProjection.lean#L69-L93). The argument works for the negative beacon by conjugation as well. One positive cell will suffice.

The ellipse bounds a **shifted** defect. To use it, let $L_i$ and $R_i$ be respectively the upper and lower halves of $b_i$, each rebased to $I$. For $y_i=x_i(1)$ the [endpoint inequalities](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Truncate/Endpoints.lean#L143-L152) give

$$
 D(L_i,\operatorname{clip} y_i),\quad D(\operatorname{clip} y_i,R_i)
 \ \le\ 16r_i/(n_i+1)+O(1).
$$

For $y_i=b_i$ both upper bounds are $o(r_i)$ too, by the self-defect at zero and monotonicity in the shift. Thus both clips lie between the same two limiting objects.

The two ends have equal length. [Rebasing](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/StateSpace/Step/SliceRebase.lean#L126-L132) preserves length. The slices represent the half-interval activations, whose edges increase length above the marker by the width of the interval. The marker has limiting length zero by the [prefix bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/StateSpace/Step/PrefixProjectionState.lean#L123-L129) and [additivity](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FullBand/BandProducts.lean#L239-L254) in complexification. Localization and the Maxwell property pass to these slices and their rebases. The order and equality of lengths now give equality by `FullBand.eq_of_length_le`. In particular $G(1,0)=W(1,0)$.

### From the antidiagonal to the square

Put $g_j=G(j,1-j)$ and $w_j=W(j,1-j)$ for $1-N\le j\le N$. Each consecutive pair on either path meets the [sweep hypotheses](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/SweepEstimates/SweepConservation.lean#L27-L46).

* For $G$ these follow from [the core fields](../SectionConjecture/LogBound/GridInputs/Walk.lean#L54-L60).
* For $W$ use the [uniform bond](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/Offset.lean#L57-L68) and its [two slice bounds](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/Path.lean#L26-L41), the [Maxwell and orbit estimates](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/Depth.lean#L90-L159) and the [depth-zero cost](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/EdgeCost.lean#L59-L79). At each fixed $j$ the latter gives $0\le k_i H/r_i\le1/(1+n_i)$ eventually.

Apply [conservation of defect](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/SweepEstimates/LengthConservation.lean#L349-L352) at shift zero to the two pairs, in each order. It gives

$$
 D(g_j,w_j)=D(g_{j+1},w_{j+1}),\qquad
 D(w_j,g_j)=D(w_{j+1},g_{j+1}).
$$

The orbit hypotheses concern the two consecutive pairs separately. This is why a bound on the mixed pair $(g_j,w_j)$ is unnecessary. Both defects vanish at $j=1$, hence everywhere on this segment.

For $(p,q)\in[1-N,N]^2$ below the antidiagonal, $(p,q+1)$ and $(p+1,q)$ remain in the square. Above it the parents are $(p-1,q)$ and $(p,q-1)$. Apply the meet and join laws of the layer and the [normalized state laws](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FullBand/NormalizedStates.lean#L29-L59) for $W$. Induction on $|p+q-1|$ proves equality throughout that square. The extra index in $N$ covers the negative boundary of the required sites.

### At the stage

For each of the finitely many sites apply `PreservesZero` to the two real directional defects divided by $r_i$. The transferred states are viable. Use [`sound_for`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Pad/Calculus.lean#L81-L82) for the transferred $G$ state and [`Sound.gap`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Pad/Calculus.lean#L229-L231) for its two gaps to the node of $m$. Both gaps vanish, since their denominator is $T r_i$ before transfer. Antisymmetry makes $G^*(p,q)$ sound for precisely this node. This permits applying the soundness laws for linear changes of basis **after** identifying the nodes. A numerical perturbation estimate through a potentially very large diagonal would require much more.

## 4. One exponent for these representatives

Use the [selection argument for prescribed sheets](https://github.com/AnabLab/section-conjecture/blob/b93263d092623bd5df45303d4aa53a7091653234/blueprint/Proof-GridProfiles.md#5-genericity-on-a-prescribed-sequence-of-sheets) with the full ordinary $W_i$. It is important to have all sites here. The countable family of traces in [`Generic`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Cells/Generic.lean#L18-L55) reaches beyond the finite measured square.

For clarity, the argument uses the clipped directional defects from the scaled cell $(P,P)$ to the cell $(-P,-P)$, divided by $Tr_i$ and translated by $-2P$. Take their running suprema to the right, then form the sum with weights $(P+1)^{-3}$ for $P\ge0$. This bounded decreasing sum admits a finite slope bound on rational intervals straddling a suitable $s\in(1-\delta,1-\delta/2)$, avoiding the other countably many exclusions. For retained rationals $s_i\to_L s$, the positive excess over this slope bound on intervals straddling $s_i$ tends to zero. Transferring **one** excess by `PreservesZero` gives the required infinitesimal oscillation for every standard $P$ at the internal $\beta=s_i^*$. In this argument the transferred $W$ cells need only be sound for the nodes. Indeed [`Sound.scale` and `Sound.gap`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Pad/Calculus.lean#L229-L273) then give exactly the same trace formula. This covers the replacement of the raw sheet in [the rate argument](Proof-ProbeRate.md).

This fixes the exponent after the ordinary grids, before $U$. At almost every stage two rational bounds around $s$ put $\operatorname{st}\beta$ in the required open interval. Transfer an ordinary estimate $\exp(O(k_i^{s_i}))$ with the actual sequence $s_i$ in it. Replacing $\beta$ by its standard part inside the exponential would lack justification. The same physical split has to be used for the dormant error.

## 5. Carrying the ordinary flags into the grid

Assume the ordinary [displays](../SectionConjecture/LogBound/JointPlan/Centres/Frame.lean#L27-L81) have the required flag range and bounded markers, and the bands have the required margins. At each ordinary lift do the following for the appropriate common or arc register. The scalar list uses the induced flags in that register. This spells out the two-flag operation of [the pinned construction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L5503-L5525) and [§14](../manuscript/trperiod.tex#L1173-L1232).

1. For marker $m_j$ take a diagonal entry $2^{a_j}$ with $a_j$ a nearest integer to $-m_j\log_2 k_i$. Repeat the very same exponents on the copy. The bounded logarithmic error divided by $r_i$ vanishes. Thus the [trimmed levels](../SectionConjecture/LogBound/Active/Markers.lean#L41-L63) of the transferred diagonal $D$ equal the negatives of the standard parts of the markers. Use its submatrix and the actual induced flags on the scalar sublist as in [`Sublist`](../SectionConjecture/LogBound/ScalarCopy/Sublist.lean#L45-L62) and [`Full`](../SectionConjecture/LogBound/ScalarCopy/Full.lean#L50-L66).
2. Choose separate orthonormal bases of $D^{-1}F$ and $D^{-1}G$ for the active and dormant filtrations, using successive orthogonal complements. This avoids any conditioning requirement on a basis splitting both. Transfer the identities on the bounded grade interval and its extremes. All transferred degrees are standard on this interval. By [the row formula](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Availability/Measurement/Orientation.lean#L50-L93), a basis with degrees $d_j$ acts on the stack of nodes $(d_j,-P_0)$.
3. Let $A$ be the stack of bottom nodes $(-P_0,-P_0)$ and $R_F,R_G$ the two rows. Set $z_i=\exp(-k_i^{s_i})$ and form

$$
 B=(A\vee z_i R_F)\vee(R_G\wedge z_i^{-1}A),\qquad
 D(B\vee\overline B).
$$

Use normalized high and low for joins and meets of the representatives. Use the actual $G_i$ cells, ordinary wire actions, stacks and conjugation. Take the specified band **after** these actions. The [active and dormant definitions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Pad/Active.lean#L25-L27), [real interpolation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Availability/Measurement/RealInterpolation.lean#L27-L28) and [assignment](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Availability/Measurement/Assignment.lean#L77-L88) identify this with the [measurement](../SectionConjecture/LogBound/Active/Size.lean#L24-L27). The [soundness laws](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Pad/Calculus.lean#L233-L273) justify each operation on those representatives.

4. Use the [two additive label identifications](../SectionConjecture/LogBound/ScalarCopy/Internal.lean#L27-L102) and their [pulls](../SectionConjecture/LogBound/ScalarCopy/Pair.lean#L39-L44). Pullback along a bijection is pushforward along the inverse. Use the matching [dual relabeling](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Register/Relabel.lean#L91-L98) and [product](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Register/Pack.lean#L96-L97). Put the two real copies in the prescribed order, with the signed pairing on the whole band before splitting digits. This gives a representative of the [paired product](../SectionConjecture/LogBound/Shear/Product.lean#L45-L105). Two representatives of the same register object have [distance](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Register/Distance.lean#L153) $o(\sqrt{\log k})$ in the internal arena.
5. For each reference choose ordinary successive restriction charts on the actual doubled groups. Use the same charts for every lift in that index. Choose the prescribed least lifts where required for the borrow estimate in [the reference construction](../manuscript/pometric.tex#L176-L218). The successive kernel sequences give honest charts. Start with the cold anchor, use increments $Tt$, and attach the complementary cold factor at every step. In the [finite induction on cuts](../SectionConjecture/LogBound/FlagLimits/Cuts.lean#L26-L83) use these transferred charts in place of the existential choices. The induction uses honesty and the factorization of the inclusion. Its [ray](../SectionConjecture/LogBound/FlagMetric/Chain.lean#L22-L42) is thus the specified ordinary ray after transfer. This procedure needs no equality of arbitrary chart representatives.

## 6. The two coordinates

Write $x_i$ for the ordinary paired product of §5 and $R_i$ for its reference at time $t$. Before replication take the distance target

$$
 d_i=\frac{\operatorname{dist}(x_i,R_i)}{T\sqrt{\log k_i}}.
$$

Use the common product for $F,E,\Lambda,V_\nu$ and the arc product for $H$, as specified by [the readings](../manuscript/trwindow.tex#L118-L133) and [the two lists](../manuscript/trrank.tex#L426-L440). To give [`Frame.space`](../SectionConjecture/LogBound/JointPlan/Centres/Frame.lean#L48-L87) in the small universe, take the set of labels `Bool ⊕ Reference h d`. Map the two distinguished labels and the references into the product of the two scaled spaces. Extend each by a fixed base point on the unused factor and pull back the product pseudometric to the labels. Distances used by `Frame.distance` then have exactly the prescribed values.

By [scaling](../SectionConjecture/LogBound/FlagMetric/Scale.lean#L26-L35), [the profile](../SectionConjecture/LogBound/FlagLimits/Vector.lean#L31-L45), [layer sums](../SectionConjecture/LogBound/FlagLimits/Layers.lean#L75-L82), [zoom](../SectionConjecture/LogBound/FlagLimits/Zoom.lean#L53-L57) and [the two squares](../SectionConjecture/LogBound/FlagLimits/Squares.lean#L24-L28), the stage outputs in anchor and distance order are

$$
 \operatorname{st}\left(\frac{t^2\,\mathrm{speed}}{\log k}\right),\qquad
 \operatorname{st}\left(\frac{\operatorname{rd}(x,R)^2}{T^2\log k}\right).
$$

The cap and order bounds give limitedness by [the speed bound](../SectionConjecture/LogBound/FlagMetric/Speed.lean#L41-L55), [the signal estimate](../SectionConjecture/LogBound/FlagLimits/Zoom.lean#L60-L71) and the triangle inequality. The second coordinate is precisely the [stage reading of $d_i^2$](../SectionConjecture/LogBound/JointPlan/Centres/Frame.lean#L120-L129) for that slot. A vanishing normalized perturbation gives the same square by boundedness. The replica conversion of [§20](../manuscript/trmark.tex#L68-L83) occurs later.

For the first coordinate let $F_j$ be the successive subgroups in **one** real copy. The [speed recursion](../SectionConjecture/LogBound/FlagMetric/Chain.lean#L46-L55) on the doubled groups gives

$$
 \frac{t^2}{\log k_i}\sum_{j\ge1}(2j-1)\log\big((\#F_j)^2\big)
 =
 \frac{t^2}{\log w_i}\sum_{j\ge1}(2j-1)\log\#F_j.
$$

Here the order is squared inside the logarithm. This agrees with the [paired index convention](../SectionConjecture/LogBound/Register/Complex.lean#L33-L48) and [energy normalization](../SectionConjecture/LogBound/RaySizes/Signal.lean#L42-L44). Trivial padding contributes zero. Compare the actual chains with the [nominal presentation](../SectionConjecture/LogBound/JointPlan/Centres/Frame.lean#L94-L119) as follows.

* In the [coefficient block](../SectionConjecture/LogBound/DigitBlocks/Coefficients.lean#L70-L132), $x\mapsto x+(\mathrm{row}_\nu x-x_0)e_0$ sends the requested kernel to the origin kernel. The coefficient at the origin is [one](../SectionConjecture/LogBound/DigitBlocks/Rows.lean#L19-L26), so the added form vanishes on $e_0$ and the inverse subtracts the same term. Both preserve every deep subgroup. Intersections and sums with the cuts have equal orders. Taking preimages under the surjective projection preserves equality of orders by constant fibre size. This yields the [energy identity](../SectionConjecture/LogBound/JointPlan/Centres/FrameEnergy.lean#L135-L156), including the requested $V_\nu$.
* For the arc ingress use [`energy_diagram`](../SectionConjecture/LogBound/JointPlan/Centres/FrameEnergy.lean#L260-L287). Match the number of digit intervals, the band **length** and the order of the allowed subgroup to those of the common presentation. Alternatively prove the needed $H$ orders directly. A common right endpoint alone would leave these conditions open.

Finally take any good sample after $U$. Its slot count is [fixed and finite](../SectionConjecture/LogBound/Realization/Lifts.lean#L48-L53). Transfer the construction for the ordinary lift sequence of each slot, including zero-weight slots. Intersect the finitely many stage events for the slots, lists and charts. Use one common sampling for all the common tests. This gives the pointwise identifications of [`Probes`](../SectionConjecture/LogBound/MeasuredFlags/Probes.lean#L66-L86) before taking any weighted sum. The argument works for each sample separately. Finite realization errors must still be paid in the signed comparisons later in the proof.
