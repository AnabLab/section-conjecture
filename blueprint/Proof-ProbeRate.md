# Why the measured thermal grid works for every positive integral rate

[All mathematical checks](ProofChecks.md) · [Ordinary probes and the marked layer](Proof-ProbeGrids.md)

25 December 2026 · §§14 and 17 · [Measured sample](https://github.com/AnabLab/section-conjecture/issues/2118)

**Question.** [`Tables`](../SectionConjecture/LogBound/JointPlan/Tables.lean#L69-L75) and [`Frame.Samples`](../SectionConjecture/LogBound/JointPlan/Centres.lean#L63-L75) quantify over every integer $c\ge1$. The [pinned construction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Refine/Base.lean#L21-L44) provides a particular rate $c_*$. Taking a smaller rate strengthens the [speed bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Cells/Parameters.lean#L53-L64) and extends the range of the [small-action assertion](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Cells/System.lean#L37-L53). Merely taking some sheet from `Equipped c` would lose the connection with the measured representatives.

**Result on paper.** Write $W_i$ for the ordinary certified sheet of [the probe construction](Proof-ProbeGrids.md#2-a-prescribed-sheet). There is another ordinary sheet $W'_i$ on the same arenas, fixed before any choice of stage ultrafilter. For each admissible $U$ and $c\ge1$, on a $U$-large set there is a system $m$ at the **original** $k=k_i^*$ and rate $c$ with

$$
 m.W=(W')^*,\qquad
 \forall j\in\mathbb Z^2,\quad m.\mathrm{Sound}(W^*(j),m.\mathrm{node}(j)).
$$

One can keep the pad and all node objects of the original system. The new representatives serve to prove the two rate bounds. The original ones still read the ordinary traces, points and distances. This is an additional argument for the formalization. It does not require that all possible systems at this rate give the same measurements.

## 1. A second scale for the phase meter

Work throughout with the physical height $k_i=w_i^2$, $r_i=\log k_i$, the cap $[1/4,3/4]$ and one batch of weight $1/r_i$. Let $m_i$ be the physical phase meter [`GateCosts.glass`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Theta/Activation.lean#L29-L37). The choice of constants matters.

1. Take the [visibility bond](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/CuspComparison/VisibilityBounds.lean#L24-L82) for the unit interval and positive complex heated seeds. It is uniform in the arena, meter and height $h\ge1$.
2. Let $g$ dominate this bond and the [central pole budget](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/SweepEstimates/LengthBounds.lean#L80-L84) at $-1/2$. Use the clamp parameter $D=\operatorname{girth}(g)$ and $J=\operatorname{load}(D)=|D-\operatorname{mirror}(D)|+400$ of [the sweep](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/SweepEstimates/SweepEndpoints.lean#L48-L53) and [the shear estimate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/SweepEstimates/ClampedSpeeds.lean#L46).
3. Fix $C>2\max(J,50)$, independently of the rank, rate and ultrafilter. Put

$$
 \lambda_i=\max(C^{-1},k_i^{-1}),\qquad
 h_i=k_i\lambda_i=\max(1,k_i/C),\qquad
 m'_i.\mathrm{fee}(u,x,p)=m_i.\mathrm{fee}(u,x,\lambda_i p).
$$

In particular $1/C\le\lambda_i\le1$ and $h_i=k_i/C$ eventually. The fuel, temperature, anchors and physical metric are unchanged.

### Verification of the auxiliary measurements

The new fees obey the [meter laws](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/CuspComparison/Measurements.lean#L25-L137) at heights $h_i$, with one common toll.

* Substitute the scaled phases in the nonnegativity, zero, sign, sum, Lipschitz, chord, centre, relabeling, product, enlargement and refolding laws. Multiplication by the scalar distributes over the phase sums in all of them.
* Periodicity uses $k_i\lambda_i=h_i$. In `transfer` the identity is $\lambda_i\operatorname{cycl}(h_i,j)=\operatorname{cycl}(k_i,j)$. The displacement bound retains its original factor two.
* In `read_hot` and `read_ghost` refinement is preserved and the gauge is multiplied by $\lambda_i\le1$. The hypothesis in `lower` still holds with the original bound. For `tame` use the original modulus and multiply the first function in the tone by $\lambda_i$. In `hol` use the scaled analytic family.
* The `tiny` field needs proof at a larger radius than the original abstract meter law gives. For its argument $d\ge1$ use [`Paths.tiny`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/GateCosts/Paths.lean#L224-L239) with $R=d$, $b=1/C$, $B=\max(d,1)$ and $a=b$. The [path theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/GateCosts/PathsStep.lean#L12-L14) permits every $b>0$. In the [coefficient proof](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/GateCosts/MeterPrices.lean#L111-L123) repeat the application using these parameters in place of $b=1$. For the first argument of the tone this works because

$$
 \|\lambda_i z(x)\|\le\exp(-h_i)\le\exp(-b k_i).
$$

The second argument is the given even list of norm at most $d$. Use the same stage-zero chair, cold register and `tilt_same` as in that proof. The returned constants $r_d,C_d$ give toll $C_d\exp(-r_d b)$ independent of $i$. Dependence on $C$ is harmless because the visibility bond was fixed first.

This gives `AsymptoticMeasurements` for $h,m'$ on the original arenas. The only auxiliary input used later is the corresponding activation and its localization at $h$.

## 2. Identifying the positive beacon

Let $a$ be an [actual activation](../SectionConjecture/LogBound/SeedGrid/Seeds.lean#L43-L58) and $b_i=\mathrm{Theta.activation}(e_i)$. Let $\tilde b_i$ be the positive complex Maxwell activation on the unit interval for $h_i,m'_i$ obtained by [`Beacons.soak`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/CuspComparison/UniformSeeds.lean#L17-L38) and `Glow.holds.applies` as in [`SeedGrid.plus`](../SectionConjecture/LogBound/SeedGrid/Phase.lean#L41-L49). All order computations use [the physical trace](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FullBand/DigitIndices.lean#L98-L100). We do not need a trace identity at $h$.

Both $b$ and $\tilde b$ have the physical optimum at $k,m$. Here are the details.

1. For $b$ use the public [intensity estimates](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Theta/Activation.lean#L50-L89). For $\tilde b$ use brightness at $h$. Both are localized Maxwell families with the high tail at zero. In particular

$$
 \operatorname{length}(\tilde b_i)\le\log h_i+O(1)\le r_i+O(1),\qquad
 \operatorname{dist}(\tilde b_i,\mathrm{step}_0)
 \le\sqrt{\log h_i}+O(1)\le\sqrt{r_i}+O(1).
$$

The direct physical bounds hold for $b$. For a fixed list bound $d$, apply [quietness](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/CuspComparison/UniformOptima.lean#L55-L65) for $\tilde b$ with bound $C\max(d,0)$. If $w$ is even and bounded by $d$, then $w/\lambda_i$ is even with this larger bound, and

$$
 m'_i.\mathrm{fee}(u,y,\operatorname{tone}(z,w/\lambda_i))
 =m_i.\mathrm{fee}(u,y,\operatorname{tone}(z,w)).
$$

This proves quietness for the physical meter, in the original order of eventual quantifiers in the radial filter. For $b$ physical quietness is already part of the intensity estimate.

2. Apply [`Season.pull outer` and `Season.quiet`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/CuspComparison/ShiftBounds.lean#L128-L148) with the physical measurements. This gives the radial test for each family. Apply [`optimum_rho`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/CuspComparison/Optimality.lean#L67-L75) with the physical complex round and the distance bound. This route uses the public consequences of the theta choice and does not need access to the private proof of how it was seeded.
3. The [step marker](../SectionConjecture/LogBound/SeedGrid/Marker.lean#L30-L98) and [chord argument](../SectionConjecture/LogBound/SeedGrid/Chord.lean#L29-L68) give a saturated edge for each family over the same marker as [the actual unit activation](../SectionConjecture/LogBound/SeedGrid/Edges.lean#L40-L47). The inputs are the high tail, the physical distance bound and the length upper bound. Compare each family with $a$ by `optimum_iff` and `Round.Wins.near` as in [the physical complex comparison](../SectionConjecture/LogBound/SeedGrid/Phase.lean#L69-L76). Then [`square` and `unique`](../SectionConjecture/LogBound/SeedGrid/Order.lean#L35-L82) give

$$
 b.\mathrm{obj}=\tilde b.\mathrm{obj}=a.P(\mathrm{unit}).
$$

Zero macroscopic square alone would be insufficient. The common marker and the saturated edges convert shifted inequalities to order in both directions.

Use [an oven](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/SweepEstimates/StopParameters.lean#L32-L57) with log scale $h$ and clamp $D$. The auxiliary activation and central pole lie in the required corral. Thus [`brackets`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/SweepEstimates/LengthBounds.lean#L95-L136) applies to $\tilde b$. This assertion about order passes to $b$ by the equality just proved. The same source's `repeatable.fixed` gives

$$
 b_i^\flat=\operatorname{clamp}(h_i,D,b_i),\qquad
 b^\flat.\mathrm{obj}=b.\mathrm{obj}.
$$

In particular we have avoided assuming a pointwise localization estimate for the old beacon at the new scale.

## 3. Replace the raw path

For the certified paths $x_i$ at depths $n_i\to_L\infty$ put

$$
 x'_i(j)=\operatorname{clamp}(h_i,D,x_i(j)),\qquad
 W'_i=\operatorname{wave}(x'_i).
$$

Use the [same clip and recursion](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/Depth.lean#L29-L55) at the physical cap. We will prove the individual estimates needed for this sheet. The original `Ellipse` certificate includes a specific clamp in `Ready` and cannot simply be reused on $x'$.

At $j=1$ the [original endpoint bounds](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/Walk.lean#L169-L174) for the two shifted defects against $b_i$ are $16r_i/(n_i+1)$. Apply [`Gate.defect`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/SweepEstimates/Clamping.lean#L66-L79) with shift $1/4$. Both corresponding defects between $x'_i(1)$ and $b_i^\flat$ are at most $16r_i/(n_i+1)+2$. Thus the [endpoint test](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Truncate/Endpoints.lean#L143-L152) puts the clipped $x'_i(1)$ between the two rebased halves of $b^\flat$. By [slicing and rebasing](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FullBand/Core.lean#L272-L291) and §2 these are the halves of the actual unit activation. They have equal length by [the argument for the original endpoints](Proof-ProbeGrids.md#the-positive-marked-cell). Hence the two sheets have the same object at $(1,0)$.

For $|j|\le n_i$ the old consecutive pair is an arc. By [the clamp estimate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/SweepEstimates/ClampedSpeeds.lean#L209-L219),

$$
 k_i H(x'_i(j),x'_i(j+1))
 \le r_i/(n_i+1)+5000 k_i/h_i
 \le r_i/(n_i+1)+5000 C.
$$

The clamped Maxwell endpoints have a joint orbit bound. [Two slices](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/EdgeCost.lean#L26-L38) preserve this bound on $H$ and give [uniform localization](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/Path.lean#L26-L41) using [amplification](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/SweepEstimates/BarycentricAverages.lean#L196) from $h_i$ to $k_i$. At fixed $j$ the normalized cost is at most $1/(n_i+1)+5000C/r_i$, tending to zero. The old and new consecutive pairs are therefore both sweepable at $k_i$.

Apply [the two-path comparison](../SectionConjecture/LogBound/GridInputs/PathSweep.lean#L109-L118) at shift zero in both orders. As in [the finite square](Proof-ProbeGrids.md#from-the-antidiagonal-to-the-square), both directional defects vanish along the antidiagonal. Here we have two paths on all integers. The normalized recursions give equality of the two objects at **every fixed** $(p,q)\in\mathbb Z^2$. No assertion uniform in a growing site is needed for this equality.

## 4. Bounds uniform in the site variables

The following ordinary bounds hold simultaneously for all sites satisfying their stated conditions, eventually in $i$. They give the fields of the new [`GridFrame`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Cells/Parameters.lean#L53-L64). The distinction between these bounds and the limiting equality of §3 matters at transfer.

**Dilation and stacks.** Localization and the Maxwell condition persist under the clip and the two normalized operations. Every cell has dilation bound $50$ by `local_dial` at width $1/2$. Every ordered pair on the clamped unit path has [shear bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/SweepEstimates/ClampedSpeeds.lean#L133-L144) $\exp(Jh_i)$. Two uses of `shear_slice` preserve that bound on the clipped baseline. The [successive rounds](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/Depth.lean#L56-L120) of normalized low and high cost a factor $16$ per depth by `Speed.atA.finite`. For $m$ cells of depths at most $d$ the stack therefore has orbit bound

$$
 m^2\,16^d\exp(k_i/2).
$$

Indeed $Jh_i\le k_i/2$ and $50\le\exp(k_i/2)$ eventually. Use `Speed.atA.family_of` on these pair and dilation bounds as in [the family estimate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/Depth.lean#L122-L159). This step keeps the rank factor outside the exponential.

**Diagonal energy.** Put $d=|p+q-1|$. For $|p|+d\le n_i$,

$$
 0\le k_i H(W'_i(p,q),W'_i(p+1,q-1))
 \le 2^d\big(r_i/(n_i+1)+5000 C\big).
$$

At depth zero this is §3. At positive depth compare the two pairs of parents and discard the nonnegative complementary output in `Laws.atA.compare`. Each comparison is at depth $d-1$ with first coordinate changed by at most one. This gives the factor $2^d$ by [induction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/EdgeCost.lean#L40-L79).

**The two $X$ bounds.** For the rightward step, assume the diagonal energies $H$ based at $(p,q+1),(p,q),(p-1,q+1)$ are at most one. Below the antidiagonal expand the lower tile using normalized low and apply `lo_XY`. On or above it expand the upper tile using normalized high and apply `hi_XY`. The [diamond inequalities](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/EdgeCost.lean#L98-L124) and the dilation bound give $0\le X\le1000(1+50^2)$.

For $(p,q)\le(u,v)$ with $u+v\le1$, set $s=u+v-p-q$. The shear from $(u,v)$ to $(p,q)$ is at most $100\cdot 2^s$. At $s=0$ use twice the dilation bound. Otherwise some parent of $(p,q)$ is still below $(u,v)$ and `shear_in` for normalized low costs a factor two. The [resulting bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Scale/EdgeCost.lean#L126-L152) is $X\le 2(100\cdot2^s)^2$.

## 5. Transfer at every standard rank and site

In [the original construction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Cells/Construction.lean#L25-L36) retain the actual base $B_0$ from `launch` with $B_0.W=W^*$ and its proof $g_0$ of `Subgrid`. Taking only the existential conclusion of `finale` would discard the witnesses used below.

For $j=(p,q)$ put, with real values of the defects,

$$
 E_i(j)=\frac{D(W_i(j),W'_i(j))_{\mathbb R}+D(W'_i(j),W_i(j))_{\mathbb R}}{r_i},
 \qquad
 F_i=\sup_{(p,q)\in\mathbb Z^2}\frac{\min(1,E_i(p,q))}{1+|p|+|q|}.
$$

By §3 and [the trace conversion](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FullBand/Transfer.lean#L103-L123), $E_i(j)\to_L0$ for each fixed site. Outside a fixed large square the terms in the supremum are uniformly small. Inside it there are finitely many. Consequently $F_i\to_L0$. Apply `PreservesZero` to this **one** sequence and transfer the bounding inequality with integer variables. Specializing to their standard casts proves that $E^*(j)$ is infinitesimal at every standard site on the same stage event. The defects are finite on the viable states in question.

Choose an object represented by $(W')^*(j)$ in the old pad. Both gaps to $B_0.\mathrm{node}(j)$ vanish by [`Sound.gap`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Pad/Calculus.lean#L229-L231). Their normalization divides by the fixed width in addition to $r_i$. Hence the new cell represents the old node by antisymmetry. Keep the old pad calculus and node function, replacing the sheet by $(W')^*$.

Transfer §4 with variables for sites, depths and finite lists. The original transferred $n$ is huge. For every standard depth $d$ the normalized diagonal cost is bounded by

$$
 2^d\left(\frac1{n+1}+\frac{5000 C}{\log k}\right),
$$

which is infinitesimal. Use an integer upper bound on $5000C$ if needed for the transfer. The raw $H$ is then at most one since $\log k\le k$. This supplies the three neighboring hypotheses for the rightward $X$ bound. The other $X$ and dilation bounds transfer directly. See [the depth and cast arguments](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Refine/Threshold.lean#L21-L116).

For a stack with externally finite indexing type, take the maximum of the finitely many depths of its standard chosen sites. Apply the [internal cover argument](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Refine/Start.lean#L26-L47) to the finite-list inequality. Its cardinal $m$ is standard, so

$$
 m^2\,16^d \exp(k/2)\le\exp(k)\le\exp(ck).
$$

All rank and depth dependence is in a limited factor. Using a single variable-rank transfer avoids intersecting countably many events in $U$.

## 6. Small actions on the same nodes

The node meet and join, height, conjugation, focus and three active-length laws of [`finale`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Refine/Overlap.lean#L57-L74) use $g_0$, the pad and the original $k$. Keep them unchanged. For the marker use [the endpoint lemma](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Refine/Endpoint.lean#L38-L55) with the new sound representative at $(0,0)$ and $g_0$'s identification of that node.

The old `Mute` is specialized to $c_*$. To verify `exp_small` at $c$, take sites $i,j$ and $0<\|z\|\le\exp(-(c+2)k)$. Form the **ordered** pair $(j,i)$ on the new representatives. Its orbit bound is $\exp(ck)$ by the new frame speed on the [Boolean stack](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Refine/Pair.lean#L34-L46). Thus `pair_shear` gives

$$
 \operatorname{dist}(\operatorname{picture}(j,i,z),\operatorname{couple}(j,i))
 \le \exp(ck)\|z\|\le\exp(-2k)\le1.
$$

Dividing by $\sqrt{\log k}$ gives `Near`. Choose a standard square containing $i,j$ and a bounded band covering its focus margin $24P$ for radius $P$. Resolve the two bounding Boolean stacks by focus and monotonicity. Both canvases lie between them by `canvas_box`, since $\|z\|$ is limited. [`rep`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Refine/Coloring.lean#L64-L66) accepts arbitrary sound representatives. Apply it to the new pair. Then `eq_of_near` identifies the canvases, and `play_stack_le` at `false true` gives

$$
 \operatorname{scale}(z,B_0.\mathrm{node}(i))\le B_0.\mathrm{node}(j).
$$

This is the [last part of the small-action argument](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Refine/Error.lean#L31-L57). It proves the remaining system field.

The raw sheet has changed only for these estimates. The old sheet is still sound at every standard site. In particular [the trace and representative calculations](Proof-ProbeGrids.md#4-one-exponent-for-these-representatives) still use the pulse $\exp(-k^\beta)$, the physical logarithm $\log k$ and the original cap. There is no rescaling of the measured registers or of the reference rays.
