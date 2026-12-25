# Matching the units in the receiver construction

[All mathematical checks](ProofChecks.md) · [Errata](../manuscript/ERRATA.md)

25 December 2026 · Implementation notes on §§14, 16, 20–23

**Question.** Can the raw distances in a marked program, the normalized template lengths and the values of its arithmetic tests use the same divisor? The arithmetic below gives a consistent convention. The choice of indices here implements the manuscript conventions in the current formal interfaces. The manuscript itself uses one physical replica number throughout. The calculation does not construct the missing family of programs.

## Compute on the paired alphabet first

Use trmark 68–83 and trperiod 1161–1171. Write $K=w^2$, $w>1$, for the physical scale on a retained packet. Here $w$ is the label size parameter used by [Frame](../SectionConjecture/LogBound/JointPlan/Centres/Frame.lean). Use $m$ for the replica exponent of the test. The signal and the unit of a reading of width $T$ are

$$
 S(k,l)=2^{l/2}k\sqrt{\log k},\qquad U(k,l,T)=T S(k,l)/\sqrt2 .
$$

Write $R=S(K,m)$. At the paired exponent $l=m+3$ the physical width $1/2$ gives $U(K,l,1/2)=R$. Here the factor $\sqrt{2^l}$ accounts for the change between the manuscript and the cloud normalization in the library. The physical temperature at the top of a displacement of length $t$ is $Kt/2$. The number of paired positions at cloud index $b$ is $2^l(b+1)$.

For one real chain $D$ with trailing trivial subgroup, put $E=\sum_j(2j+1)\log |D_{j+1}|$. Every log cardinality doubles on the [paired chain](../SectionConjecture/LogBound/Register/Paired.lean). Thus the squared cost at the cold anchor is $2t^2 E/\log K=t^2 E/\log w$. This also applies to graph subgroups, since regrouping the factors is a group isomorphism. The single-real calculation in [RaySizes](../SectionConjecture/LogBound/RaySizes/Signal.lean) uses the parameters

$$
 k=w,\quad T=w/2,\quad l'=m+4.
$$

Indeed $kT=K/2$, $U(w,m+4,w/2)=R$ and

$$
 2^{m+4}(w(w/2)t)^2/(2R^2)=t^2/\log w .
$$

In this formula $T$ packages the raw displacement and divisor for the single-real calculation. The cap in the thermal construction stays at $1/2$. Using $k=K$ with a single copy at $m+3$ instead would halve the squared cost. For $w=2$, $E=\log 2$ and $t=1$, it gives $1/2$ where the presentation needs $1$.

This convention has no bearing on the upper threshold for the exceptional ordinary minors. The Markov estimate in trrank 212–218 controls them at the physical scale $K$. For a positive exponent $\gamma$, control at $K^\gamma$ alone gives no control at $w^\gamma=K^{\gamma/2}$. Check the argument to the ordinary bound in [PairAt](../SectionConjecture/LogBound/JointPlan/Centres/Pair.lean) when building its instance. At the time of writing it uses the sequence $w$. The estimate would need a separate proof at that argument or a construction using the physical scale.

## What may be relabelled

For each paired position a character on $A\times A$ is the product of its restrictions to the two axes. Use the signed pairing of [M] 2192–2200 on the entire band. In unsigned coordinates this incorporates negation in the imaginary character **before** taking digit intervals. Negating the digits of two separate intervals misses carries. For instance, in four binary digits split into groups of two, negating $1$ gives $1111$ in the full band and $0011$ by separate negation.

Reindex the character strings by the paired positions times a two-element set. For the actual arithmetic changes $g\times g$ this takes inverse pullback to the same inverse pullback at every new position. Restriction to $V\times V$ becomes restriction to $V$ at each position. Both facts follow by multiplying the two restricted characters. They intertwine the maps on the whole alphabet and on each quotient, including the graph conditions. They justify transporting the label permutations and the corresponding restriction tests. They give no factorization of a geometric state. For example the line spanned by $(1,i)$ in $\mathbb C^2$ has trivial intersection with both real coordinate slices.

Conjugate each label permutation of a sum of mode matrices times permutations by that **one** identification. The same summand acts on all positions. Retain the mode coefficients, loop sectors and one Taylor register per step. A tensor product of two independently summed operators would also contain all the off-diagonal pairs of summands. Replicating a growing mode at every string position could even make log dimension grow as $(b+1)\log(b+1)$. At fixed $K,m$ a bounded product of mode dimensions polynomial in $b+1$ contributes only $O(\log(b+1))$. The actual frame preparation must realize the joint state at the chosen replica as in [M] 7711–7784.

## Complex windows and accuracy

In a chart whose panel divides by the chart parameter over $\sqrt2$, choose that parameter to be $S(K,m+3)/2=\sqrt2R$. Then the panel and the arithmetic readings both divide by $R$. A bound stated in the native unit $S(K,m+3)/\sqrt2=2R$ costs a factor of two in distance, four in squared distance. Request half the distance error and double the strip constant when expressing the same physical strip using half the chart parameter. If window counts use the products of that parameter with $H,\vartheta$, double both constants. Their ratio and both products stay fixed. Check the lower bound on $H$ and upper bound on $\vartheta$ with this slack before selecting the mesh. A constructor pinning the chart parameter to the whole signal needs an explicit rescaling of its estimates.

Here is an error allocation for correcting the measured lengths. First bound the root mean square of the original normalized distances by $B$ using the cap bound and the finite list of ray speeds at the fixed time. With the prescribed tolerance $\delta>0$, let $\sigma_0=\delta/100$, $\rho=\sigma_0/2$ and $e=\min(1,\rho^2/(1+2B))$. Reserve $e/4$ each for finite realization, window comparison, scalar calibration and final measurement. If the original and approximating lengths are $D,D'$, then

$$
 \mathbb E |D'^2-D^2| \le
 \|D'-D\|_2(\|D'-D\|_2+2\|D\|_2)
 \le e(e+2B)\le\rho^2 .
$$

The correction with squared displacement bounded by the change of squared length therefore costs at most $\rho$ in root mean square. Reserve the other $\rho$ for the programmed approximation. This needs the same weights and the same selected rotation for the comparisons. The cap and ray bound has to precede the accuracy choices. A bound inferred from the final successful sample alone would come too late.

## Two distinct square conditions

The identity $K=w^2$ concerns the packet. In addition, to make the scores exact take a retained **cloud** index $b$ with $b+1$ square. The temperature is $A/\sqrt{b+1}$ for the common positive receiver weight $A$. On the grid $s\in\mathbb Q A\log p$, the quotient by the temperature belongs to $\mathbb Q\log p$, so its exponential is a norm in $\mathbb C_p$. For a nonzero grid score this fails off the squares. Even the increasing sequence $b=n^2$ misses the required set for all $n\ge1$. The selection needs to keep the correct set throughout. See the theorem retained_isSquare in TorusLevels/Squares and [scored_frost_square](../SectionConjecture/LogBound/PriceRows/Scores.lean).

Choose the normalized mesh steps per replica exponent in $(\mathbb Q A\log p)/R$, a dense subgroup. The rational chord fractions, shifts and floors then preserve the grid in raw units. Use the same unstruck operands for all strikes and both orders. The strike at $q$ subtracts $Rq$ from the second operand and its fill. With fixed floors and $R>0$, equality of the second fill scores at two strikes forces equality of the strikes. A list of extra labels on a single unchanged test cannot implement the mesh. Prescribe the actual tests before selection. At a frozen point with the same local price and temperature, two choices of scalars with exact scores give the same volume by the zero-tolerance case of Test.vol_recolor.

For a variable shared by several rows, take a common order $E$ divisible by all products of root order $e_i$ and wind $d_i$. At common rounded depth $W$ take $|X|=\exp(-W/E)$. If $|x_i|=\exp(-W/e_i)$, take a unit $\xi_i$ with $\xi_i^{d_i}=X^{E/e_i}/x_i$. Then

$$
 x_i(\xi_i U^{E/(e_i d_i)})^{d_i}=(XU)^{E/e_i}.
$$

This is the [throughPoint construction](../SectionConjecture/LogBound/FullRows/HubRoot.lean). The slots of the shared variables must refer to the same common coordinates. The receiver units are chosen once for that entire list. The positive arc bound has its own deeper specialization, as in the [row estimates](Proof-RowEstimates.md).

## What remains to instantiate

A [sampled operator](../SectionConjecture/LogBound/FullRows/Leaf.lean) renames variables and takes a tensor product. Its moving input already needs the [substitution](../SectionConjecture/LogBound/MovingGates/Substituted.lean) for the relevant centre, including the displacement and, on the arc, the time and errors. The scalar input needs the fixed cusp construction in fxstart 1–80, with the specified arithmetic frames and Tate identification. Specializing a moving chart at zero alone proves none of these properties. The scalar transports after preparation belong to the final gates. To apply the reading identities one must also identify the actual lifts and their multiplicities, the common field, actions and root choices with the prescribed family. The scale and score calculations above do not by themselves supply these data.
