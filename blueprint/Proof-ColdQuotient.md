# A cleared isogeny and the measured moving lattice

The [opening of the comparison](../manuscript/trmark.tex#L7-L63) identifies sizes on central subquotients. It also instructs us to retain the original wires of $Z_0$ in measurements made before the central maps. The distinction matters for the five distances. Here are a check of that instruction and an optional presentation compatible with the ordinary raw columns of [`Presentation`](https://github.com/AnabLab/section-conjecture/blob/c2a564d29a1f088c4d1c8af2fe1d925409413ad7/SectionConjecture/LogBound/JointPlan/Centres/Source.lean#L30-L50).

## The calculation with the original wires

Let $u:A_0\to A_2$ be the cleared integral map between two lattices of equal rank, reduced on a common band of $b$ bits. Work first on wires. Use a cold factor on $A_2$ and the quotient

$$
q:A_0\oplus A_2\longrightarrow A_2,\qquad q(x,y)=ux+y .
$$

For every $H\le A_2$, $q^{-1}H=i(A_0)\oplus s(H)$ with $i(x)=(x,-ux)$ and $s(y)=(0,y)$. This remains true with additional unchanged registers, using $q\oplus 1$. Thus preimages preserve intersections and sums, including when the determinant of $u$ is even. Without the extra variable the assertion on sums can fail. For example, over $\mathbb Z/4$ take $u=\operatorname{diag}(2,1)$ and the lines spanned by $(1,0)$ and $(1,1)$. Their sum is everything, but every element of the sum of their two preimages has even second coordinate.

There are two kernels here. The order of $\ker u$ is bounded by the absolute determinant, squared for the two real copies. [M, loss of size](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L2145-L2177) gives $|u_!X|=|X|$ in the limiting calculus. The kernel of $q$ has order $\#A_0$ and can be large. Its **size** is zero in that calculus, since the product with a cold target has size $|X|$ and the quotient has size $|u_!X|$. This uses [additivity of residues](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L2087-L2099).

At a restriction no variable is forgotten. At a quotient with kernel $K'$ the size of the full preimage of a condition is the desired size plus $m(K')$, by the same additivity on the preimage. The rule iterates by transitivity of residues. For the other kernels use the induced flag ranks on the fixed open with simultaneous frames, as in [the rank table](Proof-RankTable.md). Choose a common bit order on the columns mixed by the maps. Saturated sublattices followed by free quotients then reduce exactly. The [final diagonal](../manuscript/trperiod.tex#L1253-L1295) is a graph on equal coordinates, with the larger marker on the restriction. In a dormant frame the off-diagonal degree $j$ factor is $K^{m_0+j-m_j}=K^{-199j}$. The active frame uses the Taylor lifts of $P$ and the remaining centered columns of $D$. The constant contribution from the further quotient is $|O_D|=|D_S|-wR\dim D$.

Use the actual preimages in the references on the raw group. There is **no inference about the distance to a reference from the equality of kernel sizes alone**. The [finite-time comparison](../manuscript/pometric.tex#L14-L45) runs on that raw group and produces inequalities of sizes at infinity. A cleared quotient in the central diagram retains its cold factor there. The following alternative is useful if the chosen raw group has no column for that factor.

## Preparing the whole sum on a commensurable lattice

Start with the direct sum $W$ immediately before specialization, repeating a summand if the diagram calls for separate copies. At the centre write the rational construction as $L\subset W$ and $f:L\twoheadrightarrow V=P\oplus D_M$. For a quotient by $K$ followed by a restriction to $H$, pulling back $H$ before quotienting gives the same induced filtration by the identity

$$
q(F^jL\cap q^{-1}H)=q(F^jL)\cap H .
$$

Rational weight strictness $f(L\cap W_i)=V_i$ comes from the [compatible systems and their subquotients](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L3365-L3406) in [the relative construction](../manuscript/trperiod.tex#L1121-L1156). We use these weights before changing the markers of the separate scalar copy. No strictness for arbitrary generated active flags is assumed.

Here is the integral argument, including simultaneous cuts. Take the old lattice $\Lambda$ and the prescribed output lattice $\Delta$ with its weight-adapted columns. Choose a positive integer $a$ clearing denominators so $U=a\Lambda\cap L$ maps into $\Delta$. Take $m$ divisible by the exponents of all the finite groups $(\Delta\cap V_i)/f(U\cap W_i)$, including the full cut. Set

$$
U'=m^{-1}U\cap f^{-1}\Delta,\qquad \Lambda_1=a\Lambda+U'.
$$

Then $\Lambda_1\cap L=U'$ since $U\subset U'$. Lift $m v$ in $U\cap W_i$ and divide by $m$ to see $f(U'\cap W_i)=\Delta\cap V_i$. For $\pi:W\to W/L$, set $C=\pi\Lambda_1$ and take $n$ divisible by the exponents of all $(C\cap\pi W_i)/\pi(\Lambda_1\cap W_i)$. Put

$$
\Lambda_2=\Lambda_1\cap\pi^{-1}(nC)=U'+n\Lambda_1 .
$$

Then $\Lambda_2\cap L=U'$ and $\pi(\Lambda_2\cap W_i)=n(C\cap\pi W_i)$. In one direction divide the projected vector by $n$ in $\pi W_i$. Conversely the required lift already exists in $\Lambda_1\cap W_i$ and its image puts it in $\Lambda_2$.

Take a basis of $U'\cap\ker f$ adapted to the nested saturated cuts. Lift each prescribed basis element of $\Delta$ and each vector of an adapted basis of $nC$ at its first cut. Successive projection and subtraction give a basis at every cut. The central coordinates are now $(z,p,d,e)$, the restriction has $e=0$, and the map is $(z,p,d,0)\mapsto(p,d)$. On adding the scalar copy the graph condition is represented by $((z,p,d,0),d)$. The [polynomial coefficient convention](https://github.com/AnabLab/section-conjecture/blob/849b26637621d3ebd09db04be0963cabdad8e695/blueprint/Proof-PolynomialCoordinates.md) must be applied when converting these columns into finite actions.

Use fixed integers $a,m,n$ for the finitely many diagrams and cuts. A compatible transport preserves the old lattice and the diagram including $\Delta$, so it transports the lattices just constructed. The chosen sections need not commute with it. A change of internal coordinates must carry all the stored maps along. An arbitrary automorphism of the old finite module alone might move the new sublattice.

## When and how to change the lattice

We have $na\Lambda\subset\Lambda_2\subset(a/m)\Lambda$. Take $u=na\,\mathrm{id}:\Lambda\to\Lambda_2$ and $v=(m/a)\,\mathrm{id}:\Lambda_2\to\Lambda$. Their composites are multiplication by $mn$. On completing at two let $t=v_2(mn)$ and $I=v\Lambda_2$, so $2^t\Lambda\subset I\subset\Lambda$. The image $I_b$ of $I$ in $\Lambda/2^{b+t}\Lambda$ has

$$
 I_b/2^b I_b=I/2^b I\simeq\Lambda_2/2^b\Lambda_2
$$

canonically, since $2^{b+t}\Lambda\subset 2^bI$. The reduction of $u$ is multiplication by $mn$ into this subquotient. This takes $t$ extra bits and works even for even index. The [simultaneous spread](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L4880-L4899) and [arithmetic frames](../manuscript/trmark.tex#L188-L267) allow this fixed overhead. The arc change to the zero-logarithm path at the odd-order torsion point has odd denominators by [the relative path calculation](../manuscript/trperiod.tex#L1077-L1095). It preserves the completed lattice. At infinity one can clear these denominators and apply the same argument also to the clearing scalar on the target. Its action on each binary level is invertible, so cancelling it compares the intended odd change with vanishing distance.

Apply $u$ on the **whole sum on the Laurent circle**, after earlier residues and before taking the specializing disk, by [M, 4938–4962](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L4938-L4962). It carries the weights and both flags isomorphically since it is a common scalar. The [pushforward argument](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L2400-L2413) gives an arrow and equality of sizes on the large band, hence equality of the assigned objects in the limiting order. The same holds on smaller bands because the nonnegative size differences sum to zero. At the representative level this gives vanishing normalized distance, with no estimate of its rate from the size calculation. Construct the disk on $\Lambda_2$ directly. Only at the centre impose $L$, the quotient by the kernel and the coefficient diagonal. This order requires no extension of those central maps across the disk. The auxiliary cold wire used to change the lattice has already been consumed.

## How the finite instruction acts on labels

In [the whole-word pairing](Proof-MarkedDigits.md) write $u^*$ for pullback on characters. The additive chart on the product is

$$
(\alpha,\beta)\mapsto(\gamma,\beta)=(\alpha-u^*\beta,\beta),
\qquad
(\gamma,\beta)\mapsto(\gamma+u^*\beta,\beta).
$$

Restriction to $i(A_0)$ is the first coordinate. Its kernel is the image of $q^*\beta=(u^*\beta,\beta)$. Thus the wire quotient is a **label kernel**, the [`gradeK` operation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/DigitWindows/PositivePrimitives.lean#L201-L230). The chart intertwines both coordinate changes whenever $r_2u=u'r_0$, by pulling back through the inverse maps. This is a whole-word identity, including the sign in the pairing. There is no assertion that a split-digit chart commutes with arbitrary linear changes.

For example, suppose the initial pattern has legs $Z\xleftarrow{j}C\xrightarrow{h}\widehat A_0$, with $j$ injective and $h$ onto. With the added cold factor the composite has middle group

$$
E=\{(c,\beta)\in C\times\widehat A_2\mid h(c)=u^*\beta\}
$$

and legs $(c,\beta)\mapsto(j(c),\beta)$ and $(c,\beta)\mapsto\beta$. The first is injective and the second surjective. These are the [composite pattern](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/DigitWindows/PatternOps.lean#L108-L211) on the enlarged source. Use the same finite pattern, cyclic data and ancillas in both matched arithmetic calculations. The [comparison with successive residues](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L4987-L4995) in the limiting calculus does not replace a finite evaluation at the receiver.

The extra factor is a single cold source of rank at most twice the original lattice rank $d$ and log cardinality $2db\log 2=O(\log K)$. Enlarge the [source bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/DiagramBounds/Diagram.lean#L48-L58) before choosing the recipe and use the [anchor seat](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/DiagramBounds/LayoutAssignment.lean#L47-L75). Its translated top is uniform, so a self-shear on two such anchors fixes their product. The [seed recovery bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/DiagramBounds/PackedSeeds.lean#L66-L84) pays no new error for this anchor. The [finite approximation of a residue](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L6916-L6976) still uses ancillary factors and interpolations at the chosen accuracy. The old cold anchor has one translated top. Giving it a fresh index-zero split step at a nonzero marker would require another argument.

These calculations justify the change of presentation within the cited preparation results. They do not construct the full family of measured comparisons.
