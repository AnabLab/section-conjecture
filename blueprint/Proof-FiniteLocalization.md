# How much global cohomology survives at one place?

[Proof checks](ProofChecks.md) · [The whole tower argument](Proof-GlobalTower.md) · [Specialization from the completed group ring](Proof-CohomologySpecialization.md)

25 December 2026 · §5 · [splitglobal 287–381](../manuscript/splitglobal.tex#L287-L381)

**Conclusion.** The localization bound in §5 follows from finite Poitou–Tate duality. One can count at a single base-field completion, keep the regular permutation module, and let the coefficient exponent grow while the cover stays fixed. The only bounded loss in passing from finite to integral global classes needed for this count is controlled by the torsion in one fixed second cohomology group. The argument below also checks the integral-to-rational assertion as written.

## 1. Two levels with different roles

Take $p$ odd, a finite $S$ containing all places above $p$, all infinite places and all ramification of the data, and $v\mid p$ in $K$. Write $G=G_{K,S}$. Fix a regular quotient in [splitglobal 297–326](../manuscript/splitglobal.tex#L297-L326), with subgroup $P_j$, field $L=L_j$, cover $C_n$ at $n=u+j$ and Jacobian $J_n$. Use the lattice and its geometric middle cohomology

$$
 M=\mathbb Z_p[\Gamma/P_j]\,(1),\qquad
 D=H^1(\Delta,M),\qquad r=\operatorname{rank}_{\mathbb Z_p}D.
$$

Write $m\ge1$ for the exponent in $D_m=D/p^mD$. All constants below that depend on the lattice may depend on $j$. The limit in $m$ comes first.

Over $\Delta$ the field factor consists of $[L:K]$ copies of the cover representation. By [geometric Shapiro, Kummer and trace](../manuscript/splitglobal.tex#L133-L154),

$$
 r=2\dim J_n [L:K],\qquad
 \dim J_n=1+(g-1)p^{2gn}.
$$

Here the last equality is Hurwitz for an étale cover of degree $p^{2gn}$. The top geometric cohomology is free with one trace coordinate per copy. Thus $H^1(\Delta,M/p^m)=D_m$, by the multiplication sequence. Geometric cup, the permutation dot product and trace give a perfect equivariant alternating pairing $D_m\times D_m\to\mu_{p^m}$. Indeed on the geometric copies this is the direct sum of the perfect curve pairings. Conjugation permutes the copies, and geometric inner conjugations act trivially on cohomology with the induced coefficient action.

These are finite continuous $G$-modules. For example the action on any continuous cocycle with finite coefficients factors locally through a finite quotient of the acting group. The function of the acting element and the geometric input is continuous with finite discrete range. Compactness of the geometric input gives a single neighbourhood on which the whole translated cocycle is unchanged. Passage to classes and then to the quotient by the geometric kernel gives the assertion. The Tate representation is the inverse limit of such actions. See [the finite pairing input](../SectionConjecture/PartI/LevelDuality.lean#L51-L97).

## 2. The image at one completion with finite coefficients

Use the classical finite-module theorems [Milne, Arithmetic Duality Theorems, I.4.10](https://www.jmilne.org/math/Books/ADTnot.pdf#page=65), [I.4.15](https://www.jmilne.org/math/Books/ADTnot.pdf#page=70), [I.2.3](https://www.jmilne.org/math/Books/ADTnot.pdf#page=36) and [I.2.8](https://www.jmilne.org/math/Books/ADTnot.pdf#page=39). Their order condition holds since $p$ is a unit outside $S$. Archimedean first cohomology vanishes for these odd-order groups. The Cartier dual of $D_m$ is $D_m$ via the displayed geometric form. The finite local pairings are perfect. For the full set $S$ the two global images are exact annihilators under the sum of local invariants.

Put $H_m=H^1(K_v,D_m)$ and let $U_m$ be the image of $H^1(G,D_m)$ in $H_m$. For $y\in U_m^\perp$, extend $y$ by zero to the other places of $K$. This annihilates the full global image and hence comes from a global class. Therefore

$$
 U_m^\perp\subseteq U_m,\qquad
 |U_m|^2\ge |H_m|.
$$

The size formula follows by taking characters of $H_m/U_m$. In fact the one-way exactness needed here suffices. Even if the finite theorem supplies injective invariant maps without a simultaneous normalization, all tested cups at $v$ vanish in cohomology by local duality and the other entries are zero. This matches [the one-place formulation](https://github.com/AnabLab/section-conjecture/blob/78cc902192f7e4e2ca6a1be438398a93689c661a/SectionConjecture/Standard/PoitouTateSinglePlace.lean#L307-L337) of [the finite exactness input](https://github.com/AnabLab/section-conjecture/blob/78cc902192f7e4e2ca6a1be438398a93689c661a/SectionConjecture/Standard/PoitouTateGlobal.lean#L279-L316).

By the local Euler characteristic,

$$
 |H_m|=p^{mr[K_v:\mathbb Q_p]}
       |H^0(K_v,D_m)|\,|H^2(K_v,D_m)|
       \ \ge\ p^{mr[K_v:\mathbb Q_p]}.
$$

In particular one need not bound the two outside factors to obtain this lower bound. Their rational vanishing, used in the separate local perfection argument, is discussed in §5 below.

## 3. The loss in lifting classes is bounded for this cover

Use continuous inhomogeneous cochains. We record the details because finiteness of each group at each level alone would not give a bound for the loss.

* For $G$ or $G_{K_v}$, the cochain complex for $D$ is the inverse limit of the complexes for $D_m$. Each transition is surjective on cochains by lifting the finitely many values along a set section. In the product of the complexes, $1-\mathrm{shift}$ is surjective by successive lifting. The associated long exact sequence identifies the possible extra term with the cokernel of $1-\mathrm{shift}$ on the product of the cohomology groups one degree lower. It vanishes here. Those groups are finite, and any finite set of the difference equations can be solved backwards. Compactness solves all of them.
* Consequently $H^i(G,D)$ is an inverse limit of finite groups. Its quotient by $p$ injects into the finite $H^i(G,D_1)$. To see that lifts of a basis generate, use successive approximation. It leaves an error in $p^a H^i(G,D)$ after $a$ steps, and this vanishes in every fixed finite quotient for large $a$. The span of finitely many lifts is compact and closed. This proves finite generation over $\mathbb Z_p$. The local argument is identical.
* Inverting $p$ on the cochain complex gives the complex for $D[1/p]$, because every continuous cochain on a compact domain has bounded image. Localization is exact.

For multiplication by $p^m$ the long exact sequence gives

$$
 0\to H^1(G,D)/p^m\to H^1(G,D_m)
       \to H^2(G,D)[p^m]\to0 .
$$

Let $I$ be the image of integral localization to $H^1(K_v,D)$ and let $s$ be its rank. Reduction of $I$ accounts for a subgroup of $U_m$ of index at most $|H^2(G,D)_{\rm tors}|$. This is because localization induces a surjection from the global finite-level group modulo its integral image onto $U_m$ modulo the reduction of $I$. That reduction in turn is a quotient of $I/p^m I$. Thus

$$
 \frac{mr[K_v:\mathbb Q_p]}2
 \le\log_p |U_m|
 \le ms+\log_p|I_{\rm tors}|+\log_p|H^2(G,D)_{\rm tors}|.
$$

This proof needs no surjectivity of reduction between finite cohomology groups. Dividing by $m$ and passing to the limit gives

$$
  s\ge \dim J_n [L:K][K_v:\mathbb Q_p].
$$

By the rational cochain identity this is a lower bound for the rational localization rank.

For $H^2(\Pi,M)$ the kernel of geometric restriction is the first filtered subspace. Its middle quotient is $H^1(G,D)$. On the finite Hochschild–Serre page, bidegree $(1,1)$ has no incoming differential and the only possible outgoing differential lands in arithmetic degree three, zero for the odd prime here. The finite $p$-cohomological dimension bound follows also from the high-degree part of [I.4.10](https://www.jmilne.org/math/Books/ADTnot.pdf#page=65). Pass to the limit of the finite filtered exact sequences by the same compactness argument. Finiteness for the extension follows by the finite geometric cohomology and arithmetic finiteness on the second page. The edge map is natural for localization. Hence the lower bound for the middle quotient also holds for the entire degree-two image. This is [the rank used by the regular quotient argument](../SectionConjecture/PartI/GlobalImage.lean#L191-L237).

In particular the constant losses in the display above are gone **before** comparing with $[\Gamma:P_j]=p^{2gn}[L:K]$. The fraction is at least $(g-1)[K_v:\mathbb Q_p]>0$. Only at this point are the two little-oh losses from [tower specialization](Proof-CohomologySpecialization.md) used.

## 4. Check of the integral-to-rational identification in the manuscript

Alternatively work over $L$ after Shapiro as in [splitglobal 353–376](../manuscript/splitglobal.tex#L353-L376), now writing $D=T_pJ_n$ and $G'=G_{L,S}$. Put $D^\dagger=\operatorname{Hom}(D,\mathbb Z_p(1))$, $V^\dagger=D^\dagger[1/p]$, $A^\dagger=V^\dagger/D^\dagger$. The Cartier dual of $D_m$ identifies with $A^\dagger[p^m]$ by $a\mapsto p^{-m}a\bmod D^\dagger$ on $D^\dagger/p^m$. The dual of reduction is inclusion of these torsion subgroups, equivalently multiplication by $p$ in the two finite lattice quotients. Using reduction on both sides would give the wrong transition.

The global discrete cohomology $H^1(G',A^\dagger)$ is the direct limit of the finite dual-coefficient groups. Continuous cochains have finite image in this discrete module, and filtered colimits are exact. The finite localization sequences therefore inject the integral localization cokernel into $H^1(G',A^\dagger)^\vee$, where $\vee$ denotes characters into $\mathbb Q_p/\mathbb Z_p$. Exactness on taking the inverse limit follows by choosing compatible preimages in finite sets. A solution at the highest of finitely many levels solves every earlier condition.

Write $W=H^1(G',V^\dagger)$ and let $\Lambda$ be the image of $H^1(G',D^\dagger)$ in $W$. It is a full lattice by §3. The coefficient sequence gives

$$
 0\to W/\Lambda\to H^1(G',A^\dagger)
     \to H^2(G',D^\dagger)_{\rm tors}\to0 .
$$

The last group is finite. A character of $W/\Lambda$ is determined by its values at $p^{-m}\lambda+\Lambda$ for all $\lambda\in\Lambda$. These values correspond to compatible integral residues and hence to an element of $\operatorname{Hom}_{\mathbb Z_p}(\Lambda,\mathbb Z_p)$. Conversely an integral functional gives the character by extension to $W$ followed by reduction modulo $\mathbb Z_p$. Thus the rationalized dual is $W^*$.

The arrow is the claimed one as well. For an integral local family $x$ and a class $c$ over $D^\dagger$, evaluate the character on $p^{-m}c$ modulo $\Lambda$. The finite invariant is the sum of the integral local invariants of $x_w\smile \mathrm{loc}_w c$, divided by $p^m$ modulo $\mathbb Z_p$. Indeed reduction of the Tate twist corresponds to the $p^m$-torsion Brauer invariant, with reduction between successive levels given by multiplication by $p$. These values for all $m$ determine the sum of pairings. Polarization identifies the two lattices, so the global image on the full set is its own annihilator, as used in the text. This argument uses the canonical classical invariants. The counting proof of §§2–3 avoids any choice of compatible invariant maps in the finite Lean formulation.

## 5. Pairings and the stronger lifting route

At a finite place over $p$ the local Jacobian has finite torsion, since a sufficiently small open subgroup is torsion free by the local logarithm and the group of points is compact. Thus $H^0(L_w,V_p J_n)=0$. Local duality and polarization give $H^2(L_w,V_p J_n)=0$. Rational local duality here follows from finite local duality by the same limit argument as §4, using local finiteness also in the adjacent degree. In degree two of the full local extension the outer graded pieces survive and pair by the two traces. The middle graded piece pairs perfectly by local duality. In degree four only bidegree $(2,2)$ occurs. Hence the full local pairing is perfect by the filtration.

Under Shapiro the dot product is pointwise multiplication on sheets followed by summation, which induces transfer after cup product. Geometric trace is compatible with pushforward since it reads degree. For the local arithmetic trace, $\mathrm{inv}_v\circ\mathrm{cor}_{w/v}=\mathrm{inv}_w$. Indeed on the full local Brauer group restriction multiplies invariants by the local degree and is surjective, and transfer after restriction multiplies by the same degree. Use the full group for this argument, since a preimage may require a higher torsion exponent. Thus there is no extra factor $[L_w:K_v]$ in the sum of pairings. The common sign in the product of the middle terms does not affect orthogonality.

The [orthogonal-image argument](../SectionConjecture/PartI/GlobalImage.lean#L175-L189) asks for more than the count. Here is why its uniform multiplier can be chosen. Let $y$ be a rational local class of geometric degree zero orthogonal to every global localization. Write $\bar y$ for its middle class. Global edge surjectivity and the filtered cup identity give orthogonality to all integral global middle classes. Scale $\bar y$ into the local lattice. Its pairing with each integral global middle class vanishes already integrally, because the local invariant on $H^2(K_v,\mathbb Z_p(1))$ has torsion-free target and is an isomorphism. Choose a single $p^a$ killing $H^2(G,D)_{\rm tors}$. Every global middle class modulo $p^m$ multiplied by $p^a$ lifts integrally, by §3. Move that multiplier to the local class in the pairing. Reduction now gives orthogonality to **every** finite global class, for every $m$, with the same scaled local class. This is the distinction behind [the level multiplier](../SectionConjecture/PartI/LevelOrthogonal.lean#L438-L453).

At each level the scaled local middle class has a finite nonempty set of global preimages by §2. Natural reduction preserves those conditions. Compactness gives a compatible family, as in [the finite edge construction](../SectionConjecture/PartI/LevelPoitouTate.lean#L174-L219). Lift the resulting global middle class along the edge, then rationalize and remove the multipliers. The remaining local discrepancy lies in filtration two, the image of inflation. It is orthogonal to filtration one because filtration three in degree four vanishes. This checks the assertion used in [`GlobalImageLocal`](../SectionConjecture/PartI/GlobalImageLocal.lean#L1557-L1602).

**Scope.** This verifies a mathematical use of classical duality and the multiplicative finite Hochschild–Serre spectral sequence. It does not certify their Lean implementations. In particular the finite duality statement linked in §2 has a proof obligation in the checked source. The argument uses continuous actions on the actual finite modules and lattices throughout. It does not require the separate [unrestricted topological representation statement](../SectionConjecture/Standard/PoitouTate.lean#L412-L436).
