# Which curve realizes an open subgroup of the local outer pullback?

In [§5](../manuscript/splitglobal.tex#L88-L148) an open subgroup at
a place must give a curve to which the Jacobian comparison applies.
Here is a mathematical proof for the scope of
[`exists_curve_pi1_surjective_open`](../SectionConjecture/PartI/LocalCoverPi1.lean#L29-L76).
The extension $k/K$ of the number field may be transcendental.
We use the classical comparison theorems specified in that file.

## 1. Two different projections

Let $X/K$ be the smooth proper model of genus at least two. Fix
$\iota:\bar K\hookrightarrow\bar k$ over $K$. The map $G_k\to G_K$
is continuous by restriction on finite sets of algebraic constants.
It need not be surjective. For example $k$ could be algebraically
closed. Surjectivity used here is that of the arithmetic curve group
onto its **own** field's absolute Galois group.

Write $\Gamma$ for the full geometric group and
$q:\Gamma\to\Delta$ for its maximal pro-$p$ quotient. In the
[outer-action hypothesis](../SectionConjecture/PartI/LocalCoverPi1.lean#L65-L76) the composite
$\rho\circ\pi$ on $G_K$ is forced by the action of $\pi_1(X)$ on
$\Delta$ up to inner automorphisms. It is continuous since the
[arithmetic projection is a quotient map](../SectionConjecture/PartI/OuterGalS.lean#L75-L87).
The individual algebraic factors need no separate continuity assumption.

Use compatible geometric base points. The homotopy exact sequence
and invariance of the geometric fundamental group of a proper curve
under algebraically closed extension give
$$
 \pi_1(X_k)\ \simeq\ \pi_1(X)\times_{G_K}G_k .
$$
Indeed the natural map induces an isomorphism on geometric kernels
and the identity on $G_k$. To hit a pair lift its second entry and
correct the first using the geometric group. Compactness and the
Hausdorff property give the topology. These uses are of the
[geometric comparisons cited from SGA 1](../SectionConjecture/PartI/LocalCoverPi1.lean#L53-L62),
not a restriction to algebraic extensions of $K$.

Quotient by $\ker q$ in the geometric kernel. The result maps to the
[outer pullback](../SectionConjecture/PartI/OuterPullback.lean#L46-L74) by conjugation and
projection. Injectivity follows from
[triviality of the centre of $\Delta$](../SectionConjecture/PartI/OuterGalS.lean#L43-L73).
To prove surjectivity lift the desired element of $G_k$. Its
conjugation and the prescribed automorphism have the same outer
class. Correct by a geometric element realizing their inner
difference. The conjugation action is continuous for the compact-open
topology by compactness of $\Delta$, and the continuous bijection
from a compact group to the Hausdorff pullback is a homeomorphism.

## 2. Select the constants of the cover

Let $U$ be an open subgroup of this pullback. Its image $H$ in
$G_k$ is open since a continuous surjection of profinite groups
is open. Put $L=\bar k^H$. This is finite separable over $k$,
possibly nonnormal. Over $G_L=H$ take the preimage of $U$ in
the full curve group. It projects onto **all** of $G_L$ and
defines a connected finite étale cover $C\to X_L$. Geometric
connectedness follows from transitivity of the geometric kernel
on the cosets. Thus $C$ has constant field $L$ and has genus at
least two by Hurwitz.

Take $E=L(C)$ and transport the algebraic closure of $L$ in the
chosen closure of $E$ to $\bar k$, using the chosen geometric
component. Equivalently, build everything in a common algebraic
closure first and transport that closure at the end. The induced
surjection $\Psi:\pi_1(C)\to U$ has on constants precisely
$\gamma\mapsto\tau\,\gamma|_{\bar L}\,\tau^{-1}$ for this
identification $\tau$. The [curve inertia convention](../SectionConjecture/Curves/Pi1.lean#L41-L81)
respects this calculation. For a finite étale cover the inertia
groups over the base already fix the cover's function field.
They are exactly the inertia groups in the subgroup, because
all curve places restrict and prolong. The two closed inertia
kernels therefore agree before taking the quotient.

## 3. Exactly which pro-$p$ kernel?

The geometric group of $C$ is $A=q^{-1}(U\cap\Delta)$ in $\Gamma$.
It remains to show $A^{(p)}=U\cap\Delta$. Knowing only that $A$
has $p$-power index would leave a cofinality question.

Take an open normal subgroup of $\Delta$ inside $U\cap\Delta$ and
write $N$ for its preimage in $\Gamma$. If $R$ is the kernel of
any continuous finite $p$-group quotient of $A$, take the intersection
$R_0$ of the finitely many $\Gamma$-conjugates of $N\cap R$.
Then $R_0\triangleleft\Gamma$ is open and $R_0\subset R$.
The group $N/R_0$ embeds in the product of the conjugates of
$N/(N\cap R)$ since $N$ is normal. These are finite $p$-groups.
As $\Gamma/N$ is a finite $p$-group too, $\Gamma/R_0$ is one.
Therefore $\ker q\subset R$ for every such $R$. Conversely
$A/\ker q=U\cap\Delta$ is pro-$p$. This proves the exact kernel
required on the geometric subgroup of $\Psi$.

## 4. Where the local-field assumption returns

The [Tate comparison](../SectionConjecture/PartI/LocalCoverTate.lean#L145-L180) may retain
only the inclusion $H\subseteq G_L$. Its
[consumer](../SectionConjecture/PartI/LocalPDOpen.lean#L1207-L1226) produces one Tate vector
fixed by the full image $H$ as $u$ runs over $U$. In the application
$k$ is finite over $\mathbb Q_\ell$. Choose a single finite extension
$M/k$ with $G_M\subset H$. Then $L\subset M$, and **all** torsion
coordinates of that vector are rational over $M$. The compatible
system vanishes by finiteness of local torsion, as in
[the descent of the coordinates](../SectionConjecture/PartI/LocalCoverTate.lean#L55-L108).
Allowing the field to vary with the torsion order would give no
such result. Nor is the vanishing claim made over arbitrary $k$.
The identification of the open subgroup in §§1–3 is independent
of this last arithmetic input.
