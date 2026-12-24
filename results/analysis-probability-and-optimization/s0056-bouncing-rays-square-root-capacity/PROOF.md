# Bouncing rays: the arbitrary-tree finite-variance capacity converse

**Theorem.** Let \(T\) be an arbitrary locally finite rooted tree and let its edges have i.i.d. real increments of mean zero and finite, strictly positive variance. Write \(S(v)\) for the path sum from the root to \(v\). The following are equivalent:

1. With positive probability, there is some ray on which \(S\) is bounded below.
2. The boundary of \(T\) has positive capacity for the kernel \(\sqrt{1+|\xi\wedge\eta|}\).
3. Almost surely there is a ray on which \(S\) tends to \(+\infty\).

Equivalently, with positive capacity there is a positive probability of an everywhere-nonnegative ray, and without it **no** ray is even bounded below, almost surely. The proof gives a finite-height comparison with simple symmetric walk on a fixed-level compression of \(T\). The compression factor and comparison starting cushion depend on the increment law, not on \(T\) or its height.

**Original scope and prior.** [Benjamini–Peres, *Tree-indexed random walks on groups and first passage percolation* (1994), p. 98 before Proposition 3.2](https://link.springer.com/content/pdf/10.1007/BF01311350.pdf#page=8) explicitly propose necessity of the square-root capacity for bounded-below rays for every centered finite-variance law, and pose the bouncing-to-escaping conjecture (their bouncing rays additionally have finite lower limit and infinite upper limit). [Pemantle–Peres, *Critical random walk in random environment on trees* (1995), Theorem 5.1 and Problem after Corollary 5.2](https://arxiv.org/pdf/math/0404042#page=40) prove the requirement for Gaussian or simple symmetric increments, or for spherically symmetric trees, and ask to remove those alternatives. [Pemantle's *Tree-indexed processes*, §5, Conjecture 4](https://arxiv.org/abs/math/0404100) explicitly states the centered finite-variance question. [Peres's Saint-Flour lectures, Open Problem 2](https://www.statslab.cam.ac.uk/~grg1000/teaching/peres99probability.pdf#page=73) use the broader bounded-below definition. The new part here is necessity in the full centered nondegenerate finite-variance class, not the general target-percolation Conjecture 1 in the 1995 paper, nor a claim about arbitrary increments or moving lower barriers. Sufficiency and the existence of escape rays under positive capacity are from the authors' Theorem 2.2(i).

## 1. Uniform spread on the killed-walk harmonic scale

Write \(X_1,X_2,\ldots\) for the increments of a single walk, \(S_0=0\), \(S_j=X_1+\cdots+X_j\), and \(\tau_x=\inf\{j\ge1:x+S_j<0\}\). Let \(H_0=0,H_1,H_2,\ldots\) be its strict descending ladder heights measured downwards, and set
\[
 V(x)=\sum_{j\ge0}\Pr(H_j\le x)\quad(x\ge0),\qquad V(x)=0\quad(x<0).
\]
The walk oscillates. The ladder height increments are i.i.d. strictly positive and have finite mean under the stated finite-variance hypotheses (the classical ladder-height theorem used in [Pemantle–Peres, proof of (3.5), arXiv PDF p. 16](https://arxiv.org/pdf/math/0404042#page=16), citing Feller XVIII.5). In particular \(V(0)=1\) and \(V\) is locally finite. The epoch definition and reversal of increments give, including the term \(n=0\),
\[
 V(x)=\sum_{n\ge0}\Pr(S_n\ge -x,\ S_j<0\ (1\le j\le n)),\qquad x\ge0.
\]
Use an independent increment as \(X_{n+1}\) in each term of \(\mathbb E V(x+X_1)\). The resulting sum is \(\sum_{n\ge0}\Pr(S_{n+1}\ge-x,\ S_j<0\ (1\le j\le n))\); the zero extension agrees with this expression also when the argument of \(V\) is negative. The terms with \(S_{n+1}<0\) give \(V(x)-1\), and those with \(S_{n+1}\ge0\) give the probability that the first positive-time weak upcrossing of zero occurs, namely one. Thus \(V\) is harmonic for killing on entering the **strictly** negative half-line, including for a start at zero. Consequently,
\[
 Y_x:=V(x+S_k)\mathbf1_{\{\tau_x>k\}},\qquad
 Y_x\ge0,\quad\mathbb E Y_x=V(x)                                    \tag{1}
\]
for every fixed integer \(k\ge1\). This harmonic convention is also precisely [Bertoin–Doney as quoted by Hambly–Kersting–Kyprianou, Eq. (2)](https://warwick.ac.uk/fac/sci/statistics/staff/academic-research/kyprianou/HKK03.pdf#page=2).

We need a uniform positive lower bound for \(V(x+D)-V(x)\) for some fixed \(D>0\). Here is a renewal argument that includes all arithmetic conventions. Let \(G\) be the distribution of \(H_1\) and \(U\) the renewal measure of the \(H_j\). Its mass on any interval of length one is at most \(C=U([0,1])<\infty\), by conditioning at the first renewal in the interval and using independent subsequent increments. With \(\nu_x=\min\{j:H_j>x\}\), summing across the unique last renewal at or below \(x\) gives
\[
 \Pr(H_{\nu_x}>x+D)
  =\int_{[0,x]}\Pr(H_1>x+D-z)\,U(dz)
  \le C\sum_{i\ge0}\Pr(H_1>D+i).
\]
The right side tends to zero by the finite mean. Fix \(D\) making it at most \(1/2\). The expected number of renewals in \((x,x+D]\) is therefore at least \(1/2\) for every \(x\ge0\).

Choose \(c>0\) with \(p=\Pr(X_1\ge c)>0\), and fix \(k\) with \(kc\ge D\). On the event all \(k\) increments are at least \(c\), the walk is not killed and \(Y_x-V(x)\ge1/2\). Thus (1) holds with
\[
                  \inf_{x\ge0}\mathbb E(Y_x-V(x))_+\ge p^k/2=:m>0.      \tag{2}
\]
Choose a mesh \(a>0\) with \(2a\le m\) and \(3a\le1\).

We record the exact concave-test comparison. Suppose a nonnegative integrable variable \(Y\) has mean \(y\ge r\) and \(\mathbb E(Y-y)_+\ge r>0\), and \(Z\) has the same mean and is supported in \([y-r,y+r]\). For every bounded concave \(f\) on \([0,\infty)\),
\[
                            \mathbb E f(Y)\le\mathbb E f(Z).          \tag{3}
\]
To see this, condition \(Y\) on \(Y<y\) and \(Y\ge y\) and apply Jensen. The two conditional means \(u_-\) and \(u_+\) satisfy \(u_-\le y-r\) and \(u_+\ge y+r\), because the positive and negative unconditional deviations have the same expectation and each conditioning probability is at most one. The resulting weighted mean of \(f(u_-),f(u_+)\) is their secant line at \(y\). It is at most \([f(y-r)+f(y+r)]/2\), by concavity at the two interior points. The latter is at most \(\mathbb E f(Z)\), by the chord inequality on \([y-r,y+r]\) and \(\mathbb E Z=y\). Apply this with \(Y=Y_x\), \(y=V(x)\), \(r=2a\).

## 2. A nearest-neighbor comparison whose survival functions are concave

Define a kernel \(J\) on \([0,\infty)\) as follows. From a nonlattice height \(y\) between two neighboring multiples of \(a\), randomly round to one of them with probabilities making the mean of the rounded height \(y\). At a lattice height no rounding is necessary. A rounded zero is absorbing; from any positive rounded height take one independent symmetric step of size \(a\), with arrival at zero killed. Rounding is part of each **individual outgoing-edge** transition, not shared between siblings. For \(y\ge a\), the transition has mean \(y\) and lies in \([y-2a,y+2a]\). This is all that will be needed at original live states, since \(V(x)\ge1\ge3a\).

Fix a finite tree and a terminal level. At its terminal vertices use \(f_v(y)=\min(1,y/a)\); at a vertex with no terminal descendants use zero. At other vertices put
\[
 f_v(y)=1-\prod_{w:\,w\text{ child of }v}(1-J f_w(y)).
\]
All \(f_v\) are nondecreasing concave functions with values in \([0,1]\) and \(f_v(0)=0\). Indeed, for any such child function \(f\), put \(f_j=f(ja)\). The function \(Jf\) linearly interpolates the grid values \(g_0=0\) and \(g_j=(f_{j-1}+f_{j+1})/2\) for \(j\ge1\). The \(g_j\) increase and have nonpositive second differences from \(j=2\) onwards by the same property of the \(f_j\). At \(j=1\) the necessary inequality is \(2g_1=f_2\ge(f_1+f_3)/2=g_2\), since \(f_0=0\). Thus \(Jf\) is also increasing and concave. The map \(H((z_i))=1-\prod_i(1-z_i)\) is coordinatewise increasing on \([0,1]^s\) and concave along a segment whose endpoints are coordinatewise ordered: its second derivative along that segment is a sum of nonpositive mixed terms. Applying the concave inequalities for each child and then for this segment proves concavity of \(f_v\).

At a **lattice** initial height \(j a\), these functions are exactly simple symmetric tree-walk survival to the terminal level with absorption at zero: no nonlattice state ever occurs, and the terminal factor equals one at each strictly positive lattice height. It is important that the continuous function above is obtained by rounding on each outgoing edge before the sibling union. Linear interpolation of the vertex survival probability itself need not have the same recursion.

## 3. Fixed blocks, association, and the capacity conclusion

Delete vertices on no infinite ray first, which changes neither the ray events nor boundary capacity. If the tree has no rays the theorem is immediate. Let \(T^{(k)}\) consist of the vertices of \(T\) at levels \(0,k,2k,\ldots\), with each vertex joined to its closest retained ancestor. For the original walk, let \(u_v(x)\) on a compressed vertex \(v\) be the probability to reach the original terminal level \(kN\) along a descendant path from \(v\) with all original-time intermediate heights nonnegative, starting at height \(x\ge0\). Set all killed continuations to zero. This function is nondecreasing in \(x\), by a common-increment coupling, and is one at terminal vertices.

At \(v\), first reveal the independent original labels between \(v\) and the compressed children \(w\) inclusive. For each such child, let \(A_w\) be the event of no negative height on that length-\(k\) path and \(L_w\) its final height. Conditional on the block labels, descendant continuations from different \(w\) use disjoint unrevealed edges. Failure therefore has conditional probability
\[
                  \prod_w [1-\mathbf1_{A_w}u_w(L_w)] .
\]
Each factor is a nonnegative decreasing function of the independent revealed block labels, since \(u_w\) increases. Product-measure association gives that the expectation of the product is at least the product of the expectations (apply association successively since the factors are nonnegative). This is the direction that allows replacing their overlapping block histories by independent copies for an **upper** bound on survival. It is used conditionally at a single compressed parent; no independence among the actual shared histories is assumed.

Use the \(f_v\) of §2 on the finite compressed tree. At terminal vertices \(u_v(x)=1=f_v(V(x))\). In the induction, on a surviving block \(u_w(L_w)\le f_w(V(L_w))\); if the block is killed take the right side to be \(f_w(0)=0\). The law of this killed harmonic-scale state is \(Y_x\) from (1), separately for each \(w\). Equations (2)–(3) with \(Z\) of law \(J(V(x),\cdot)\) imply
\[
 \mathbb E[\mathbf1_{A_w}u_w(L_w)]
       \le \mathbb E f_w(Y_x)\le J f_w(V(x)).
\]
The association estimate and the recursion give \(u_v(x)\le f_v(V(x))\). At the root, monotonicity of \(f_v\) allows rounding \(V(x)\) **up** to the lattice height \(a\lceil V(x)/a\rceil\). This proves the claimed finite-height upper comparison on every locally finite tree, without any symmetry or increment regularity assumptions. Passing \(N\to\infty\) in the two decreasing events is justified by König's lemma, applied to the surviving prefixes.

The boundaries of \(T\) and \(T^{(k)}\) correspond bijectively and a last common ancestor of depth \(d\) becomes depth \(\lfloor d/k\rfloor\). The positive-capacity conditions coincide because \(\sqrt{1+\lfloor d/k\rfloor}\) is between \(k^{-1/2}\sqrt{1+d}\) and \(\sqrt{1+d}\), including the infinite diagonal convention. From any fixed positive lattice height \(j a\), the symmetric comparison is the same as a simple walk started at \(j-1\) above a nonnegative floor. If it survives with positive probability, prepend a deterministic stem of \(j-1\) edges to the compressed tree and require all those signs positive. The resulting tree, for a walk started at zero, has positive nonnegative-survival probability. If needed to meet the cited no-degree-one convention at the new root, attach one extra infinite line ray there; it has zero capacity, so by restriction of finite-energy measures it cannot change the criterion. The stem does not change positivity of the square-root capacity (it adds the constant \(j-1\) to each common depth). [Pemantle–Peres Theorem 5.1](https://arxiv.org/pdf/math/0404042#page=39) for simple symmetric increments now gives positive capacity of the compressed tree and hence of \(T\).

A ray bounded below survives for one of the countably many integer initial cushions \(x\ge0\); positive probability of such a ray therefore forces positive capacity. Conversely [Pemantle–Peres Theorem 2.2(i)](https://arxiv.org/pdf/math/0404042#page=9) gives both positive probability of nonnegative survival and the almost-sure existence of a ray eventually above any prescribed increasing positive \(f\) with \(\sum_{n\ge1} n^{-3/2}f(n)<\infty\). Taking \(f(n)=\log(n+1)\) proves escape. If the centered increment is identically zero, every ray is bounded below and none escapes; the positive-variance hypothesis excludes this trivial exception.
