# Central discrete slicing for bodies with centroid zero

Research draft. Proposed argument, pending independent review.

This companion to [the symmetric proof](PROOF.md) gives the nonsymmetric cardinality version of the argument. Compare [Freyer–Henk, *Polynomial bounds in Koldobsky's discrete slicing problem*, Theorem 1.1](https://arxiv.org/pdf/2303.15976#page=2), which has additional losses depending on flatness and the section dimension. No sharp lower order is asserted here for the cardinality normalization.

**Theorem.** For every convex body $K\subset\mathbb R^n$ with centroid $0$, full-rank lattice $\Lambda$, and $1\le k<n$, there is a $k$-dimensional lattice subspace $H$ such that, writing $G(S)=\#(S\cap\Lambda)$ and $j=n-k$,
$$
 G(K)^{k/n}\le (C n)^j G(K\cap H). \tag{1}
$$
No spanning hypothesis is necessary. Moreover, if $K\cap\Lambda$ spans $\mathbb R^n$, one can choose the same $H$ so that
$$
 G(K)\le (C n)^j\left(\frac{|K|}{\det\Lambda}\right)^{j/n}G(K\cap H). \tag{2}
$$
Here $C$ is an absolute constant. In particular (2) has the same order per codimension as for origin-symmetric bodies. Neither (1) nor (2) assumes the discrete centroid is zero.

## Centroid facts

Write $A=K\cap(-K)$. We use three standard consequences of continuous centering, recalling their proofs.

* $|A|\ge2^{-n}|K|$ (the Milman–Pajor intersection estimate in this case). Indeed $g(x)=|K\cap(x-K)|$ is log-concave by Brunn–Minkowski, and $g/|K|^2$ is the density of the sum of two independent uniform points of $K$, of mean zero. Jensen for $\log g$ gives $\log g(0)\ge\int g\log g/|K|^2$. Jensen for $t\log t$ on $2K$ bounds the latter below by $\log(|K|^2/|2K|)$.
* $(K-K)/(n+1)\subseteq A$. For a linear functional normalized affinely to have range $[0,1]$ on $K$, the proportion where its value is at least $t$ is at least $(1-t)^n$ by homothety toward a maximizer. Hence its value at the centroid is at least $1/(n+1)$. Applying this also with the axis reversed proves the support inequalities for the inclusion.
* For every $k$-plane $H$ through $0$,
$$
 \max_y |K\cap(y+H)|_k\le e^{n-k}|K\cap H|_k. \tag{3}
$$
This is the log-concave centroid estimate applied to $f(y)=|K\cap(y+H)|_k$ on $H^\perp$. Indeed $f$ is log-concave and its mass has centroid zero by Fubini. For $p>1$ and a maximizer $y_*$, use log-concavity at $y_*+(y-y_*)/p$ to get $\int f^p\ge p^{-(n-k)}\|f\|_\infty^{p-1}\int f$. Taking the right derivative at $p=1$ gives $\int f\log f\ge(\log\|f\|_\infty-(n-k))\int f$; compact support and boundedness justify differentiation. Jensen for $\log f$ proves (3). In particular we need this fact only in the **original** ambient space, not for the centroids of successive slices.

Take a maximal family of translates of $A/4$ with centers in $K$ and disjoint interiors. They lie in $(5/4)K$, so there are at most $10^n$ by the first fact; one can choose greedily until saturated. Thus $K$ is covered by at most $10^n$ translates of $A/2$. Differences of two points in one translate belong to $A$.

## Reduction to the lattice span

Let $W=\operatorname{span}(K\cap\Lambda)$, $q=\dim W$. If $q\le k$, extend it to any lattice $k$-plane: (1) follows since $G(K)\ge1$. Otherwise put
$$
 L=K\cap W,\quad \Gamma=\Lambda\cap W,\quad s=q-k,\quad
 B=L-L,\quad T=q\left(\frac{|B|_q}{\det\Gamma}\right)^{1/q}.
$$
We will find a lattice $k$-plane $H\subset W$ with
$$
 G(K)\le C_0^j T^s G(K\cap H). \tag{4}
$$
To deduce (1), every piece of the translate cover intersected with $W$ fits by translation inside $A\cap W$, by subtracting one point of the piece. Consequently
$$
 |L|_q\le10^n |A\cap W|_q\le10^n 2^q(\det\Gamma)G(K).
$$
For the last inequality, average translates of $(A\cap W)/2$ over a lattice cell, then subtract one lattice point of a translate to inject its lattice points into $A\cap W$. Rogers–Shephard gives $|B|_q\le4^q|L|_q$. We obtain $T\le8q\,10^{n/q}G(K)^{1/q}$. Since $ns/q\le j$ and $s\le j$, (4) implies (1). When $q=n$, use instead $|B|\le4^n|K|$ in (4), giving (2).

## Finding the section

Use successive minima $a_1\le\cdots\le a_q$ of $B^\circ$ in $\Gamma^\star$ (within $W$). Each is at least one, since $B$ contains the spanning lattice points of $L$, and $\prod_i a_i\le T^q$ by Minkowski's second theorem and Kuperberg's volume-product bound as in the symmetric proof. Thus $T\ge1$ and $P=\prod_{i\le s}a_i\le T^s$.

For independent normals attaining these first $s$ minima, the number of joint values on $L\cap\Gamma$ is at most $2^sP$: their widths on $L$ are $a_i$, so each takes at most $1+\lfloor a_i\rfloor$ integer values. Within any fiber and any one member of the translate cover, subtracting a fixed lattice point of that intersection injects its lattice points into $A\cap H\cap\Gamma$, where $H$ is the common kernel in $W$. Therefore
$$
 G(K)\le10^n 2^sP\,G(K\cap H).
$$
This proves (4) when $j\ge n/2$ or $P\le10^{-n} T^s$. Otherwise $k>n/2$, $q>n/2$, $s<q/2$, and the monotone geometric-mean argument of the symmetric proof gives
$$
 \prod_{i\le r}a_i\ge10^{-4q} T^r\qquad (0\le r\le s). \tag{5}
$$
In detail, if $b_r=\prod_{i\le r}(a_i/T)$, then $10^{-n}<b_s\le b_r^{(q-s)/(q-r)}$, and $n(q-r)/(q-s)<4q$.

### Moderate size

If $T\le2^{32q}$, choose $D=2^{120}$ and $R=DT$. There are at least $D^q$ dual lattice points in $RB^\circ$ by averaging translates of $(R/2)B^\circ$ and applying the volume-product bound. For independent uniform $U,V$ among these points and fixed $x\in L\cap\Gamma\subset B$, collision of the integer pairings has probability at least $1/(3R)$. For any previously selected subspace of rank $r<s$, the probability that $U-V$ belongs to that subspace is at most
$$
 \frac{10^{4q}(8D)^r}{D^q}
 \le\frac1{8D}\left(\frac{10^4\sqrt8}{\sqrt D}\right)^q\le\frac1{8R}.
$$
Indeed, condition on $U$; the number of possible differences there in $2RB^\circ$ is at most $\prod_{i\le r}\max(1,8R/a_i)$ by the dyadic residue count (5) of the symmetric proof, then use (5) here. We have $r\le q/2-1$. Summing collision probabilities outside each current span gives a new independent normal retaining at least a $1/(6R)$ fraction of the remaining points, just as in the symmetric proof. After $s$ steps this gives (4).

### Large size

If $T>2^{32q}$, then $a_1>2^{18q}$ by (5). Start with $W_0=W$, $\Gamma_0=\Gamma$. At step $i$ take a primitive dual functional $u_i$ minimizing the support of $B_i=B\cap W_i$ over nonzero vectors of $\Gamma_i^\star$. Denote that value by $h_i$, take $W_{i+1}=W_i\cap u_i^\perp$, $\Gamma_{i+1}=\Gamma_i\cap W_{i+1}$, and stop at $H=W_s$. The restriction, rounding and covering estimates (6)–(7) of the symmetric proof give
$$
 2^{-i}a_1\le h_i\le a_{i+1},\qquad
 \mu(B_i,\Gamma_i)<2^{-17q-1}.
$$
The centroid inclusion gives $B_i/(n+1)\subseteq A\cap W_i$. Thus a nearest-point cell in the $B_i$ norm about zero fits in $\epsilon(A\cap W_i)$ for $\epsilon=(n+1)2^{-17q-1}\le1/(4q)$, since $n<2q$. For $L_i=K\cap W_i$ the lattice cells of its points consequently cover $(1-\epsilon)L_i$ and lie in $(1+\epsilon)L_i$, using $A\cap W_i\subseteq L_i\cap(-L_i)$. This gives the two count comparisons (8) of the symmetric proof with $\epsilon$ in place of the radius, even though $L_i$ need not be symmetric.

It remains to compare continuous volumes, without assuming that $L_i$ has centroid zero. Project $L$ onto the $s$ mutually orthogonal directions $u_i/\|u_i\|_2$, $0\le i<s$. Conditional on any fixed values of the first $i$ coordinates of this projection, the next coordinate varies over an interval of length at most $h_i/\|u_i\|_2$, because differences within that fiber belong to $B_i$. Fubini therefore bounds the projected volume by the product of those lengths. Every remaining fiber is a parallel $k$-section of $K$, so (3) and $\det\Gamma_{i+1}=\|u_i\|_2\det\Gamma_i$ give
$$
 \frac{|L|_q}{\det\Gamma}\le
 e^j\left(\prod_{i=0}^{s-1}h_i\right)\frac{|K\cap H|_k}{\det\Gamma_s}
 \le e^j P\,\frac{|K\cap H|_k}{\det\Gamma_s}.
$$
The initial and final lattice-cell comparisons cost a factor at most $(1+\epsilon)^q/(1-\epsilon)^k\le2$. This proves (4), completing both claims.
