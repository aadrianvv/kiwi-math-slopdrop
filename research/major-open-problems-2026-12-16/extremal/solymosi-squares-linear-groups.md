# Solymosi's cubic square count in all finite linear groups of type A

Research draft, 17 December 2026. Independent proof audit passed; final priority checking remains separate. This is a quantitative result different from qualitative Brown–Erdős–Sós in group or loop tables.

**Theorem.** For every $\delta>0$ there are $\epsilon(\delta)>0$ and $N(\delta)$, independent of both field size and dimension, such that if $G$ is any of
\[
        GL_d(q),\quad SL_d(q),\quad PGL_d(q),\quad PSL_d(q)
\]
with $|G|\ge N(\delta)$, every $S\subseteq G^2$ of density at least $\delta$ contains at least $\epsilon(\delta)|G|^3$ ordered triples $(x,y,g)$ with $g\ne1$ and
\[
              (x,y),(xg,y),(x,yg),(xg,yg)\in S.                    \tag{1}
\]
Equivalently, in an arbitrary dense selected subtable of $G$ there are $\gg_\delta |G|^3$ ordered rectangles whose opposite diagonal products agree. Indeed put $a=x$, $b=y^{-1}$, $a'=xg$, $b'=g^{-1}y^{-1}$. Then $a'b'=ab$; conversely such a nontrivial ordered rectangle has unique $g=a^{-1}a'$. In particular this gives Solymosi's proposed cubic bound in these infinitely many families, not for all finite groups.

## 1. Abelian uniform bound and the subgroup-packing criterion

For any finite abelian $H$ and $S\subseteq H^2$ of density $\eta>0$, there are at least $b(\eta)|H|^3$ triples in (1) **allowing** $g=1$, for a uniform $b(\eta)>0$. Here is a direct density Hales–Jewett proof. Use additive notation and choose a dimension $m$ for density $\eta/2$ and alphabet $\{0,1\}^2$. Sample $X,Y,t_1,\ldots,t_m$ independently uniformly in $H$. Mark the words $\omega$ for which
\[
               (X+\textstyle\sum_i\omega_{i,1}t_i,\
                    Y+\sum_i\omega_{i,2}t_i)\in S .
\]
Their expected marked density is $\eta$, so with probability at least $\eta/2$ it is at least $\eta/2$, and a combinatorial line is then all marked. There are a fixed finite number $\mathcal L$ of lines. For any one line its variable positions form a nonempty set $W$. Its resulting start pair is uniform and independent of the uniform common shift $\sum_{i\in W}t_i$: conditional on all the $t_i$, the start pair is just independently translated $X,Y$. Therefore the success probability of this particular line is exactly the square density in $H$. The union bound gives $b(\eta)=\eta/(2\mathcal L)$. The use of density Hales–Jewett is classical; no bound on its threshold is needed.

Now for a subgroup $H$ of an arbitrary finite group $G$ of order $n$, partition $G^2$ into pairs of left cosets $xH\times yH$. At least a fraction $\delta/2$ of the blocks have density at least $\delta/2$. When $H$ is abelian each contributes the preceding square count, so for every abelian $H$
\[
       \#\{(x,y,g)\text{ in (1) allowing }g=1:\ g\in H\}
                  \ \ge\ a(\delta)|H|n^2,
       \qquad a(\delta)=(\delta/2)b(\delta/2).                      \tag{2}
\]
Restrict to a subset of good shifts in $H$ missing at most $a(\delta)|H|/2$ shifts; this still counts at least $a(\delta)|H|n^2/2$ triples. In a family of subgroups, if these good subsets are disjoint, avoid $1$, and the sum of the subgroup orders is at least $\kappa n$, summing gives at least $a(\delta)\kappa n^3/2$ nontrivial squares. The same works for an indexed family (good subsets, not the subgroups, must be disjoint). This is the only use of additive combinatorics in the group-theoretic proof.

## 2. Multiplication tori in $GL_d(q)$ and simple eigenvalue tests

Write a partition of $d$ as $(m^{c_m})_{m\ge1}$. On
\[
                V=\bigoplus_{m\ge1}(\mathbb F_{q^m})^{c_m}
\]
over $\mathbb F_q$, let $B_\lambda$ be the blockwise multiplication algebra $\prod_m(\mathbb F_{q^m})^{c_m}$ and $T_\lambda=B_\lambda^\times$. For all types used below assume $q^m>2$ for every occurring block. Then $T_\lambda$ generates $B_\lambda$ as an $\mathbb F_q$ algebra: varying one nonzero entry different from $1$ and subtracting the identity isolates a nonzero element in that field factor; its powers give the factor identity, after which all field multipliers are obtained. The centralizer of the algebra in $GL_d(q)$ is $T_\lambda$, by the one-dimensional field modules. Its normalizer has quotient
\[
                 z_\lambda=\prod_m m^{c_m}c_m!,
\]
since an algebra automorphism permutes equal-degree factors and acts on each by a Frobenius power, and every such operation is induced by a linear map on $V$. Different types are not conjugate by the invariant field-product type of the generated algebra. Thus, summing over the distinct $GL_d(q)$ conjugates of this one torus,
\[
                     \sum_T |T|/|GL_d(q)|=1/z_\lambda.             \tag{3}
\]
This is also exactly the probability of cycle type $\lambda$ for a uniform permutation on $d$ letters.

Call a shift $g\in T_\lambda$ good if each field multiplier in degree $m$ has minimal degree $m$ and the degree-$m$ multipliers in different factors have distinct Frobenius orbits. Then the characteristic polynomial has pairwise distinct irreducible factors, and $\mathbb F_q[g]=B_\lambda$ by the Chinese remainder theorem on these coprime minimal polynomials. Consequently its centralizer in $GL_d(q)$ is precisely $T_\lambda$. The good sets for distinct conjugate tori and types are disjoint by this centralizer identity. For $d\ge2$ they exclude the identity.

For uniform independent field multipliers, the probability of badness is at most
\[
       \sum_m \bigl(2m c_m q^{-m/2}
                    +m c_m(c_m-1)q^{-m}\bigr).                    \tag{4}
\]
Indeed a proper-subfield multiplier lies in one of at most $m$ subfields of size $\le q^{m/2}$; divide by $q^m-1\ge q^m/2$. For any pair in degree $m$, one multiplier has at most $m$ Frobenius conjugates, again divide by $q^m-1$. There is no collision between different minimal degrees.

We use the same indexed tori $T$ for $SL_d(q)$, by intersecting with $SL_d(q)$ to obtain $T^1$. Multiplication by a field element has determinant its field norm, onto $\mathbb F_q^\times$, so $|T^1|=|T|/(q-1)$ and $|SL_d(q)|=|GL_d(q)|/(q-1)$. Equation (3) therefore holds with $T^1$ and $SL_d(q)$ in place of $T$ and $GL_d(q)$, still indexed by the original distinct tori $T$. A good element determines its original $T$ by the same $GL_d(q)$ centralizer argument, so the good subsets are disjoint even if some intersections $T^1$ happen to coincide. If there are at least three field factors, any one or two chosen factors retain exactly their independent uniform marginals after imposing determinant one: an untouched field factor supplies an independent uniform norm to fulfill the remaining condition. Thus (4) holds unchanged in $T^1$ for such types.

## 3. Uniform in degree, including a fixed small field

Choose $K$ so large, depending only on $\delta$, that for all $q\ge2$ the right side of (4) is at most $a(\delta)/2$ on any type with
\[
               c_m=0\ (m<K), \qquad c_m\le 2^{m/8}\ (m\ge K).       \tag{5}
\]
This follows by the summable uniform geometric tails
\(2m\,2^{-3m/8}+m\,2^{-3m/4}\).
Take $K\ge2$ so that every used field has more than two elements. Also require at least three factors, for the special linear case.

The cycle types of (5) with at least three cycles have probability bounded below by a positive constant depending on $K$, uniformly in all sufficiently large $d$. For precision, the probability of no cycle of length $<K$ converges as $d\to\infty$ to $\exp(-\sum_{m<K}1/m)$: use inclusion-exclusion on disjoint short cycles, giving the truncated exponential sum with terms $\prod_m(-1)^{c_m}/(m^{c_m}c_m!)$ for total used length at most $d$. Absolute convergence of the unrestricted multivariate sum justifies the limit. The probability of some multiplicity violation at a length $\ge K$ is at most $\sum_{m\ge K}2^{-m/8}/m$, by the exact expected number $1/m$ of cycles of length $m\le d$ and Markov. Increase $K$ so that this last sum is less than a quarter of the no-short-cycle limit. The probability of at most two cycles is $(1+\sum_{j=1}^{d-1}1/j)/d$ for $d\ge2$, by counting one- and two-cycle decompositions; it tends to zero. Consequently the total weight of our types is at least a fixed $\kappa(\delta)>0$ for every sufficiently large $d$, irrespective of $q$. Equations (2)–(5) give the conclusion for all these degrees, both for $GL$ and $SL$.

For the bounded remaining degrees $d\ge2$, when $q$ is sufficiently large, use the single field factor $T=\mathbb F_{q^d}^\times$ of weight $1/d$. Its proper-subfield fraction tends to zero in $T$. In $T^1$ the fiber has size $(q^d-1)/(q-1)\ge q^{d-1}$. For $d\ge3$ the number of possible bad elements is at most $d q^{d/2}$ from proper subfields, giving a proportion tending uniformly to zero over the finitely many such degrees. For $d=2$ the only proper subfield is $\mathbb F_q$ and a determinant-one multiplier there satisfies $t^2=1$, so there are at most two bad multipliers. Thus (2)–(3) apply again. The finitely many pairs $(d,q)$ where both are bounded can be excluded by increasing the group order threshold. The $GL_1$ case is abelian, directly covered by (2) after removing $g=1$, and $SL_1$ is trivial.

## 4. Projective quotients and prior

The cube-count property passes uniformly to finite quotients of unbounded order. Indeed lift $S\subseteq(G/K)^2$ to the same-density subset of $G^2$. Each square triple in the quotient has exactly $|K|^3$ lifts if the identity shift is allowed. Apply the lower bound in $G$ (or first include the identity), divide by $|K|^3$, and subtract at most $|G/K|^2$ degenerate triples in the quotient. This gives the stated result for $PGL$ and $PSL$ with uniform constants.

Solymosi, [*The (7,4)-conjecture in finite groups*, arXiv:1309.0133v1](https://arxiv.org/abs/1309.0133), Theorem 6 and the paragraph immediately after it, proves the lower bound $\mu(\delta)|A||G|^2$ using a large abelian subgroup $A$ and asks for the cubic order uniformly in all finite groups. Both the exact equivalence with the right-shift square (1) and the uniformity in $q,d$ above matter. Merely choosing one maximal torus and using its order in Theorem 6 would not suffice, even for fixed rank growing field. The independent-torus contribution via regular centralizers and the long-cycle mass is the additional argument. [Stability, corners, and other two-dimensional shapes](https://doi.org/10.4153/S0008414X25101971) treats nonabelian squares under a stability assumption; this proof makes no such assumption. Existing nonabelian corner results count three points, not necessarily all four of a square; the subgroup count and good-shift proof here concern all four. Primary targeted searches did not locate the full type-A uniform cube bound. The theorem is not a solution of Solymosi's count for arbitrary groups.
