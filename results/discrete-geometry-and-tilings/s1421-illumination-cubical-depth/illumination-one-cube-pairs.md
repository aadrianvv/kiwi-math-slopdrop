# Antipodal illumination with one large coordinate cube and all pairs

A normalized unconditional convex body $K\subseteq[-1,1]^n$ is invariant under every coordinate sign change and has every $e_i\in K$. A coordinate cube on $C\subseteq[n]$ is present if $\mathbf1_C\in K$; by unconditionality and convexity this includes its entire coordinate box with all other coordinates zero.

**Theorem.** Suppose $n\ge3$, $K$ contains a coordinate cube on some $B$ of size $n-2$, and every coordinate pair is present. If $K\ne[-1,1]^n$, at most $2^{n-1}-1$ pairs of opposite directions illuminate $K$.

The proof is independent of the entropy bound for all coordinate cubes of linear depth. Write $A=\{a,b\}=[n]\setminus B$.

## 1. Local tests

At a point $x\in\partial K$ write $S=\operatorname{supp}x$, $U=S\cap B$, $T=S\cap A$, $J=B\setminus U$. For a support normal $v$ normalized by $h_K(v)=v\cdot x=1$, put $c_i=|v_i|$, $c(I)=\sum_{i\in I}c_i$. Nonzero overlaps of $v$ and $x$ agree in sign by unconditionality. Thus
$$
 c(S)\ge1,\quad c(B)\le1,\quad c_i+c_j\le1\quad(i\ne j).
 \tag{1}
$$
In particular $c_j\le1-1/n$ for every $j\notin S$, by pairing with a largest coefficient on $S$. We need only treat extreme points, since a motion of one term into the interior also works in a convex combination containing that term with positive coefficient, after scaling by the coefficient. At an extreme point $T=\varnothing$ implies $U=B$, since otherwise a missing coordinate of $B$ could vary in both directions. The pair assumption similarly gives $|S|\ge2$.

Use responses $y$ with motion $x-ty$ for small $t>0$. It suffices that $v\cdot y>0$ for every such $v$: in the compact polar this gives positivity in a neighborhood of the active set and a positive slack bound on its complement. For a response whose signs match on $S$, with magnitudes $w_i>0$, it suffices to show
$$
 \sum_{i\in S} c_i w_i-\sum_{i\notin S}c_i w_i>0.
 \tag{2}
$$

There is a $\kappa\in(0,1)$ such that every $x\in K$ has $|x_i|\le1-\kappa$ for some $i$, since otherwise compactness and unconditionality give the whole cube. Choose
$$
 0<\epsilon<\min(\kappa/2,1/4),\quad
 0<\delta<\epsilon/(8n),\quad \gamma=\delta/(4n).
$$
Ordinarily the magnitudes on $B$ are one. On $A$ designate one of its two coordinates $p$ as owner, the other $q$. Use one of two types:
$$
 \begin{array}{c|cc}
     &w_p&w_q\\\hline
 \text{double}&1+\delta&1+\gamma\\
 \text{single}&1+\delta&\epsilon.
 \end{array}
$$
Each of the following tests remains valid if any magnitude on a zero coordinate is decreased.

1. With at most one zero anywhere, either type works. With one zero $j$, the unit-weight margin is at least $1-c_j\ge1/n$. Lowering an active coordinate $i$ to $\epsilon$ leaves margin at least $\epsilon(1-c_j)$, by $c_i+c_j\le1$. A lowering on a zero coordinate only helps, and the extra cost of increasing a zero magnitude is at most $\delta$.
2. With $T=\varnothing$, $U=B$, a single works. Indeed $c(B)=1$; the margin is at least $1-(1+\delta)c_p-\epsilon c_q\ge(1-\epsilon)(1-c_p)-\delta>0$.
3. With $T=A$, a double works. The margin is at least $(1+\gamma)c(T)+2c(U)-1>0$, by $c(T)+c(U)\ge1$.
4. With $T=\{p\}$ a single works. The margin is at least
$$
 (1+\delta)c_p+2c(U)-1-\epsilon c_q
 \ \ge\ \delta c_p+(1-\epsilon)c(U)>0,
$$
since $c_q\le1-c_p\le c(U)$.
5. With $T=\{p\}$ and $J=\{j\}$, even a double of owner $p$ works. Write $u=c(U)$, $t=c_j$. Then $t\le1-u\le c_p$ and $t+c_q\le1$. The margin is at least
$$
 1-t-c_q+\delta c_p-\gamma c_q.
$$
For $c_p\ge1/(2n)$ use $\delta/(2n)>\gamma$. Otherwise $t<1/(2n)$ and $c_q\le1-1/n$ give the result.

## 2. Sign slots

For this construction assume $n\ne4$; the four-dimensional case is given directly at the end.

Use one response per nonconstant full sign string $\tau$. The ordinary owner is $a$ if $\tau_a=\tau_b$ and $b$ otherwise. Thus each choice of a singleton coordinate and its sign specifies one assignment of the two $A$ signs with that signed owner. Assign a double if
$$
 \left(\prod_{i\in B}\tau_i\right)
 \begin{cases}
  \tau_a\tau_b&\text{if }|B|\text{ is even},\\
  \tau_a&\text{if }|B|\text{ is odd}
 \end{cases}
 =+1,
$$
and a single otherwise. At each fixed $B$ string there are two slots of each type, while varying one sign on $B$ always interchanges the types.

Omit the two constant strings. In the $n$ pairs of strings with one exceptional sign (one sign different from all others), make these modifications:

* If the exceptional coordinate is in $A$, use a single with the other $A$ coordinate as owner.
* If the exceptional coordinate is $j\in B$, retain the assigned type and owner but decrease $w_j$ to $\epsilon\kappa/2$.

This construction respects negation. Any full-support point with nonconstant signs is covered since all magnitudes are positive. With constant signs take the response wrong only at a deficient coordinate $i$ with $|x_i|\le1-\kappa$. Then $c(S\setminus\{i\})\ge1-|x_i|c_i\ge\kappa$. For $i\in A$ all other magnitudes are at least one, while $w_i=\epsilon<\kappa$. For $i\in B$ all others are at least $\epsilon$, while $w_i=\epsilon\kappa/2$. Either way the normal test holds.

## 3. Checking every partial assignment

First, if there is exactly one zero, choose an extension with no modification decreasing the magnitude of an active $B$ coordinate. Indeed there are two adjacent strings. If one is constant, the other is exceptional at the zero and works by test 1. Otherwise at most one has a modification on $B$: such a string has constant $A$ signs and exactly one opposite $B$ sign, and two such strings cannot be adjacent. Test 1 applies again.

Next suppose $T=\varnothing$, so $U=B$. For the given $B$ signs the two ordinary single slots are not omitted, since omitted strings are doubles. At most one has a modification on $B$: here $|B|\ge3$ (since $|S|\ge2$ and $n\ne4$) so the given $B$ string determines the only possible exceptional sign relative to the constant $A$ signs. Choose the unmodified-on-$B$ single and use test 2.

Suppose now that $T\ne\varnothing$ and $|J|=1$, and there are at least two zeros altogether. Then $T=\{p\}$. Fix the ordinary $A$ signs giving owner $p$ with the required sign, and consider both extensions of the signs on $U$ across $J$. At least one extension is present, retains this owner, and has no decreased active $B$ magnitude. To verify this, if the $A$ signs are opposite, the only possible spoiled strings have all $B$ signs equal (exceptional coordinate in $A$), and at most one of the two does, since $U$ is nonempty by $|S|\ge2$. If the $A$ signs are equal, the only possible spoils are the constant string and strings with a single opposite sign on an active $B$ coordinate. A constant extension precludes the latter; otherwise at most one active-exception extension is possible. Tests 4 and 5 give coverage for either retained type.

Finally let $T\ne\varnothing$ and $|J|\ge2$. If $T=A$ fix those two signs and request a double. If $T$ is a singleton, fix the two ordinary $A$ signs giving that signed owner and request a single. There are $2^{|J|-1}$ extensions of the requested type before omission and modification. For fixed equal $A$ signs at most one is spoiled: either the constant extension or an exceptional sign on an active $B$ coordinate, never both. Exceptional signs on zero $B$ coordinates are harmless. For opposite $A$ signs the only possible spoils have all $B$ signs equal. If $U$ is nonempty there is at most one; if $U$ is empty then $|J|=|B|$ and for $|B|\ge3$ the two spoils cannot exhaust the options. Use test 3 or 4 respectively.

For completeness the sole omitted dimension in this construction is $n=4$. Here the all-pairs hypothesis is exactly half depth and an elementary independent argument is short. Use all nonconstant strings. On a string with one exceptional sign make its coordinate magnitude $\epsilon$, all others one. On each balanced opposite pair with sign classes $\{i,i+1\}$ and its complement, give $i$ a bonus $\delta$ above unit magnitudes; take $i=1,2,3$ cyclically on $\{1,2,3\}$. Full support and one zero are covered by the same reasoning as above. With two zeros, $c(S)=1$, so $c_i\ge c_j$ whenever $i\in S,j\notin S$ by the pair tests. It suffices to have larger total magnitudes on $S$ than its complement, by comparing to the largest zero-coordinate coefficient. For constant signs on $S$ use an exceptional sign on a zero. For mixed signs choose a balanced pair having its bonus on $S$: the three choices cover $\{i,4\}$ and $\{i,i-1\}$. This proves all cases. $\square$

## Context

[Sun and Vritsiou, Theorem 2 and Proposition 3](https://arxiv.org/pdf/2407.11331#page=3) give this conclusion under a single $(n-1)$-cube hypothesis, or under all $(n-2)$-cubes. Their Theorem 1 already treats all unconditional non-parallelotopes in dimensions three and four; in dimension five the present condition also implies half depth if all triples happen to be present. The present theorem does not require the other $(n-2)$-cubes or permutation symmetry; it still assumes all pairs, not just a single $(n-2)$-cube.
