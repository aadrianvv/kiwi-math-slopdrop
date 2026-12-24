> **ID:** `Wave 4.3` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2018
> **Target / Source:** [Dossou-Olory–Wagner, arXiv:1811.12010](https://arxiv.org/abs/1811.12010)
> **Verification Status:** ✅ `KiwiLean.Wave4_3.Bridge.wave4_3_ranked_closure` proves unrestricted Q₄ inducibility is exactly one half by direct tail bounds over actual topological hosts with no outdegree-one vertex, including sharp topological witnesses. The strict three-module cold replay passed with 25 allowed-axiom reports. [Lean scope and replay](../../../formalization/WAVE4-3-SCOPE.md).
> **Scope & Prior-Work Credit:** Unrestricted J(Q_4) = 1/2 only (prior source gives degree-3 bounds; separate I_3 unclaimed).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-4-3.md)

---

# The unrestricted inducibility of Q4 is 1/2

**Statement (added in the verification campaign).** A *topological tree* is a finite rooted tree with no vertex of outdegree 1; for a tree $`T`$ with $`n`$ leaves and a topological tree $`S`$ with $`k`$ leaves, $`\gamma(S,T)`$ is the proportion of $`k`$-subsets of leaves of $`T`$ whose induced topological subtree (smallest subtree containing them, outdegree-1 vertices suppressed) is isomorphic to $`S`$, and $`J(S)=\limsup_{|T|\to\infty}\gamma(S,T)`$ over all topological trees (the limit exists; Dossou-Olory–Wagner, *Inducibility of topological trees*, Quaest. Math. 42 (2019), Theorem 3). $`Q_4`$ is the 4-leaf tree whose root has two branches, a single leaf and the 3-leaf star $`S_3`$. *Claim:* $`J(Q_4)=1/2`$. Source: Dossou-Olory–Wagner, *On the inducibility of small trees*, DMTCS 21(4) (2019) #13, arXiv:1811.12010, §2 (before Theorem 2): "the 4-leaf ternary tree $`Q_4`$ is the only one for which we are yet to determine an exact inducibility. What is the inducibility of $`Q_4`$ (at least in ternary trees)?" They prove $`0.141827\le I_3(Q_4)\le0.143506`$ for ternary hosts (Theorem 2); the degree-restricted value $`I_3(Q_4)`$ is not addressed here.

Proof draft for the arbitrary-host inducibility question highlighted by [Dossou-Olory and Wagner](https://arxiv.org/abs/1811.12010). The target Q4 is the rooted tree whose root has two branches: one leaf and one three-leaf star. This result is for unrestricted rooted topological hosts, with no bound on their maximum outdegree. It does not give the degree-three inducibility I_3(Q4), a separate question.

## Densities and recursion

Allow nonnegative masses on the leaves of a finite host, summing to one. Sample leaves independently with replacement. Let s(T) and q(T) be the probabilities that three and four sampled leaves, respectively, are distinct and induce the three-leaf star and Q4. If the root branches have masses p_i and conditional trees T_i, then

```math
s=\sum_i p_i^3 s_i+6e_3(p),\qquad
q=\sum_i p_i^4 q_i+4\sum_i(1-p_i)p_i^3 s_i .
```

Here e_3 is the elementary symmetric polynomial of degree three. The second formula separates events wholly inside one branch from the only possible distribution for a root copy, a triple inducing the 3-star in one branch and one leaf outside it. Coincident sampled leaves contribute nothing.

A first bound, proved by induction over the host, is

```math
q\le \frac43(1-s).
```

Indeed, the two terms in the recursion for q are at most (4/3) times, respectively, sum p_i^3(1-s_i) and 3 sum p_i^2(1-p_i), using p_i≤1 and s_i≤1. Their sum inside the factor (4/3) is exactly 1-s. The single-leaf base is immediate.

## A potential depending on absolute subtree mass

For 0≤w≤1 set

```math
F_w(T)=w^4q(T)+4(1-w)w^3s(T),\qquad
\phi(w)=4(1-w)w^3.
```

Write x_i=wp_i for the absolute masses of the branches. The recursions give

```math
F_w(T)=\sum_i F_{x_i}(T_i)+24(1-w)e_3(x).
```

If w≤3/4, the first bound gives F_w(T)≤φ(w), since (4/3)w^4≤φ(w).

For 3/4≤w≤1 we prove

```math
F_w(T)\le L(w):=\frac12-\frac5{16}(1-w).
```

The base case of a leaf is clear, and φ(3/4)=L(3/4).

### A branch has mass x>3/4

There is at most one. Let S=w−x≤1/4 be the sum of all other masses. By the small-mass bound the other branch contributions total at most 4S^3. Also
e_3(x_i)≤xS²/2+S³/6≤wS²/2.
So their total plus the node reward is at most

```math
4S^3+12(1-w)wS^2\le S(3S-8S^2)\le\frac9{32}S
```

using 1−w≤1/4−S. By induction the heavy branch contributes at most L(x). The slope of L is 5/16>9/32, so the total is at most L(w).

### Every branch has mass at most 3/4

Bound the branch contributions by φ(x_i). Expanding e_3 in power sums shows

```math
\sum_i\phi(x_i)+24(1-w)e_3(x)=\phi(w)+\sum_i g_w(x_i),
\qquad
g_w(v)=4v^2(w-v)\bigl(v-3(1-w)\bigr).
```

For v∈(0,w/2], the positive part of g_w(v)/v is nondecreasing: it is four times the product of v(w−v) and the positive part of v−3(1−w), both nondecreasing there.

If all x_i≤w/2, their sum of g_w is at most max(0,2g_w(w/2)). Otherwise let x≥w/2 be the largest mass and u=w−x. The other contributions sum to at most max(0,g_w(u)), since their masses are at most u and sum to u. Thus three possibilities suffice for the upper bound:

1. φ(w) alone;
2. φ(w)+g_w(x)+g_w(w−x), the value for two stars;
3. φ(w)+g_w(x) for w/2≤x≤3/4.

For the first two, the maximum value of φ(x)+φ(w−x) for 0≤x≤w is

```math
B(w)=\phi(w)+\frac12(4w^2-3w)^2.
```

In fact, putting z=x(w−x), the difference from φ(w) is 4z(4w²−3w−2z), with maximizing z=(4w²−3w)/4 in [0,w²/4] for the current range of w. Now B is convex on [3/4,1] because B'(w)=w(4w−3)² and B''(w)=(4w−3)(12w−3)≥0. Its values at the endpoints are φ(3/4) and 1/2. Therefore B(w) lies below their chord L(w).

For the third possibility nothing further is needed if g_w(x)≤0. Otherwise write w=3/4+t, 0<t≤1/4, and w−x=tz. The conditions x≤3/4 and g_w(x)>0 imply 1≤z<4. One obtains

```math
\frac{L(w)-\phi(w)-g_w(x)}{t}
=\frac5{16}+\frac92t+8t^2+4t^3
-4t\left(\frac34+t(1-z)\right)^2z(4-z).
```

This polynomial is positive throughout 0≤t≤1/4, 1≤z≤4. Here is a finite rational algebra certificate for the continuous inequality. Substitute t=X/4 and z=1+3Y. On each of the four half-by-half subrectangles of [0,1]², reparametrize to [0,1]² and use the tensor Bernstein basis of degrees (3,4). The minimum coefficient on the patch (i,j), where i,j∈{0,1} select the lower or upper half respectively, is:
    
| (i,j) | Minimum coefficient |
|---|---:|
| (0,0) | 19/384 |
| (0,1) | 19/128 |
| (1,0) | 43/768 |
| (1,1) | 849/2048 |

The replay `python3 checks/check_q4_certificate.py` (run from this folder; standard library, exact rationals, under 1 s) computes these exact minima; its last line is `1 1 849/2048`. This certificate is `THEOREM-CRITICAL` for the written proof; the theorem is independently checked in Lean. The coefficient conversion is the identity X^a=sum_{k≥a} binom(k,a)/binom(3,a)·B_{k,3}(X), and its degree-four counterpart in Y. Nonnegative coefficients in this basis imply the desired inequality on each patch, since the basis functions there are nonnegative and sum to one. This closes the induction.

## Equality in the limit

At w=1 the bound gives q(T)≤1/2. If a sequence of hosts has N leaves with equal weights, sampling without replacement gives exactly q(T) divided by the probability of getting four distinct leaves with replacement. That probability tends to one as N tends to infinity, so J(Q4)≤1/2.

For the reverse inequality let the root have two branches that are stars, each with M leaves. In the limit the probability of a 3+1 split between the branches is 2·4·(1/2)^4=1/2; conditional on a 3+1 split the three leaves in the same branch are distinct with probability tending to one and form a three-leaf star. Thus J(Q4)≥1/2, proving equality.

The induction and the certificate hold for arbitrary branch counts. No assertion about priority is made pending an independent source and proof audit.

## Prior work and what is new

*(Verification campaign, 2026-12.)* The notion $`J(S)`$ and existence of the limit are from Dossou-Olory–Wagner (Quaest. Math. 2019, Theorem 3); the two-branch copy count $`c(Q_4,T)=c(Q_4,T_1)+c(Q_4,T_2)+|T_1|c(S_3,T_2)+|T_2|c(S_3,T_1)`$ is in the source (§5, proof of Theorem 2), and the recursion above is its weighted, many-branch form. The two-star construction is elementary. No determination of $`J(Q_4)`$ was found in the source's citing literature (Dossou-Olory–Wagner, Australas. J. Combin. 81 (2021); Chan–Král'–Mohar–Wood, arXiv:2102.02010; Brosch–Puges, arXiv:2404.12838, binary trees only). New here: the upper bound $`J(Q_4)\le1/2`$ via the mass potential $`F_w`$, the piecewise bound $`L(w)`$ and the Bernstein certificate, which together with the construction answers the source's question for unrestricted hosts.
