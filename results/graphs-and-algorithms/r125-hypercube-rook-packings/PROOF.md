# Packing higher-dimensional rooks

This gives proposed proofs of [Sawhney and Stoner, §5, Conjectures 24 and 25 (2018)](https://arxiv.org/pdf/1801.10607#page=15). We prove a common extension allowing arbitrary attack radii subject to the condition below. See the [priority notes](PRIOR.md).

On $[n]^k$, an $\ell$-rook $(x,S)$ has center $x$ and a set $S\subseteq[k]$ of $\ell$ directions. We require distinct centers. Let $B_a(x,S)$ consist of the points obtained by changing at most $a$ coordinates of $x$, all in $S$. Use the following packing condition for nonnegative integers $a,b$ with $1\le t=a+b\le\ell\le k$:
$$
 B_a(x,S)\cap B_b(y,S')=\emptyset
$$
for every ordered pair of distinct rooks. Thus $(a,b)=(1,0)$ prohibits attacks on other centers, and $(1,1)$ prohibits a point covered by two rooks.

**Theorem.** For fixed $k,\ell,t$ the maximum number of rooks is
$$
 (1+o(1))\frac{\binom{k}{t}}{\binom{\ell}{t}}n^{k-t}.
$$
The same asymptotic holds if all splits $a+b=t$ are required simultaneously. Consequently, in the notation of Sawhney and Stoner,
$$
 b_{k,\ell}=\frac{k}{\ell},\qquad
 c_{k,\ell}=\frac{\binom{k}{2}}{\binom{\ell}{2}}\quad(\ell\ge2).
$$

**Proof.** A coordinate $t$-face $F(x,T)$, $|T|=t$, consists of points agreeing with $x$ outside $T$. A rook owns the $\binom{\ell}{t}$ faces $F(x,T)$ with $T\subseteq S$. Two rooks owning the same face would have centers differing in at most $t$ coordinates, all permitted by both rooks. Split these differences into groups of sizes at most $a$ and $b$, and change the first group in the first center and the second in the second center. The resulting points coincide. Thus the owned faces must be distinct. For the original two packing questions this bound is insensitive to the convention about a rook covering its own center when $n\ge3$. In the shared plane case two centers differing in exactly one coordinate can both attack a third point on the same line. Counting the $\binom{k}{t}n^{k-t}$ faces gives the upper bound. When $k=t$ a single rook suffices, so take $k>t$.

Face ownership alone does not ensure the packing condition. To prevent all other conflicts, fix $0<\epsilon<1$ and independently mark each $t$-face of directions $T$ with a subset $M_F\subseteq T$. With probability $1-\epsilon$ mark it with all of $T$, and otherwise uniformly with one of its proper subsets. Call the former faces full. Admit a candidate rook $(x,S)$ precisely when
$$
 M_{F(x,T)}=S\cap T \qquad \text{for every }T\in\binom{[k]}t .
$$
Make a hypergraph on the full faces. Each candidate gives an edge consisting of its owned faces. These are all full, and at most one candidate is possible per center, since the incident marks recover $S$.

A matching of this hypergraph gives a simultaneous packing. In fact, suppose the centers of two candidates differ on a set $D$ of at most $t$ coordinates and $D\subseteq S\cup S'$. Take any $t$-set $T$ containing $D$. The two incident faces of directions $T$ are the same, forcing $S\cap T=S'\cap T$ by the rule for marks. Therefore $D\subseteq S\cap S'$. Now choose $T'$ with $D\subseteq T'\subseteq S$ and $|T'|=t$. The shared face of directions $T'$ is full and is owned by both, impossible in a matching. This excludes every possible intersection of attack sets for $a+b=t$.

We verify that almost all full faces can be matched. Conditional on $F=F(x,T)$ being full, the number $Z_F$ of candidates owning $F$ has expectation
$$
 D_n=n^t\binom{k-t}{\ell-t}(1-\epsilon)^{h-1}
 \left(\frac{\epsilon}{2^t-1}\right)^{\binom{k}{t}-h},
 \qquad h=\binom{\ell}{t}.
$$
Indeed, a center in $F$ and a support containing $T$ require $h-1$ further full marks and $\binom{k}{t}-h$ specified proper marks on distinct faces. The expectation is a positive constant times $n^t$.

Changing the mark of another face $G$ affects $Z_F$ by at most $|F\cap G|$, since each point contributes zero or one and only points in that intersection can be affected. Distinct faces meet in at most $n^{t-1}$ points. Moreover
$$
 \sum_{G\ne F}|F\cap G|=(\binom{k}{t}-1)n^t,
 \qquad
 \sum_{G\ne F}|F\cap G|^2=O_k(n^{2t-1}).
$$
McDiarmid's bounded differences inequality, still conditional on $F$ being full, gives
$$
 \Pr(|Z_F-D_n|> n^{t-1/4}\mid F\text{ full})
 \le 2\exp(-\Omega_k(\sqrt n)).
$$
By a union bound, with probability tending to one every full face satisfies $Z_F=(1+o(1))D_n$. Also the number of full faces is $(1-\epsilon+o(1))\binom{k}{t}n^{k-t}$ by independent sampling.

If $\ell=t$, every edge is a singleton, so select one candidate at every full face. Otherwise distinct candidates give distinct edges because the intersection of all faces owned by a candidate is precisely its center. The maximum codegree is at most $n^{t-1}=o(D_n)$, since a candidate owning two faces must have its center in their intersection. By the fixed-uniformity near-perfect matching theorem of Pippenger, the resulting $h$-uniform hypergraph has a matching covering a $1-o(1)$ fraction of the full faces. Equivalently one can use the [Pippenger–Spencer edge-coloring theorem](https://doi.org/10.1016/0097-3165(89)90074-5) and take a largest color class. We obtain at least
$$
 (1-\epsilon-o(1))\frac{\binom{k}{t}}{\binom{\ell}{t}}n^{k-t}
$$
rooks. Since $\epsilon$ is arbitrary this proves the theorem. $\square$

The paper's Theorem 3 supplies the counting upper bounds for $t=1,2$ and its Theorems 18–21 include sharp asymptotic constructions in special cases. The new step here is reserving a small fraction of faces for specified partial direction sets, which makes the matching condition sufficient even when the rooks use different directions.
