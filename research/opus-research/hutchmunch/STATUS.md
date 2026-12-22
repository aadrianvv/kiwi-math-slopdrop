# Hutchcroft–Münch Conjecture 5.1: status

**AI-generated research draft. Not peer reviewed. Verdict: NOT SOLVED.** No proof and no counterexample.

**Source question.** [Hutchcroft and Münch, Conjecture 5.1](https://arxiv.org/abs/2512.03968v1), restated in [Zhou, Conjecture 1.2](https://arxiv.org/abs/2607.27162) and [Brena, Hutchcroft and Münch, Remark 1.4](https://arxiv.org/abs/2512.03968v2). If $G$ has degrees at most $D$ and nonnegative half-lazy Ollivier–Ricci curvature, is $\mathbb E_o d(o,X_n)^2\le C_Dn$ for every $o$ and $n$?

**Literature, checked 22 December 2026.** The question appears to be open. The polynomial volume bound in the same conjecture is proved in [2612.08697](https://arxiv.org/abs/2612.08697) and [2612.15157](https://arxiv.org/abs/2612.15157). The latest related paper found, [2612.20944](https://arxiv.org/abs/2612.20944), proves doubling for graphs with finitely many triangles, with a constant depending on the diameter of the triangle set. [2612.13096](https://arxiv.org/abs/2612.13096) calls doubling open.

**Proved below.** Two auxiliary statements valid for all bounded-degree graphs with nonnegative curvature, triangles included:

* Proposition 1: on any geodesic, of any length, all but $C(D,T)$ edges are exactly rigid out to transport depth $T$.
* Proposition 2: if the conjecture fails, there is a counterexample scale with good control at all smaller scales and nearby centers.

**Not claimed.** Neither statement implies doubling or diffusion. Section 4 lists the missing steps. No claim of novelty is made for the auxiliary statements.

## Notation

$Q$ is simple random walk, $P=(I+Q)/2$, $\Delta=Q-I$, $D\ge2$, $|V|>2$, and the graph is simple and connected. For a directed edge $e=(x,y)$ write $du(e)=u(y)-u(x)$. Assume $W_1(P_x,P_y)\le1$ on edges. With $N=2\deg x\deg y$, the vector $N(P_x-P_y)$ is integral, so there is an optimal transport flow $\varphi_e\ge0$ on directed edges with values in $N^{-1}\mathbb Z$ and divergence (out minus in) $P_x-P_y$. Its total mass is $W_1(P_x,P_y)\le1$. Put $K(e,e')=\varphi_e(e')$ and send the missing mass to a cemetery $\dagger$ with $du(\dagger)=0$. Then $K$ is a Markov kernel, and
$$dPu=K\,du\quad\text{for every }u,\qquad K(e,e')>0\Rightarrow K(e,e')\ge\tfrac1{2D^2}\quad(\text{also for }e'=\dagger).$$

Let $u$ be integer valued and 1-Lipschitz. An edge $e$ is *tight* if $du(e)=1$. It is *$T$-clean for $u$* if every state reachable from $e$ in at most $T$ steps of $K$ is a tight edge (so $\dagger$ is not reachable).

## 1. All but boundedly many edges of a geodesic are clean

**Proposition 1.** Let $u$ be integer valued and 1-Lipschitz, and let $\gamma_0,\dots,\gamma_n$ be a path of tight edges, $u(\gamma_{i+1})=u(\gamma_i)+1$. At most $T(4D^2)^T$ of its edges fail to be $T$-clean for $u$. The bound does not depend on $n$. In particular it applies to $u=d(o,\cdot)$ and every geodesic from $o$, and to $u=d(F,\cdot)$ for any set $F$.

*Proof.* Put $\hat P=(I+P)/2$ and $\hat K=(I+K)/2$, so $d\hat P^Tu=\hat K^Tdu$. A $\hat P$ step moves with probability $1/4$, hence $|\hat P^Tu-u|\le T/4$ everywhere. Telescoping along $\gamma$ gives
$$\sum_i\bigl(1-d\hat P^Tu(\gamma_i,\gamma_{i+1})\bigr)=(\hat P^Tu-u)(\gamma_0)-(\hat P^Tu-u)(\gamma_n)\le T/2 .$$
For an edge $e$ of $\gamma$ let $e_T$ be the $\hat K$-chain at time $T$ from $e$. The summand equals $\mathbb E[1-du(e_T)]$, where $1-du\ge0$, and $1-du\ge1$ at every state that is not a tight edge, by integrality. If $e$ is not $T$-clean, some such state is reached by at most $T$ steps of $K$. Following that route in $\hat K$ and then holding has probability at least $(4D^2)^{-T}$. So each non-clean edge contributes at least $(4D^2)^{-T}$. $\square$

**What cleanness gives.** Let $e$ be $T$-clean for $u$, let $H$ be the set of edges reachable in at most $T$ steps, and let $(x,y)\in H$ be reachable in at most $T-1$ steps. Then:

1. $\Delta u(x)=\Delta u(y)$, because $dPu(x,y)=\sum K\cdot1=1$.
2. If $A\subseteq V$ satisfies $p\in A$ whenever $(p,q)\in H$ and $q\in A$, then $P_x(A)\ge P_y(A)$. The difference is the net flow of $\varphi_{(x,y)}$ out of $A$, and no edge of its support enters $A$.
3. If $C$ is a connected component of $(V,H)$, then $P_x(C)=P_y(C)$. Apply item 2 to $C$ and to its complement.

Item 2 needs no hypothesis on triangles. It compares total probabilities, including moves inside a layer, so it does not restore the comparison of outward probabilities that fails in the [seven-vertex example](../../hutchcroft-munch/lit/triangle-obstruction.md).

In the [staircase example](../../hutchcroft-munch/trees/seam.md), the geodesic through the shortcut has 2, 5 and 8 non-clean edges for $T=1,2,3$, independently of $L$ in the cases run ($L=8,14,20$). They sit at the root and at the diagonal. So the seam that defeats bounded edge weights is a single bounded defect in this sense.

## 2. A well-placed scale if the conjecture fails

For integer $r\ge1$ let $\lambda_p(r)=\max_{\mathrm{Lip}(u)\le1}\min_{B(p,r)}(P-I)u$, as in the [fixed-center note](../../hutchcroft-munch/stationary/local-duality.md), and $a_t(p)=\mathbb E_pd(p,X_t)$. That note shows that the conjecture for degree $D$ is equivalent to a bound on $R\lambda_o(R)$ depending only on $D$. It also gives $a_t(p)\le2r+t\lambda_p(r)$ and $R\lambda_o(2R)\le\log\bigl(\pi(B(o,2R))/\pi(B(o,R))\bigr)$. These three facts were rechecked for this note, except the upper bound in (1) there, which was only read.

**Proposition 2.** Suppose the conjecture fails for degree $D$. Then for every $K_0$ there are a graph in the class, a root $o$ and an integer $R$ with $K:=R\lambda_o(R)\ge K_0$, such that for all $p\in B(o,R/2)$ and integers $1\le r\le R/2$,
$$\frac KR\le\lambda_p(r)\le\frac{2K}r .$$
Consequently $a_t(p)\le4\sqrt{tK}+2$ whenever $\lceil\sqrt{tK}\rceil\le R/2$. If $\gamma$ is a geodesic from $p$ to $q$ with $p,q\in B(o,R/2)$ and $f=d(p,\cdot)$, then
$$\sum_i\bigl(1-dP^tf(\gamma_i,\gamma_{i+1})\bigr)\le8\sqrt{tK}+4 .$$

*Proof.* The lower bound is monotonicity, since $B(p,r)\subseteq B(o,R)$. Start with any graph, root and radius with $R\lambda_o(R)\ge K_0$. If the upper bound fails at some $(p,r)$, replace $(o,R)$ by $(p,r)$. This more than doubles $K$ and at least halves $R$. The polynomial volume bound gives $R\lambda_o(R)\le C_D\log(2+R)$, so the process stops. For the displacement bound take $r=\lceil\sqrt{tK}\rceil$. The last sum telescopes to $(P^tf-f)(p)-(P^tf-f)(q)\le a_t(p)+a_t(q)$. $\square$

With $t=\varepsilon^2R^2/K$ the average loss along a geodesic of length comparable to $R$ is $O(\varepsilon)$. Thus the $K$-chain from a typical edge of such a geodesic is on a tight edge at time $t$ with probability $1-O(\varepsilon)$, with constants independent of $K$.

## 3. Why integrality must be used

The biased walk on $\mathbb Z$ with $P(x,x)=1/2$ and $P(x,x\pm1)=\frac14(1\pm\delta)$ is reversible, translation invariant (hence $W_1\le1$ on edges) and has positive transition probabilities at least $1/5$ for $\delta\le1/5$. Its mean displacement is $\delta n/2$. So no bound $C(P_{\min})n$ on the second moment holds for reversible chains, although the polynomial growth theorem of 2612.15157 covers this chain with uniform constants. (Zhou's paper already discusses biased chains on $\mathbb Z$.)

* Doubling of $\pi$ cannot follow from the hypotheses or the statement of that growth theorem alone. Equal edge conductances must enter.
* Any argument that passes only through Lipschitz contraction, reversibility and $P_{\min}$ fails, including compactness arguments that forget the graph structure.
* Proposition 1 uses integrality of $u$, but it also holds for this chain (with $2D^2$ replaced by a constant depending on $P_{\min}$). So it cannot suffice by itself either.

## 4. The attempted proof and its gaps

The plan was a quantized splitting theorem. In the situation of Proposition 2, tight edges belong to transport-closed classes $H$ on long time scales. One would like to show that the lines of $H$ neither branch nor merge, translate along enough such classes to compare $B(p,2\ell)$ with $B(p,\ell)$ for some $\ell\ge A(D)R/K$ with a constant $C(D)$, and contradict the growth forced by $\lambda_p\ge K/R$. The following steps are **unproved**.

1. **No branching.** For a class closed to large depth, the number of its edges into and out of each vertex should balance on average. Item 3 fixes the probability of moving to each component, not the split between up, down and level moves. A component whose cross-section is unbounded could conceivably grow by a factor $1+o(1)$ per layer. Integrality only excludes this when cross-sections are bounded in terms of $D$.
2. **Density of a class.** A class need not come within bounded distance of every vertex. If $z$ is off $H$ and adjacent to $x$ on an $H$-edge $(x,y)$, then either the transport moves mass through $z$ or $z$ is a common neighbor of $x$ and $y$. Triangles therefore allow a class to be confined to part of the graph. The interior walls tested below all have negative curvature, but no theorem excludes them.
3. **Clutter at intermediate scales.** A product with a cycle or path of length $d$, $1\ll d\ll R$, has classes in the short direction that no long geodesic detects. A vertex can also have every geodesic to a given target meet a non-clean edge almost immediately. Proposition 1 bounds the number of defects on a geodesic, not their positions. Counting codes made of clean segments only recovers an absolute polynomial bound, not a relative one.

A proof of 1–3 with constants depending only on $D$ would be needed for this route. It is not known whether they are true.

## 5. Dead ends

* **Doubling directly from polynomial growth.** Excluded in the sense of Section 3. The absolute bound also permits growth delayed until radius $L$, and hereditary subsets do show this behavior (the staircase).
* **Induction on hereditary sets using $P_x(A)\ge P_y(A)$.** This comparison survives triangles on clean edges, but the flux identity between layers needs the outward and inward parts separately. An outward exit can turn into a horizontal exit at a triangle.
* **Integer heat flow** $h\mapsto h+\mathbf 1_{\{\Delta h>0\}}$. It is monotone, preserves integer 1-Lipschitz functions and dominates $P$, so a bound $O_D(\sqrt n)$ at the root starting from $d(o,\cdot)$ would imply the conjecture. That bound is false already on $\mathbb Z$: in the computed run the root value after $n=4,16,64,256$ steps is $n/2$. Successive waves enter one after another, so the flow is ballistic.
* **Transport-gradient dissipation.** The local estimate in the [gradient note](../../hutchcroft-munch/coupling/gradient-rigidity.md) requires the chain to visit dissipating edges. Proposition 1 does not stop chains from being absorbed in classes that never see them, as already happens on $C_7\square P_3$.
* **Counterexamples by gluing lattices.** A counterexample could come from repeatedly inserting extra rows (dislocations) or changing lattice type across walls. In the triangular lattice a 7–5 dislocation has edges of curvature $-2/21$. One extra diagonal in $\mathbb Z^2$ gives $-1/8$. Walls between triangular and square halves give $-1/12$ (diagonal wall) and $-1/10$ (row wall). These are single tests of the simplest versions, not an exhaustive search. No systematic small-degree search was run, since a finite list of graphs cannot refute a bound with an unspecified constant.

## 6. Verification

`python3 check_defects.py` (needs `networkx`, integer and rational arithmetic only) checks the curvatures quoted in Section 5 on edges within distance three of the origin, the identity $dPf=K\,df$ on every transport flow used, the staircase defect counts, and item 2 for the sets generated by single vertices. The value of the integer heat flow on $\mathbb Z$ is checked too. Expected output: negative-edge counts `0, 0, 4, 18, 5, 9, 30, 7` for the eight lattice tests in order, and `2`, `5`, `8` non-clean edges for $T=1,2,3$ at each $L\in\{8,14,20\}$, then `{4: 2, 16: 8, 64: 32, 256: 128}` for the heat flow.
