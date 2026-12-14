# A uniform finite version of Larcher's Open Problem 2

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r053.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

In the random matrix model of [the digital proof](p15b-polynomial-lattices.md), for every fixed prime $q$ and $d\ge2$ there exists $B=B(q,d)>0$ such that **simultaneously for all $m\ge2$ and $0<\delta<1$**,
$$
 \Pr\{ND^*\ge \delta B m^{d-1}\log m\}\ge 1-\delta,
 \qquad N=q^m.
$$
This gives the finite-net interpretation of [Larcher, Open Problem 2](https://arxiv.org/abs/1407.2380), since ordinary discrepancy dominates star discrepancy and the logarithmic factors agree up to constants. The phrase “for infinitely many $N$” in the question is incompatible with fixing the matrix size $m$ and taking $N=q^m$.

Here $D^*$ is normalized by $N$ and counts sample points with multiplicity. The confidence statement is a family of bounds on the distribution at each size, not a single draw working for all parameters. In dimension one an invertible matrix gives a full grid with $ND^*=1$, and its probability stays bounded away from zero, so the analogue is false.

## Prior work and scope

[Larcher, p. 7, Theorem 2.8 and Open Problem 2](https://arxiv.org/pdf/1407.2380#page=7) gives the corresponding finite-matrix upper estimate and asks for a lower estimate. The use of Walsh functions and rare relations follows the metrical approach of [Larcher and Pillichshammer, Theorem 2](https://arxiv.org/pdf/1302.4251#page=3). Their statement is for infinitely many prefixes of almost every **infinite sequence**; that does not specify the probability at the fixed net size $q^m$. Here §1 of the [digital proof](p15b-polynomial-lattices.md) adds separated resonances, and the high-moment argument below covers the small confidence parameters. Neither the Walsh method itself nor a result for infinite sequences is claimed here.

For $\delta\ge m^{-1/10}$ this follows for large $m$ from §2 of the digital proof. Indeed, the layer failures cost $O(m^{-1/4}\log m)$ by Chebyshev, the conflicts cost $O(m^{-1/3}(\log m)^2)$, and the row rank failure costs $O(q^{-m/4})$. Below that range a single resonance will suffice. Throughout, constants may depend on $q,d$.

## The probability of missing a layer

Put $a=d-1$, choose
$$
 H=\lfloor m-(a-1/20)\log_q m\rfloor,
$$
and take the scalar lines $\mathcal L$ with exact height vectors $h$ satisfying $\sum h_j=H$ and $m/(2d)\le h_j\le3m/(2d)$ as in the digital proof. There are $\asymp m^a$ possible height vectors, each with the same number $(q-1)^{d-1}q^{H-d}$ of lines. Let $S=|\mathcal L|$, $p=q^{-m}$, and $Z$ count the resonant lines here. Its mean is $\mu=Sp\asymp m^{1/20}$.

**Counting dependent lines.** Fix an even $K=40d$. Among ordered independent $r$-tuples of lines from $\mathcal L$, $2\le r\le K$, at most
$$
 O\left(S^r(\log m/m)^a\right) \tag{1}
$$
span an additional line in $\mathcal L$. To see this, draw $r$ lines independently with replacement and choose independent uniform nonzero representatives. If an additional line occurs, some combination of the representatives with at least two nonzero coefficients belongs to our layer. There are at most $q^K$ choices, so fix one, with support $I$.

Condition on all height vectors $h^i$. Write $u_j=\max_{i\in I} h^i_j$ and $E=\sum_j u_j-H$. Initially allow all coefficient strings of the prescribed lengths, including leading zeros. The combination is then uniform on the full product of string spaces of lengths $u_j$, since in each coordinate some summand covers the whole space and the coordinates use independent digits. Conditioning the inputs to have their exact heights multiplies any probability by at most $(1-1/q)^{-dK}$. The layer contains $O(m^a q^H)$ vectors, so the conditional probability of hitting it is $O(m^a q^{-E})$. For $E\ge 3d\log_q m$ this suffices for (1).

Otherwise every $i\in I$ satisfies $\sum_j(u_j-h^i_j)=E$, with nonnegative summands. In particular two fixed members of $I$ have heights differing by $O(\log m)$ in every coordinate. Given the first height vector, this leaves $O((\log m)^a)$ choices for the second, since its last coordinate is determined by the others. Both height vectors were independent and uniform, proving (1).

**Moment bound.** Write $Z-\mu=\sum_{\ell\in\mathcal L}(X_\ell-p)$ with $X_\ell$ the resonance indicator. The matrix of the combined map $(k_j)_j\mapsto\sum C_j^t k_j$ has independent uniform entries. Thus the simultaneous resonance probability for any tuple of rank $r$ is $p^r$, and the indicators for independent lines are mutually independent.

Expand the $K$th moment. For any tuple of rank $r$ the absolute expectation of its centered product is at most $2^K p^r$, since omitting $t$ factors in the expansion gives a factor $p^t$ and lowers the rank by at most $t$. If its distinct lines are independent, every line must occur at least twice to give a nonzero contribution. Such tuples contribute $O(\sum_{r\le K/2}\mu^r)$. Otherwise choose $r$ basis positions. The basis satisfies (1), and the rest of the tuple has only $O_{q,K}(1)$ possibilities in its span. Crucially $r\le K-1$. Hence
$$
 \Pr(Z=0)\le\frac{\mathbf E(Z-\mu)^K}{\mu^K}
 \ll \mu^{-K/2}+\mu^{-1}(\log m/m)^a
 =o\big(1/(m^a\log m)\big).
$$

## Completing the uniform estimate

Outside this event and the exponentially small rank failure, (1) of the digital proof with one line gives
$$
 ND^*\gg q^{m-H}\gg m^{a-1/20}.
$$
For $1/(m^a\log m)\le\delta<m^{-1/10}$ this suffices, with failure probability below $\delta$ for large $m$. For smaller $\delta$ simply use $ND^*\ge1$, since the net contains the origin and arbitrarily small anchored boxes contain it. The same deterministic bound permits decreasing $B$ to cover the finitely many remaining $m$.
