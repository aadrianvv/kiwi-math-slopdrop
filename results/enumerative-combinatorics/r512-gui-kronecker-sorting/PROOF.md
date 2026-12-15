# Sorting can erase a large stable Kronecker multiplicity

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r512.md). This is not peer review or formal verification.

*Research draft; proposed proof pending independent review.*

Write $\bar g(\alpha,\beta,\gamma)$ for the stable (reduced) Kronecker coefficient, obtained by prepending first rows of lengths $m-|\alpha|$, $m-|\beta|$, $m-|\gamma|$ and taking the ordinary Kronecker coefficient for all sufficiently large $m$. Write $S_1,S_2$ for the odd and even subsequences of the decreasing rearrangement of the **multiset union of parts** of $\alpha,\beta$.

Gui conjectured the inequality
$$
 \bar g(S_1,S_2,\gamma)\ \ge\ \bar g(\alpha,\beta,\gamma)
 \quad\text{for all }\alpha,\beta,\gamma.
$$
This is [Gui (2022), Conjecture 9](https://arxiv.org/pdf/2210.14668v1#page=7), later [Conjecture 5.5](https://arxiv.org/pdf/2210.14668v4#page=9). The Grothendieck-ring order there is coefficientwise in simple objects. The universal multipartition version [Conjecture 11](https://arxiv.org/pdf/2210.14668v1#page=9), also [FPSAC 2025, Conjecture 5.7](https://www.mat.univie.ac.at/~slc/wpapers/FPSAC2025/1.pdf#page=11), includes this assertion at two factors. The **midpoint** conjecture 5.1 is different; [Gui, v4 p. 11](https://arxiv.org/pdf/2210.14668v4#page=11) reports its disproof by Mike Zabrocki.

## A counterexample

Take
$$
 \alpha=(5,5),\quad \beta=(3,3,3,3),\quad \gamma=(1^{14}).
$$
Then $S_1=S_2=(5,3,3)$, and the conjectured inequality reads $0\ge1$.

Indeed the key input is [Ikenmeyer–Panova, *All Kronecker coefficients are reduced Kronecker coefficients*, Theorem 1](https://doi.org/10.1017/fmp.2024.23) ([preprint, p. 1](https://arxiv.org/pdf/2305.03003#page=1)). For ordinary partitions $\lambda,\mu,\nu$ of a common size, $p=\ell(\lambda)$, $q=\ell(\mu)$, $c=\nu_1$, it gives
$$
 g(\lambda,\mu,\nu)=
 \bar g\big(\lambda+(c^p),\ \mu+(c^q),\ (c^{p+q},\nu)\big).
 \tag{1}
$$
The first two additions are componentwise, the last operation concatenation. Apply (1) to $(4,4),(2,2,2,2),(1^8)$ and to $(4,2,2),(4,2,2),(1^8)$. The total number of input parts is six in both cases and $c=1$. Tensoring with the sign character transposes a partition. Thus the first ordinary coefficient is one, since the two inputs are transposes, and the second is zero, since $(4,2,2)'=(3,3,1,1)$. This proves the assertion. The ordinary sign obstruction for the first pair was already used by [Gui, §3](https://arxiv.org/pdf/2210.14668v4#page=5) to discuss a different operation; the point here is the compatibility of sorting and (1).

Even requiring equal input sizes and equal lengths does not rescue sorting. Apply (1) with $\lambda=(6^4,2^2)$, $\mu=\lambda'=(6^2,4^4)$, $\nu=(1^{28})$. Before adding the unit to each part, the two sorted partitions are both $(6^3,4^2,2)$, not self-transpose. The stable output is $(1^{40})$ in both tests, and the same $0\ge1$ contradiction follows.

## Size of the loss

In fact along a sequence of examples with $N=\max(|\alpha|,|\beta|,|\gamma|)\to\infty$,
$$
 \bar g(S_1,S_2,\gamma)=0,\qquad
 \bar g(\alpha,\beta,\gamma)\ \ge\
 \exp\!\big((1/4-o(1))N\log N\big).
$$
No optimality of the constant is claimed.

Take $a=2^r,\ b=ra$ with integers $r\to\infty$. Put
$$
 \lambda=((2b)^{2a}),\quad \mu=\lambda',\quad
 n=4ab,\quad s=2a(a+b+1),\quad k=n-s,\quad d=\lfloor a/r\rfloor .
$$
The two sorted partitions are both $\delta=((2b)^a,(2a)^b)$. Directly
$$
 \delta'=((a+b)^{2a},a^{2b-2a}),\qquad
 |\delta\cap\delta'|=2a(a+b)<s.
$$
Consequently $g(\delta,\delta',\tau)=0$ when $\tau_1\ge s$. Indeed such a constituent would have a trivial constituent on restriction to the first $S_s$, by branching, whereas a trivial constituent in the restricted tensor product would require a common $s$-box subdiagram of $\delta,\delta'$.

We find $\tau$ with $\tau_1\ge s,\ \ell(\tau)\le d+1$ and $g(\lambda,\lambda,\tau)$ large. Let $\pi$ be the $S_k$ character of $(\mathbb C^d)^{\otimes k}$ permuting the factors, with value $d^{\#\text{cycles}}$. Define
$$
 A_\tau=\big\langle \operatorname{Res}_{S_s\times S_k}\chi^\tau,\ \mathbf1\boxtimes\pi\big\rangle.
$$
By Schur–Weyl duality and Pieri's rule,
$$
 A_\tau=\sum_{\rho\vdash k} c^\tau_{(s),\rho}\,s_\rho(1^d).
$$
A nonzero term requires a horizontal $s$-strip and $\ell(\rho)\le d$, so $\tau$ has the desired two shape bounds. Moreover $A_\tau\le\exp(O(n))$: there are at most $2^k$ terms, each LR coefficient is at most one, and Cauchy's identity gives $\sum_{\rho\vdash k}s_\rho(1^d)^2=\binom{d^2+k-1}{k}$ with $d^2=O(n)$.

Put $\xi=((a+b+1)^{2a})$, $\zeta=((b-a-1)^{2a})$. The restriction of $\chi^\lambda$ contains $\chi^\xi\boxtimes\chi^\zeta$ since $\xi+\zeta=\lambda$ componentwise. Taking its tensor square and using real-valuedness of symmetric-group characters gives
$$
 \sum_{\tau\vdash n}g(\lambda,\lambda,\tau)A_\tau
 \ \ge\ \langle(\chi^\zeta)^2,\pi\rangle
 \ \ge\ \frac{(f^\zeta)^2d^k}{k!}
 \ \ge\ \frac{k!\,d^k}{(a+b)^{2k}}.
$$
The second inequality keeps just the identity permutation; the third uses the hook formula since all hook lengths are at most $a+b$. The log of the right side is at least $k\log d-O(k\log r)=(1/4-o(1))n\log n$, by $k\sim n/2$ and $\log d=\tfrac12\log n-O(\log r)$. Since there are at most $2^n$ partitions $\tau$, some $\tau$ with $A_\tau>0$ has the required multiplicity on this scale.

Finally put $\nu=\tau'$. Transposing two inputs leaves an ordinary Kronecker coefficient unchanged, so
$$
 g(\lambda,\mu,\nu)=g(\lambda,\lambda,\tau),
 \qquad g(\delta,\delta,\nu)=g(\delta,\delta',\tau)=0.
$$
Apply (1) to both triples. Adding the common $c=\nu_1$ to every input part commutes with sorting; the two sorted lengths are $a+b$, so the output is unchanged. Here $c=\ell(\tau)\le d+1$ and $N=n+2(a+b)c=n+o(n)$. This proves the quantitative assertion.
