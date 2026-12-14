# The packing-minima transference conjecture fails at every interior index

Proposed proof. See the [internal review and prior-work report](../../../review/reports/r217.md); no formal or external specialist verification is claimed.

Let $K$ be a convex body in $\mathbb R^n$, let $\Lambda$ be a full-rank lattice, and put $K_c=K-K$. For a symmetric convex body $B$ write $B^\circ$ for its polar and define
$$
 P_j(B,\Lambda)=
 \max_{\substack{W\ {\rm lattice\ subspace}\\ \dim W=n-j}}
 \lambda_1(\pi_W B,\pi_W\Lambda),
$$
where $\pi_W$ denotes orthogonal projection onto $W^\perp$ and $\lambda_1$ is the first successive minimum. Equivalently the projected norm is the quotient norm. A lattice subspace is one spanned by lattice vectors.

The packing minimum of Henk, Schymura and Xue, [*Packing minima and lattice points in convex bodies*](https://doi.org/10.2140/moscow.2021.10.25), [preprint, Lemma 2.1 and Conjecture 2.2](https://arxiv.org/pdf/2005.02234#page=8), is $\rho_j(K,\Lambda)=P_j(K_c,\Lambda)$. The conjectured inequality is
$$
 \rho_j(K,\Lambda)\,\rho_{n-j+1}(K_c^\circ,\Lambda^*)\ \ge\ \tfrac12.
$$
As the difference body of $K_c^\circ$ is $2K_c^\circ$, this amounts, with $B=K_c$, to
$$
 P_j(B,\Lambda)\,P_{n-j+1}(B^\circ,\Lambda^*)\ \ge\ 1. \tag{1}
$$

**Theorem.** For every $n\ge3$ there is one origin-symmetric convex body $K$ for which the conjecture fails simultaneously for $2\le j\le n-1$, with $\Lambda=\mathbb Z^n$. The bodies $K_c$ can be taken arbitrarily close to the Euclidean unit ball.

## Counterexample

Let $E$ be the Euclidean unit ball. Use the cyclic convention $e_{n+1}=e_1$ and choose
$$
 0<\delta\le\frac1{2\sqrt n},\qquad
 u=\delta^2,\qquad R=1-u,\qquad A=1+u/4.
$$
Set
$$
 x_i=e_{i+1}+\delta e_i,\qquad y_i=e_{i+1}-\delta e_i,\qquad
 B=\operatorname{conv}\bigl(RE\ \cup\ \{\pm A x_i:1\le i\le n\}\bigr),
 \qquad K=B/2.
$$
Thus $K_c=B$. Both $B$ and $B^\circ$ contain $RE$, and in addition $B^\circ$ contains all $\pm A y_i$. Indeed, $\|x_i\|_2=\|y_i\|_2=\sqrt{1+u}$. Since $n\ge3$, the largest absolute inner product $|\langle x_i,y_l\rangle|$ is $1-u$: the equal-index product is $1-u$, while all others are zero or $\pm\delta$. The required inequalities are
$$
 A^2(1-u)<1,\qquad R^2 A^2(1+u)=A^2(1-u)(1-u^2)<1;
$$
the first follows by expansion. They verify all the asserted inclusions by polarity.

Fix $1\le j<n$ and any lattice subspace $W$ of dimension $n-j$. Write $\pi=\pi_W$.

* If $W$ is a coordinate subspace, the nonempty proper subset of its coordinate indices has a cyclic edge leaving it: $e_i\in W$ but $e_{i+1}\notin W$ for some $i$. Then $\pi x_i=\pi y_i=e_{i+1}$, a nonzero projected lattice vector. Both projected first minima are at most $1/A<1$.
* Otherwise more than $j$ columns $\pi e_i$ are nonzero. Indeed, if only $j$ were nonzero, the other $n-j$ coordinate vectors would span $W$. As $\sum_i\|\pi e_i\|_2^2=\operatorname{tr}\pi=j$, some nonzero projected lattice vector $\pi e_i$ has norm at most $\sqrt{j/(j+1)}\le\sqrt{1-1/n}<R$. The inclusion of $RE$ in both bodies bounds both projected first minima by $\sqrt{1-1/n}/R<1$.

Consequently, for every $1\le j<n$,
$$
 \max\{P_j(B,\mathbb Z^n),P_j(B^\circ,\mathbb Z^n)\}
 \le \max\{1/A,\sqrt{1-1/n}/R\}<1.
$$
For $2\le j\le n-1$ this applies to both indices in (1). The lattice is self-dual, so (1) is strictly reversed. Finally $RE\subset B\subset A\sqrt{1+u}\,E$ and $\delta$ can tend to zero.

At $j=1$ and $j=n$ the proposed inequality is always equality, by $P_1(B,\Lambda)=1/\lambda_1(B^\circ,\Lambda^*)$ and $P_n(B,\Lambda)=\lambda_1(B,\Lambda)$ (the endpoint identities of Henk–Schymura–Xue). Thus no index is left undecided as to universal validity.

## Why the Euclidean test does not detect this

Here is an independent check of the mechanism. For nested lattice subspaces $L\subset L'$ of ranks $k,k+1$, choose $a$ generating the quotient $(\Lambda\cap L')/(\Lambda\cap L)$ and put
$$
 w_B(L,L')=\inf_{\ell\in L}\|a+\ell\|_B .
$$
The corresponding polar weight on $L'^\perp\subset L^\perp$ is its reciprocal. Indeed the two sublattices are saturated, so one can choose a lattice basis adapted to both, including the lift $a$. Its paired dual basis element $b$ annihilates $L$, has value one on $a$, and generates the complementary dual quotient. On $L'$ the functional $b$ has dual norm $1/w_B(L,L')$; Hahn–Banach says its least extension norm to the ambient space is the same, precisely the weight obtained by varying $b$ by $L'^\perp$.

For $j=n-k$, minimizing $w_B(L,L')$ over $L'$ gives the shortest quotient length at $L$: a shortest nonzero vector in the quotient lattice is primitive. Thus the primal term in (1) is $\max_L\min_{L'\supset L}w_B(L,L')$, while the reciprocal polar term is $\min_{L'}\max_{L\subset L'}w_B(L,L')$. These are extrema on an incidence relation, not an unrestricted product.

For $B=E$ the weight factors as $\det(\Lambda\cap L')/\det(\Lambda\cap L)$ by base times height. Let $M_i$ be the minimum covolume of a saturated rank-$i$ sublattice ($M_0=1$); existence follows from discreteness of the exterior-power lattice. Taking a minimizing $L$ gives a primal lower bound $M_{k+1}/M_k$ and taking a minimizing $L'$ gives the same upper bound on the reciprocal polar term. This proves (1) in the Euclidean case, hence also for ellipsoids by linear invariance of the quotient norms and duality. The cyclic perturbation above breaks precisely this comparison.

## Prior-work check

Henk–Schymura–Xue prove the endpoint identities and give evidence for their conjecture on certain Euclidean examples. The later [Han–Henk–Xue paper](https://arxiv.org/abs/2601.13937) concerns volume and lattice-point bounds in terms of packing minima; it does not resolve this primal–polar comparison. The counterexample does not disprove the Betke–Henk–Wills lattice-point conjecture or Mahler’s successive-minima transference bound. No overlapping refutation was located in the targeted search; that is not a priority guarantee.
