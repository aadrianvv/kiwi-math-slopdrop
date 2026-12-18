# Aldous's Cayley Metropolis problem: the exact sharp decreasing envelope

[Aldous, *Metropolis on Cayley graphs*, March 2009](https://www.stat.berkeley.edu/~aldous/Research/OP/cayley.html) starts the simple walk at the identity, uses its law at an independent geometric time minus one as the Metropolis target, and in the final item (printed as a second (ii)) asks for a decreasing upper bound for relaxation time in terms of the geometric parameter and graph data. [Ferudun, October 9, 2026, DOI 10.5281/zenodo.23264844, abstract and §1](https://eulersolve.org/papers/amr-096-0008/) already gives negative answers to the first two items and explicitly leaves the decreasing bound unanswered. We give the sharp envelope for every degree and parameter. The undefined normalization \(\tau(\infty)\) appearing on the problem page is unnecessary here: the formula depends only on the degree and the geometric parameter.

Use the algebraic relaxation time \(\tau=1/(1-\lambda_2)\), or equivalently the inverse gap in continuous time with rate-one proposal attempts, not the inverse absolute spectral gap. All graphs are connected, undirected and simple.

**Theorem.** Fix a degree \(D\ge2\) and \(0<p<1\). Put \(q=1-p\), \(k=D-1\), and let \(\beta\in(0,1)\) be the smaller root of \(q\beta^2-D\beta+kq=0\), equivalently
\[
 \beta=\frac{2kq}{D+\sqrt{D^2-4kq^2}}.
\]
For the symmetric simple-walk proposal on any finite \(D\)-regular graph with any starting vertex \(o\), take the target \(\mu(x)=p\sum_{n\ge0}q^n P^n(o,x)\). Then
\[
 \tau(p)\ \le\ \frac{D}{(1-\sqrt\beta)^2}.                               \tag{1}
\]
This is the exact supremum over finite degree-\(D\) Cayley graphs, attained asymptotically along any such graphs with girth tending to infinity. It is strictly decreasing in \(p\), and valid at every finite size without any transitivity hypothesis on the bound. For fixed \(D\ge3\) its small-\(p\) asymptotic is \(4(D-2)^2/(Dp^2)\), and uniformly in \(D\ge3\) it has order \(D/p^2\); for \(D=2\) it is asymptotic to \(4/p\). The only connected simple degree-one graph is \(K_2\), with \(\tau(p)=1/(2-p)\le1\).

## 1. Covered proposals: passing to the quotient only improves the gap

The general observation is about exact projection of proposals, not exact projection of accepted moves. Let a countable-state proposal \(P'\) project under a map \(\pi\) to a proposal \(P\): for every \(x'\) over \(x\), \(\sum_{\pi(y')=y}P'(x',y')=P(x,y)\). For any positive target \(\mu'\) and its pushforward \(\mu\), the directed proposal mass from the \(x\)-fiber to the \(y\)-fiber equals \(\mu(x)P(x,y)\). The Metropolis–Hastings undirected conductance for \(x\ne y\) is \(\min(\mu(x)P(x,y),\mu(y)P(y,x))\). Since the minimum of two sums is at least the sum of pairwise minima, this conductance dominates the sum of the upstairs conductances over the corresponding cross-fiber pairs. A function \(f\) downstairs has exactly the same target variance when pulled back. In the Dirichlet form the pairs internal to fibers have zero contribution. Thus the downstairs relaxation gap is at least the upstairs gap, by the variational characterization. All nonnegative conductance sums are justified for countable fibers by monotone convergence.

Every connected \(D\)-regular graph is covered by the \(D\)-regular tree: one may take all nonbacktracking walks from \(o\), with adjacent walks differing by their last step and projection to their endpoints. The tree's simple-walk proposal projects exactly. Starting at the empty path, all time-\(n\) laws and therefore their geometric mixture push forward. The geometric targets are positive since the graphs are connected and \(0<p<1\). The just-proved comparison reduces (1) to the exact gap on the tree.

## 2. Exact tree gap

Write \(T_D\) for the tree rooted at \(o\), \(r=\beta/k\), so \(0<r<1/k\) and
\[
       r=\frac qD(1+kr^2).
\]
The target has \(\mu(v)=C r^{|v|}\), \(|v|=\operatorname{dist}(o,v)\), with \(C=p/(1-qr)\). To see this, the displayed equation is precisely the nonroot equation for \(\mu=p\delta_o+qP\mu\), and the choice of \(C\) makes the root equation hold. This profile is summable since \(kr<1\), and the resolvent equation has a unique summable solution by \(\ell^1\) contraction at factor \(q\). The smaller root is in the stated interval because \(q\beta^2-D\beta+kq\) is positive at \(0\) and negative at \(1\).

In the Metropolis chain \(M\), every nonroot vertex proposes an accepted parent step with probability \(1/D\), and moves to each of its \(k\) children with probability \(r/D\); at the root this latter rule applies to its \(D\) children. Conjugate the positive generator \(D(I-M)\) from \(L^2(\mu)\) to \(\ell^2(T_D)\) by \(f\mapsto\sqrt\mu\,f\). If \(A\) denotes the ordinary adjacency operator, the result is
\[
    H=(1+\beta)I-\sqrt r A-(1-r)|\delta_o\rangle\langle\delta_o|.        \tag{2}
\]
Indeed the edge matrix entry is \(-\sqrt r\), the nonroot diagonal is \(1+kr\), and the root diagonal is \(Dr=(1+\beta)-(1-r)\).

The tree adjacency has norm at most \(2\sqrt k\): orient the edges towards a fixed end of the tree, so every vertex has one parent and exactly \(k\) children; Cauchy–Schwarz gives
\(\sum_{\text{parent }u,\text{child }v}|a_u a_v|
\le (\sum_{\rm edges}|a_u|^2)^{1/2}(\sum_{\rm edges}|a_v|^2)^{1/2}
=\sqrt k\|a\|_2^2\).
The unperturbed part of (2) has quadratic form at least
\(E_0\|a\|_2^2\) for \(E_0=(1-\sqrt\beta)^2\). The vector \(g=\sqrt\mu\) is a unit eigenvector of \(H\) at 0. If some \(a\perp g\), \(a\ne0\), had Rayleigh quotient below \(E_0\), the two-dimensional space spanned by \(a,g\) would consist entirely of such vectors, except for the zero vector, because the cross term vanishes and \(E_0>0\). Its intersection with the kernel of root evaluation contains a nonzero vector, on which the rank-one perturbation vanishes. This contradicts the unperturbed lower bound.

Conversely choose two distinct branches below the root, and a vector \(a_N\) vanishing elsewhere. On a vertex at distance \(m\), \(1\le m\le N\), take the constant value \(k^{-(m-1)/2}\) on the first branch at that level and its negative on the second. The vector is orthogonal to \(g\) by symmetry and zero at the root. Each branch-level has squared norm \(1\); every pair of consecutive levels within a branch contributes \(\sqrt k\) to the sum of products over unoriented edges. Therefore its adjacency Rayleigh quotient is \(2\sqrt k(N-1)/N\), and its \(H\) quotient tends to \(E_0\). This proves that the tree gap is exactly \(E_0/D\). The test functions in \(L^2(\mu)\) here have finite support, as will be used for sharpness.

## 3. Finite Cayley sharpness and the decreasing bound

There are finite simple degree-\(D\) Cayley graphs with girth tending to infinity, including for odd \(D\). Here is an elementary construction. Start with reduced words in \(D\) involutions \(s_1,\ldots,s_D\), i.e. no two consecutive letters equal. On the finite ball of words of length at most \(R\), each right multiplication by \(s_i\) is an involution on the pairs that both stay in the ball. Complete it to a permutation by fixing each unpaired boundary word. The finite permutation group generated by these involutions has no nonempty reduced relation of length at most \(R\): apply the corresponding word, or its reverse according to composition convention, to the empty word and each successive prefix remains inside the ball and gives the corresponding reduced word. For \(R\ge2\) the generators are distinct nonidentity involutions. Any simple cycle of length at most \(R\) would give a nonempty reduced relation by reading its labels, so these Cayley graphs have degree \(D\) and girth exceeding \(R\).

For every sequence with girth tending to infinity, the rooted balls of fixed radius become exactly tree balls. At each fixed vertex the geometric target weight converges to its tree value: truncate its geometric mixture at a fixed time \(L\), use the identical rooted \(L\)-neighborhood for large girth, and bound the discarded mass by \(q^{L+1}\). Copy any fixed finitely supported function from the tree to these balls and set it to zero elsewhere. Its variance converges by the finite list of target weights; its Dirichlet form converges because it involves only edges incident to its support, and each conductance is continuous in the two endpoint weights. Use the finite-support functions from §2, first passing girth to infinity for each function and then sending \(N\) to infinity. This gives \(\limsup\lambda_G\le E_0/D\). The uniform lower bound from §1 gives convergence. It follows that (1) is sharp as a supremum even restricted to degree-\(D\) Cayley graphs.

Finally \(\beta\) increases strictly with \(q\) by its explicit expression, making (1) strictly decreasing in \(p\). The identity
\[
       p=\frac{(1-\beta)(k-\beta)}{k+\beta^2}
\]
gives the small-\(p\) statements, since for \(k\ge2\) the last ratio \((k-\beta)/(k+\beta^2)\) lies between \((k-1)/(k+1)\) and \(1\), whereas for \(k=1\) it equals \((1-\beta)/(1+\beta^2)\). At degree one the sole edge has Metropolis transition probabilities \(q\) and \(1\) in the two directions, giving the separate assertion. The original monotonicity ask is about each individual graph; the strict decrease proved here is for the sharp uniform upper envelope, not for those individual graphs. The \(p=0\) uniform-target chain is defined separately and is not included in (1).
