# Bounded-codimension affine differences for arbitrary bounded-degree polynomial fibres

Research candidate, 17 December 2026. The proof passed an independent adversarial audit; literature priority remains provisional. This stronger argument supersedes the rank-gap dependence of the cubic results, not the restriction to covers and colourings with polynomial descriptions.

**Theorem.** Fix a prime $p$, a degree bound $d$ and a number $m$. Let $V$ be any finite-dimensional $\mathbb F_p$-vector space, and let $A,B\subset V$ be nonempty sets each measurable with respect to a common list of at most $m$ (possibly nonclassical) polynomial maps $V\to\mathbb T=\mathbb R/\mathbb Z$ of additive degree at most $d$. Then $B-A$ contains an affine subspace of codimension at most $C_{p,d}(m)$, independent of $V$ and of the maps. A set is measurable with respect to the list if it is a union of list fibres. For two separately given lists, use their concatenation and the total size.

For every fixed finite field $\mathbb F_q$, the corresponding result holds with an $\mathbb F_q$-affine subspace. Express the input over $\mathbb F_p$ for $q=p^e$; a classical polynomial map over $\mathbb F_q$ of degree at most $d$, written in the fixed $\mathbb F_p$-coordinate bases of the range, has additive degree at most $d$. A nonclassical map already uses the same additive derivatives. If $b_0+H$ is the resulting $\mathbb F_p$-coset, $\bigcap_{a\in\mathbb F_q^\times}aH$ is an $\mathbb F_q$-subspace contained in $H$ and of $\mathbb F_p$-codimension at most $(q-1)\operatorname{codim}_{\mathbb F_p}H$.

For $\mathbb F_2$ this gives every individual nonempty colour in Green's Problem 53 **for bounded-degree Boolean colourings with a bounded number of coordinates in the label**, and the qualitative affine conclusion of Problem 52 **for any bounded-cardinality translation cover whose dispatch map has such labels**, including graph transversals. If $x,x+b$ dispatch to the same $s\in S$, then $(x+s)+(x+b+s)=b\in A+A$. It does not settle either unrestricted problem, the sharp linear codimension-two cubic question, or a codimension bound logarithmic in the number of colours.

### Exact imported theorem

We use Tao–Ziegler, [*The inverse conjecture for the Gowers norm over finite fields in low characteristic*, arXiv:1101.1469v2](https://arxiv.org/pdf/1101.1469), Theorem 1.20 (their GIP($s$), stated in Conjecture 1.18, $s=d-1$): for each $p,d,\delta>0$, any additive polynomial $P:V\to\mathbb T$ of degree at most $d$ with $\|e(P)\|_{U^d}>\delta$ is a function of at most $I_{p,d}(\delta)$ additive polynomials of degree at most $d-1$. Here $e(t)=\exp(2\pi i t)$. This is the exact **polynomial rank** form, not merely the inverse theorem's correlation conclusion. We also use their elementary Lemma 1.7(v),(vi): multiplication by $p$ reduces positive degree by at least one, and subtracting the value at zero puts every degree-$\le d$ map in $K=\mathbb T[p^d]$ (a possibly larger cyclic subgroup than necessary). Constants can be normalized and tracked in targets. No high-rank equidistribution theorem with moving linear forms is imported.

## 1. Two elementary lemmas

**Uniform positive atom density.** If $R:V\to K^t$ is an additive polynomial map of degree at most $D$, every nonempty fibre has density at least $p^{-D t(p^d-1)}$. If $t=0$ the bound is $1$. The group algebra of $K^t$ over $\mathbb F_p$ is
\[
\mathcal G=\mathbb F_p[u_1,\ldots,u_t]/((u_i-1)^{p^d}:1\le i\le t).
\]
Its augmentation ideal $I=(u_1-1,\ldots,u_t-1)$ satisfies $I^{t(p^d-1)+1}=0$. Write $[a]$ for the group basis element of $a\in K^t$. On an arbitrary Boolean parameter cube $x+\sum_{j=1}^s\omega_j h_j$, $\omega_j\in\{0,1\}$, Newton expansion gives
\[
R(x+\sum\omega_j h_j)=\sum_{S\subseteq[s],\,|S|\le D}\omega_S D_S R(x),
\qquad \omega_S=\prod_{j\in S}\omega_j .
\]
This follows from the additive shifts $\tau_h=1+D_h$ and the vanishing mixed differences of order $>D$. Passing to the group algebra the corresponding basis element is
\[
[R(x)]\prod_{\varnothing\ne S,\ |S|\le D}
\big(1+\omega_S([D_SR(x)]-1)\big).
\]
In this expression all terms involving more than $t(p^d-1)$ nonconstant factors vanish. Thus it has Boolean parameter degree at most $D t(p^d-1)$. The coefficient of the basis element $[a]$ is $1_{\{R=a\}}$ and its additive mixed differences of larger order vanish, by taking the full Boolean alternating sum. So the indicator is a classical polynomial of the stated degree over $\mathbb F_p$ (the elementary classical polynomial fact, also Tao–Ziegler Lemma 1.7(ii)). A nonzero reduced classical polynomial of total degree at most $D'$ is nonzero on at least fraction $p^{-D'}$: choose a variable on which it depends and apply induction to the coefficient of its largest positive power; where that coefficient is nonzero, at least one of the $p$ extensions is nonzero. Constants are immediate. This proves the bound, including for joint fibres of translated maps.

**Multilinear probes and shift averaging.** For an $\mathbb F_p$-valued $j$-linear form $U$ ($j\ge1$), let 
\[
\beta(U)=\mathbb E_{x_1,\ldots,x_j}e(U(x)/p).
\]
It is nonnegative, by averaging first over one slot and obtaining the probability that the resulting linear function is zero. Restricting any slot to a linear subspace can only increase $\beta$, by the same averaging in the restricted slot. Choose $s$ independent uniform probe vectors $w_{i,1},\dots,w_{i,s}$ for each slot $i$. The expected bias of the restriction to their spans is at most $\beta(U)+jp^{-s}$: represent a uniform vector in each span by independent uniform coefficients in $\mathbb F_p^s$. Conditionally on bare coefficient lists all being nonzero, the vectors obtained after averaging probes are independent and uniform in their full spaces; otherwise the phase is identically $1$. This argument allows the probe lists to have arbitrary dependencies after sampling; the pushforward of uniform coefficients is uniform on the span.

For a $(j+1)$-linear form $T$ and a fixed $j$-linear form $U$ (both over $\mathbb F_p$), one has
\[
\mathbb E_b\beta\big(T(b,\cdot)+U\big)\le\beta(T).
\tag{1}
\]
Indeed the left side is nonnegative by the preceding observation; averaging in $b$ represents it as $\mathbb E_{x_1,\ldots,x_j}1_{\{T(\cdot,x_1,\ldots,x_j)=0\}}e(U(x)/p)$, whose absolute value is at most $\beta(T)$.

For an additive degree-$\le j$ polynomial $P$ to $\mathbb T$, its $j$th mixed difference is independent of the base point and is symmetric multilinear valued in $\mathbb T[p]$. Additivity in a difference follows from $D_{u+v}=D_u+D_v+D_uD_v$, with the last extra derivative vanishing, and $p$ times each additive slot is zero. Identify $\mathbb T[p]$ with $\mathbb F_p$ and call the resulting tensor $T_j(P)$. Then $\|e(P)\|_{U^j}^{2^j}=\beta(T_j(P))$ and $|\mathbb E e(P)|\le\|e(P)\|_{U^j}$ by the standard repeated Cauchy–Schwarz inequality (for $j=1$, the latter is equality). These assertions also apply if the actual degree is smaller than $j$.

## 2. Induction and top-degree regularization

We induct on $d$ with $p$ fixed and the claim for every $m$. For $d=0$ the nonempty sets are all $V$. For $d=1$ the polynomials, after subtracting their constants, are additive characters; atoms are cosets of their common kernel of codimension at most $m$, and the difference of two chosen atoms is another such coset.

Take $d\ge2$ and assume the result with a bound $C_{p,d-1}(l)$ for every number $l$ of lower-degree maps. After normalization all polynomials have values in $K$. Start with the list of top-degree members $P_1,\ldots,P_k$ (degree $d$, $k\le m$) and the remaining lower-degree members $Q_1,\ldots,Q_l$. Also include $pP_i$ in the lower list for every top member, increasing the initial $l$ to at most $m$. The lower list always retains these entries. At every stage the two original sets are measurable with respect to the current lists.

For the current lower size $l$, prescribe constants
\[
\eta=p^{-2l(d-1)(p^d-1)},\quad M=p^{2m+2dl},\quad
\epsilon=\eta/(4M),\quad u=\epsilon^{2^{d-1}},\quad \tau=u/(4M),
\]
\[
\gamma(l)=\min\{\epsilon^{2^d},\,\tau p^{-C_{p,d-1}(l)}/(2M)\}.
\tag{2}
\]
We seek a top list so that for every nonzero $\nu\in\mathbb F_p^k$,
\[
\beta\big(T_d(\sum_i\nu_i P_i)\big)<\gamma(l),
\tag{3}
\]
using integer representatives of coefficients. Its degree-$d$ tensor does not depend on these representatives since $pP_i$ is lower degree. If (3) fails, the inverse theorem in the stated form with threshold $\gamma(l)^{1/2^d}/2$ expresses that combination as a function of at most $I_{p,d}(\gamma(l)^{1/2^d}/2)$ lower-degree polynomials. Choose an index with $\nu_i\ne0$ and eliminate $P_i$: its coefficient is a unit modulo $p^d$, so $P_i$ is determined by the other top members and the new lower maps, exactly and on every point. Normalize the new maps (adjusting the representing function), extend the lower list, and delete this single top member. No new top member is added.

At most $m$ deletions are possible, and $l$ at all stages is bounded in terms of $p,d,m$ and the previously fixed function $C_{p,d-1}$. In detail let $L_0=m$ and $L_{j+1}=\max_{0\le l\le L_j}\{l+I_{p,d}(\gamma(l)^{1/2^d}/2)\}$, with $\gamma(l)$ from (2) for the original bound $m$. Then $l\le L_m$. Either all top members are removed, when the induction hypothesis already applies, or the remaining ones satisfy (3). This order of choice is important: the required top threshold is set using the actual lower complexity and the degree-$d-1$ theorem, not a simultaneous limit or a circular estimate.

Choose one nonempty cell in $A$ of the final joint list and one in $B$. Write the top values as $a,a'$ and the lower values as $c,c'$, respectively. Let $A_0=\{Q=c\}$ and $B_0=\{Q=c'\}$ denote just the lower fibres. By the induction hypothesis there is an affine coset $F\subseteq B_0-A_0$ of codimension at most $C_{p,d-1}(l)$. For every $b\in F$, the intersection condition $Q(x)=c$, $Q(x+b)=c'$ is nonempty and has density $\delta_b\ge\eta$ by §1. We will impose the exact top values while losing only a bounded additional codimension in $b$.

## 3. Affine tests certify all the moving high-rank phases

For each $\lambda,\mu\in\{0,\ldots,p-1\}^k$ not both zero, and each $\alpha,\zeta\in\{0,\ldots,p^d-1\}^l$, consider
\[
R_b(x)=\sum_i(\lambda_i P_i(x)+\mu_i P_i(x+b))
      +\sum_j(\alpha_j Q_j(x)+\zeta_j Q_j(x+b)).
\tag{4}
\]
There are at most $M$ such tests. If $\lambda+\mu\not\equiv0\bmod p$, then its degree-$d$ tensor is $T_d(\sum_i(\lambda_i+\mu_i)P_i)$, independent of $b$. By (3) its phase mean is of absolute value at most $\epsilon$.

If $\lambda+\mu\equiv0\bmod p$, then $\mu\ne0\bmod p$ and (4) has degree at most $d-1$ in $x$. Its tensor of degree $d-1$ takes the form
\[
U_b=T_d\big(\sum_i\mu_i P_i\big)(b,\cdot,\ldots,\cdot)+U_*
\tag{5}
\]
with $U_*$ independent of $b$. In fact, the top pair equals $\sum_i(\lambda_i+\mu_i)P_i(x)+D_b(\sum_i\mu_i P_i)(x)$; the first sum is a combination of $pP_i$ and hence lower-degree. Every translated $Q_j(x+b)$ has the same degree-$d-1$ tensor as $Q_j(x)$, since their difference has degree at most $d-2$. Equation (5) follows; it also shows that each coefficient of $U_b$ is affine in $b$.

By (1) and (3) each test (5) has $\mathbb E_b\beta(U_b)<\gamma(l)$. Markov and the union bound show that the set of $b$ failing $\beta(U_b)\le\tau$ for some test (5) has density at most $M\gamma(l)/\tau\le p^{-C_{p,d-1}(l)}/2$. Since $F$ has at least twice that density, choose $b_*\in F$ satisfying every test. Choose probe size $s\ge1$ such that $(d-1)p^{-s}\le\tau$, and sample the lists from §1, shared across all tests. The expected sum of the probe biases for the tensors (5) at $b_*$ is at most $M(\tau+(d-1)p^{-s})\le u/2$. Fix probes realizing that bound. Their restriction bias is nonnegative for each tensor, hence at most $u$ individually.

Now intersect $F$ with the affine equations that all these tensors (5) take precisely their $b_*$ values on all probe tuples $(w_{1,i_1},\ldots,w_{d-1,i_{d-1}})$. This adds at most $M s^{d-1}$ codimension and yields a nonempty coset $F_*$ since $b_*$ satisfies all equations. For every $b\in F_*$, each probe restriction is literally unchanged and hence by monotonicity each ambient $\beta(U_b)\le u$. So (4) has phase mean at most $u^{1/2^{d-1}}=\epsilon$ in absolute value in the cancelling case, too. If there are no tests (5), take $F_*=F$ and omit the probes.

## 4. Fourier recovery of both top target vectors

On the event $Q(x)=c,\ Q(x+b)=c'$, each difference $P_i(x)-a_i$ and $P_i(x+b)-a_i'$ lies in $\mathbb T[p]$: the lower list explicitly includes $pP_i$, and its value is consistent with the chosen cells. Thus, conditional on the lower event, the two sets of top equalities can be detected by the usual average over the $p^{2k}$ characters with $\lambda,\mu\in\{0,\ldots,p-1\}^k$.

For $b\in F_*$, averaging this identity times the lower indicator over $x$ gives the probability of hitting both full cells. After multiplication by $p^{2k}$, the $(0,0)$ character contributes $\delta_b\ge\eta$. In each remaining term, expand the lower indicator exactly as the normalized $p^{2dl}$-character sum on $K^l\times K^l$, using $\alpha,\zeta$. Up to unit constant phases, each resulting average is exactly (4), and §3 bounds its magnitude by $\epsilon$. Thus the total absolute error after this normalization is at most $(p^{2k}-1)\epsilon<\eta/2$. The probability is strictly positive, proving $F_*\subseteq B-A$.

Finally $l\le L_m$, and both $C_{p,d-1}(l)$ and probe size $s$ depend only on $p,d,m,l$. Taking a maximum of $C_{p,d-1}(l)+M s^{d-1}$ for $0\le l\le L_m$ (and including the all-lower case) gives the finite uniform bound required. The proof never assumes a uniform classical degree for functions of the lower maps except the exact bounded-degree atom indicator in §1, and it does not assert that a high-rank restriction certifies an arbitrary future extension: the only transfer used is the monotonicity of multilinear bias under restriction.

### Scope against prior

[Green, *100 Open Problems*, §7, Problems 52–53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=26) asks the affine bounded-codimension conclusion without any polynomial-dispatch or polynomial-colouring hypothesis. His note dates the collection's wider circulation to 2018; the 2025 update excludes the stronger logarithmic bound. [Eriksson, AIRR v1, Thm. 1.4 and Prob. 8.2](https://airr.science/papers/ARR-2026-0RCV4Y668A971V69/versions/v1/ARR-2026-0RCV4Y668A971V69-v1.pdf) gives a sharper linear codimension two for quadratic Boolean pairs and asks that sharper linear statement for cubic pairs. This text does not answer it. The polynomial rank input is the established Tao–Ziegler theorem; the new candidate mechanism is shift averaging of affine derivative tensors, bounded witnessing via finite probes, and exact two-fibre induction. Targeted primary-source and public-corpus searches did not locate the exact bounded-codimension cross-difference result for bounded-degree nonclassical polynomial factors. This provisional screen does not certify novelty.

A [15 December 2026 formal proof submission](https://github.com/lefttosolve2/open-math-agents/pull/297587), at [commit `3370c6f`](https://github.com/bdilouya/open-math-agents/blob/3370c6f7fdedda79952f677d5cbf9d0879f174cf/proofs/Green53.green_53.lean), claims a negative answer to the **unrestricted** Problem 53 using a fixed palette of 258 colours. The submission was open and not independently replayed here. It uses general partitions, not a bounded-degree polynomial description, and makes no assertion about Problem 52. This is complementary to the positive polynomial-factor theorem above, not an earlier proof of it.
