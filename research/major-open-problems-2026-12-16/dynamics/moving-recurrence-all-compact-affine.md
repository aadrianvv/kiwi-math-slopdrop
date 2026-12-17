# Moving recurrence for affine Haar systems on every compact metric group

Research draft, 17 December 2026. Independent proof audit passed; final priority checking remains separate. This is the nonabelian upgrade of the compact abelian affine companion; do not count as a second result in that class. It does not solve general measure-preserving moving recurrence.

**Theorem.** Let $K$ be any compact metrizable group with Haar probability $\mu$, let $A$ be a continuous group automorphism, and put $T(x)=bA(x)$ for any $b\in K$. Let positive integers $r_j\to\infty$ have every tail meet every Bohr neighborhood of zero in $\mathbb Z$. Let $n_j$ be arbitrary integers. For every measurable $f:K\to M$, with $M$ compact metric,
\[
   \liminf_j d_M\bigl(f(T^{n_j}x),f(T^{n_j+r_j}x)\bigr)=0
       \quad\text{for }\mu\text{-almost every }x .
\]
The same conclusion holds on measurable factors and realizations, without ergodicity and without connectedness. The measure must be Haar, not an arbitrary $T$-invariant measure. Finite products with the previously proved ergodic-nilsystem factors and measurable inverse limits of such products are allowed as in the two companions.

The proof gives the exact normalized bump property. For every $\epsilon>0$ and every such gap sequence, there are a continuous $F\ge0$ on $K^2$ supported on $d_K(y,z)<\epsilon$ and a subsequence $k_j$ of the gaps, independent of the weight and the start, such that for every $w\in L^1(\mu)$,
\[
    \sup_{n\in\mathbb Z}
       \left|\int w(x)F(T^nx,T^{n+k_j}x)\,d\mu(x)-\int w\,d\mu\right|
         \longrightarrow0.                                           \tag{1}
\]
The choices of $k_j$ below can additionally meet any fixed finite list of Bohr-neighborhood requirements; this observation gives the asserted product extension.

## 1. The periodic representation quotient

Use unitary irreducibles, permuted up to equivalence by pullback under $A$. Call a class periodic if its orbit is finite. A tensor product of periodic representations is itself periodic, and some power fixes each of its finitely many irreducible constituents up to equivalence. Duals are periodic as well. If $N$ is the intersection of kernels of the periodic irreducibles, it is closed, normal and $A$-invariant. On $Q=K/N$ the matrix coefficients of those irreducibles form a self-adjoint algebra containing constants and separating points. By Stone–Weierstrass and Peter–Weyl, they are dense and these are exactly the irreducibles of $Q$. In particular conditional expectation onto $Q$ fixes the periodic coefficients and kills all other irreducible coefficients. This last assertion also follows by averaging over the normal subgroup $N$.

There is a compatible bi-invariant metric on $Q$ for which its $A$ is an isometry: sum the weighted operator-norm pseudometrics given by the periodic representations, taking the maximum over each finite orbit and summable positive weights over the countably many orbits. Equivalences are unitary and hence preserve these norms. Left translations are isometries too. In particular closure of the powers of the induced $A_Q$, or of any affine isometry on $Q$, is a compact monothetic group of isometries; the limits of powers of $A_Q$ are group automorphisms. Each fixed neighborhood of the identity in this compact group pulls back to a set containing a finite-frequency Bohr neighborhood, by character separation of compact abelian groups.

The two-coordinate graph laws of $A^\ell$ have a useful exact relative mixing limit. If $|\ell_j|\to\infty$ and $A_Q^{\ell_j}\to u$ uniformly along a subsequence, the laws of $(x,A^{\ell_j}x)$ tend to Haar measure on
\[
             \{(x,y)\in K^2: yN=u(xN)\}.                            \tag{2}
\]
In fact, testing matrix coefficients on both coordinates, any nonperiodic irreducible shifted by $\ell_j$ eventually has a different class from the fixed coefficient at the other coordinate (also after dualizing). Schur orthogonality kills all such terms. A periodic and a nonperiodic class can never meet. The remaining terms are precisely the test using the two conditional expectations on $Q$; their limit uses uniform convergence to $u$. Approximation proves the claim. The limit has Haar conditionals independently on both fibers, and is the Haar probability of the indicated compact subgroup.

## 2. Quotient out the commutator of the relative fiber

Set $R=\overline{[N,N]}$, a closed normal $A$-invariant subgroup of $K$. Write $H=K/R$ and $M=N/R$, so $M$ is abelian and $H/M=Q$ has equicontinuous $A_Q$. We show that the normalized property for $H$ lifts to $K$.

Consider any $k_j\to\infty$ and any choices of starts $n_j$. Pass to any convergent subsequence of the closed subgroups
\[
    P_j=\{(x,A^{n_j}x,A^{n_j+k_j}x):x\in K\}\subset K^3
\]
in the Hausdorff topology, and further pass to ensure the relevant quotient powers on $Q$ converge uniformly. The Hausdorff limit $P$ is a compact subgroup. Haar measures on $P_j$ tend to Haar on $P$: a weak limit is supported on $P$, and translation invariance by any $p\in P$ follows by approximating it by $p_j\in P_j$. Also extract limits of the affine left multipliers $b_{n_j}=T^{n_j}1$, $b_{n_j+k_j}$; the affine laws then tend to the translated Haar law. All needed subsequences exist by compactness. Passing further, either both $|n_j|,|n_j+k_j|$ tend to infinity or one endpoint time is a fixed integer; both cannot stay bounded.

In the first case all three pair projections of $P$ have the form (2), including the two endpoints by invariance of Haar under $A^{n_j}$. On the quotient, the three coordinates are still a graph of two automorphisms; hence prescribing the identity in one quotient coordinate does so in all three. It follows that all three pair projections of $P\cap N^3$ are the whole $N^2$. For example, for any $a,c\in N$ choose an element of $P\cap N^3$ with first coordinate $a$ and second coordinate $1$, and another with first coordinate $c$ and third coordinate $1$. Their commutator is $([a,c],1,1)$. The same argument applies to every coordinate. Therefore $P$ contains all three independent $R$-axes. In the fixed-endpoint case that coordinate is determined by the first coordinate, while (2) applies to the pair formed by the first and the other endpoint coordinates. Its fiber over the identity first coordinate includes the whole $N$ at the other endpoint, and in particular the independent $R$-axis there. As $R$ is normal, the affine translated laws in both cases are invariant under the resulting independent left $R$ translations of at least one endpoint.

Now use a compatible bi-invariant metric $d$ on $K$, dominating the original metric if necessary, with quotient metric $\bar d$ on $H$. Such a $d$ results from the supremum over simultaneous left and right translates of the original metric. For a small continuous bump $\rho$ of $d(y,z)$, positive on distances below $\epsilon/2$ and supported on distances below $\epsilon$, let
\[
        g(\bar y,\bar z)=\int_R \rho\bigl(d(y,rz)\bigr)\,dr .
\]
It is continuous, positive for $\bar d<\epsilon/2$, and the same average is obtained by translating the first coordinate instead. Use (1) on $H$ for a continuous bump $\bar F$ supported on $\bar d<\epsilon/3$, and set
\[
       F(y,z)=\bar F(\bar y,\bar z)\,
                   \rho(d(y,z))/g(\bar y,\bar z)
\]
where $g>0$, and zero otherwise. The denominator is bounded away from zero on the compact support of $\bar F$, so $F$ is continuous. Its average in either independent $R$ endpoint is exactly $\bar F$. For any continuous starting weight $w$, every subsequential limit of the affine graph laws considered above therefore integrates $w(x)(F-\bar F)(y,z)$ to zero, with the quotient bump pulled back. By compactness and contradiction this difference goes to zero uniformly in $n$ as $k\to\infty$. Approximation in $L^1$ extends this to all weights (the starting marginal is always Haar). Apply the normalized property for $\bar F$ with the projected conditional expectation of the weight. This gives (1) on $K$. Thus it suffices to prove (1) for any compact group $H$ with an invariant closed normal abelian subgroup $M$ such that $A$ on $Q=H/M$ is equicontinuous for all signed powers.

## 3. Finite-dimensional observation of an abelian-by-equicontinuous group

Fix a compatible metric on $H$ and $\epsilon>0$. By Peter–Weyl and compactness choose a finite-dimensional unitary representation $\Pi$ of $H$ and a neighborhood $V$ of the identity in its image such that $\Pi(y^{-1}z)\in V$ implies $d(y,z)<\epsilon$. For example start with a sufficiently small identity neighborhood making left translates of its elements all stay within $\epsilon$.

The abelian group $M$ acts in $\Pi$ by finitely many weights, permuted by $H$. The kernel of this permutation action is open and normal, contains $M$, and descends to an open subgroup of $Q$. To see continuity directly, each stabilizer is closed since the weight spaces are closed in the representation; it has finite index and hence is open. Intersect all $A$-translates of that kernel on $Q$; this intersection is still open, since the equicontinuity assumption gives an identity neighborhood whose images under all signed powers are inside the original open kernel. Its preimage $H_0$ is an $A$-invariant open normal subgroup containing $M$ that preserves every weight space. Consequently $\Pi(M)$ is central in $L=\Pi(H_0)$, and every irreducible $\pi$ of the compact Lie group $L$, pulled back to $H_0$, is scalar, say $\lambda$, on $M$.

Let $q_0$ be the order of the finite permutation induced by $T$ on $H/H_0$. On a coset $g_C H_0$, write $x=g_C h$. The map $T^{q_0}$ becomes
\[
     S_C(h)=a_C \beta(h),\qquad \beta=A^{q_0}|_{H_0},
       \quad a_C=g_C^{-1}T^{q_0}(g_C)\in H_0 .
\]
For gaps divisible by $q_0$ and a start $n=q_0m+i$, $0\le i<q_0$, first shift the starting point by $T^i$ and use the pulled-back weight; there are only finitely many choices of $i$. It suffices to prove for these finitely many maps $S_C$ a simultaneous weighted limit of $\pi((S_C^m h)^{-1} S_C^{m+\ell}h)$, uniform in $m$, with $\ell=k/q_0$.

### 3.1 An infinite orbit on the abelian normal subgroup

If the scalar character $\lambda\in\widehat M$ has infinite $\beta^*$-orbit, multiplying $h$ on the right by $u\in M$ multiplies the indicated matrix by the scalar character
\[
        ((\beta^*)^{m+\ell}\lambda-(\beta^*)^m\lambda)(u).
\]
This follows from $S_C^m(hu)=S_C^m(h)\beta^m(u)$, valid for signed times, and from scalarity. By the cyclic Laurent-module lemma from the compact-abelian-affine companion, these characters leave every finite set uniformly in $m$ as $\ell\to\infty$ through suitable fixed multiples. The lemma is purely about an automorphism of an abelian group; it applies to the discrete dual of $M$ of arbitrary torsion type. The right-$M$ Fourier spectrum of a finite sum of matrix coefficients on $H_0$ is finite, since each restricted representation splits into finitely many characters. Average the test integral over $h\mapsto hu$ for Haar $u\in M$; for any such finite-spectral weight it is eventually exactly zero, uniformly in $m$. Approximation gives the same limit for every $L^1$ weight.

### 3.2 A finite orbit on the abelian normal subgroup

If $\lambda$ has a finite orbit, the projective representation $\pi_{\rm pr}:H_0/M\to PU(d)$ is well-defined. Choose a power $\beta^q$ that fixes $\lambda$ and is sufficiently uniformly close to the identity on the quotient $H_0/M$. Such positive powers among the multiples of the period exist by equicontinuity and the compact closure of the isometric powers. Two uniformly close homomorphisms from a compact group into $PU(d)$ are conjugate. For clarity, choose a bi-invariant Riemannian metric on $PU(d)$ and let the domain act on that group by $u\mapsto\rho_1(g)u\rho_0(g)^{-1}$. The orbit of $1$ is in an arbitrarily small ball. The Haar average squared distance to this orbit has a global minimizer within twice that ball radius by the triangle inequality. In a sufficiently small geodesically convex ball squared distance to every orbit point is strictly convex, so the global minimizer is unique and hence fixed by the isometries. It conjugates the two homomorphisms. The trivial $PU(1)$ case needs no argument.

Thus for some $U\in U(d)$ and a continuous scalar character $\chi$ of $H_0$,
\[
               \pi(\beta^qh)=\chi(h)\,U\pi(h)U^{-1}.                  \tag{3}
\]
The character is trivial on $M$ because the chosen power fixes $\lambda$. Its orbit under $\beta^q$ is finite: the quotient automorphisms are equicontinuous so the orbit is precompact in uniform norm, while distinct characters are separated in that norm. Replace $q$ by a further multiple using one full orbit, replace $U$ by the corresponding power, and replace $\chi$ by the product of those translates. The new character in (3) is invariant under the new $\beta^q$.

Write $S_C^q(h)=a\,\beta^q(h)$, $v=\pi(a)$ and $\eta=\chi(a)$ for this coset and this power. By induction on signed integers $t$ (the inverse recurrence gives the negative integers),
\[
     \pi(S_C^{qt}h)
       =\eta^{\binom t2}\chi(h)^t\,(vU)^t\pi(h)U^{-t}.
\]
For $\ell=qd$, change the start by a residue modulo $q$ and absorb this into one of finitely many shifted weights. The matrix of the endpoint displacement at a start $qt$ is
\[
  \eta^{td+\binom d2}\chi(h)^d\,
      U^t\pi(h)^{-1}(vU)^d\pi(h)U^{-t}U^{-d}.                         \tag{4}
\]
Force $U^d,(vU)^d$ to approach $I$ through their finitely many eigenangles. The matrix is then uniformly within $o(1)$ of the scalar part in (4), for all signed $t$ and all $h$. If $\chi$ has infinite order, $\chi^d$ escapes every finite set of one-dimensional irreducibles, and the weighted scalar integral tends to zero by Peter–Weyl. If $\chi$ has finite order $p$, force $d$ to be divisible by $2p$; then the scalar part is exactly $1$, also at signed starts.

The distinction just described equals periodicity of $\pi$ under pullback by $\beta$ as an $H_0$ representation. Finite order of $\chi$ immediately gives a periodic power in (3). Conversely if $\pi$ is periodic, restriction shows that $\lambda$ is periodic, and taking a power divisible by the period of $\pi$ and by $q$ makes $\chi^t\pi$ equivalent to $\pi$ for some $t>0$. Taking determinants gives $\chi^{td}=1$ with $d$ here the representation dimension. Thus the $\chi$ in (3) cannot have infinite order. This criterion does not depend on the affine multipliers $a_C$.

### 3.3 Common subsequence and normalized kernel

For a fixed finite collection of tested irreducibles there are only finitely many divisibility and phase requirements, over all the cosets. A condition on $\ell=k/q_0$ or on $d=k/(q_0q)$ is an ordinary Bohr condition on $k$: include the divisor as a rational frequency and divide the phase frequencies by that divisor. Enumerate $\widehat L$ and choose a successively later gap satisfying the first $j$ collections with phase accuracy tending to zero. This single subsequence works for all continuous tests on $L$, all weights, all starts, and all cosets. The normalization is independent of coset.

In fact the periodic representations in $\widehat L$ form a unital self-adjoint tensor class closed under constituents, even though $\beta$ need not descend to $L$: the period statement is about the pulled-back representations of $H_0$. Their common kernel $J$ is closed normal in $L$, and by Stone–Weierstrass they are exactly the irreducibles of $L/J$. Equations (3)–(4) and the infinite-orbit argument therefore say that the weighted limit of any continuous test of the displacement matrix is its Haar average on $J$ times the integral of the weight. This follows first for matrix coefficients, whose Haar averages on $J$ are the identity on $J$-trivial irreducibles and zero otherwise, and then by uniform approximation. Choose a continuous nonnegative $\phi$ on $L$ supported in $V\cap L$, positive near the identity, and normalized to have Haar integral one on $J$. Define $F(y,z)=\phi(\Pi(y^{-1}z))$ when $y,z$ have the same $H_0$ coset, and $F=0$ otherwise. Cosets are clopen so this is continuous. Good gap multiples preserve cosets, and the finite time-residue and coset arguments in §3 give exactly (1) on $H$. This completes the required nonabelian step.

## 4. Observable transfer and scope

As in the pronilsystem proof, for a positive-measure set of starting points $B$ and a tolerance $\delta>0$, choose a compact Lusin set $C$ for $f$ with $\mu(K\setminus C)<\mu(B)/4$. Choose the bump support narrow enough that two endpoints in $C$ in that support have observable distance $<\delta$. Apply (1) with starting weight $1_B$. The error from the first bad endpoint is at most the integral with weight $1_{K\setminus C}$ after changing variables to set the start to $0$; for the second bad endpoint the new start is $-k$. Both errors are bounded by $\mu(K\setminus C)+o(1)$, so a positive measure of $B$ returns within tolerance for every sufficiently late chosen gap. This contradicts any positive-measure $B$ of eventual avoidance. Use countably many tolerances. The finite-products and inverse-limit arguments are identical to the earlier companion since we have the same uniform exact normalization.

Prior: the underlying question is Boshernitzan's Problem 6.1 in Boshernitzan–Glasner, [*On two recurrence problems*](https://arxiv.org/abs/0902.3931), Fundamenta Mathematicae **206** (2009), 113–138. Theorem 6.4 there is topological. The use of Peter–Weyl and periodic irreducibles in ordinary compact group mixing is classical, as are group graph-joining laws; Kitchens–Schmidt [*Automorphisms of compact groups*](https://doi.org/10.1017/S0143385700005290) is background. Aoki's [Astérisque 40 outline](https://numdam.org/item/AST_1976__40__5_0.pdf) actually proves the ergodic abelian Bernoulli result and mentions a nonabelian argument at the end; this draft neither assumes it nor claims any statement about Bernoulli structure. The candidate concerns a weighted moving-gap law for all Haar affine systems, with no ergodicity, finite-dimensionality or entropy condition. Targeted searches did not locate that law in nonabelian compact groups; priority provisional. Its only imported new manuscript input is the cyclic abelian Laurent-module escape lemma, which has already passed independent cold audit.
