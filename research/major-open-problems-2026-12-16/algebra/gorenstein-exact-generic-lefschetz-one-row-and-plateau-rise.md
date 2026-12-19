# Exact one-row generic Lefschetz data of Gorenstein Hilbert functions

Research manuscript, 19 December 2026 UTC. Necessity is in characteristic zero or characteristic \(>e\); the displayed attaining algebras and their indicated ranks are defined over every field.

Let \(A\) be standard graded Artinian Gorenstein of socle degree \(e\), \(h_\ell=\dim A_\ell\), \(i\ge1\), and \(1\le t\le\lceil e/2\rceil-i\). Put \(D=e-i,\ H=e-2i,\ m=D-t+1\). Only \(n=h_i\ge1\) is fixed. For a general linear form \(P\), write \(q_a=\dim\ker(P^a:A_i\to A_{i+a})\) for \(0\le a\le t\). Generic rank means geometric generic rank, equivalently rank over a rational function field in the coefficients of \(P\).

**Theorem.** A proposed integer sequence \(0=q_0\le q_1\le\cdots\le q_t\) occurs if and only if the following criterion holds. Set \(x_{D+1-a}=q_a-q_{a-1}\) for \(a=1,\ldots,t\). These entries, in degrees \(m,\ldots,D\), must satisfy adjacent Macaulay growth. For \(0\le l\le m\) write \(\theta_l(s)\) for the degree-\(l\) lower-shadow count of the first \(s\) degree-\(m\) colex monomials, including \(\theta_m(s)=s\) and \(\theta_l(0)=0\). For \(l<m\) set \(x_l=\theta_l(x_m)\). The remaining criterion is
\[
                  C=\sum_{l=0}^D x_l+\sum_{l=0}^i x_l\le n.                \tag{1}
\]
Moreover, conditional on this **whole** nullity profile and \(h_i=n\), the least values of the target Hilbert entries, attained simultaneously, are exactly
\[
                    h_{i+a}^{\min}=n-q_a+\sum_{l=i+1}^{i+a}\theta_l(x_m),
                    \qquad 1\le a\le t.                                  \tag{2}
\]
Here \(i+t\le m\); at the odd central crossing, \(i+t=m=\lceil e/2\rceil\), the last two values of (2) agree, as required by symmetry. The theorem does not prescribe several source rows or the full graded Jordan matrix at once.

This is a fixed-source rank-profile consequence and extension of the single-pencil method in [Kiwi R401, §§2–5](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md). R401 optimizes a pair of Hilbert entries; it does not prescribe the generic kernel data or hold them fixed while minimizing all target dimensions. We explicitly reuse its contraction lemma, the isotropic Taylor calculation and the classical Perazzo/trivial-extension framework; the proof below spells out the altered numerical and exact-rank steps. No novelty is claimed for Macaulay's theorem, the mixed-Hessian interpretation of Lefschetz ranks (see [Gondim–Zappalà](https://doi.org/10.1016/j.jpaa.2019.01.008)), or adding independent pure powers ([Migliore–Zanello, Lemma 2.4](https://academicweb.nd.edu/~jmiglior/MZ4.pdf#page=4)). Their Theorems 3.1 and 3.4 establish ordinary existence of unimodal non-SI vectors in broad regimes; the conditional thresholds below concern a different specified triple, not the unrestricted SI question.

Prior global comparison: [Boij–Migliore–Miró-Roig–Nagel, Theorem 4.1 and Remark 4.2](https://arxiv.org/abs/2406.17943) proved the sharp global weak Lefschetz guarantee at Sperner number at most \(e+1\), and failure at \(e+2\). The first-nullity cost here recovers that guarantee; the new claims concern the joint fixed-source rank profile and the pinned plateau-rise threshold.

## 1. Kernel chain and shared cost

Work over an algebraic closure for generic choices. Use the socle pairing to identify \(A_l\) with symmetric \((e-l)\)-linear forms on \(V=A_1\), with multiplication by \(X\in V\) corresponding to contraction. For a general \(P\), set \(U_a=\ker(P^a:A_i\to A_{i+a})\) and \(R_a=P^{a-1}U_a\) through \(a=H\), with \(U_0=0\). Then \(\dim R_a=\dim U_a-\dim U_{a-1}\). Differentiating a local rational section \(P^a u(P)=0\) gives \(P^a \partial_Zu=-a Z P^{a-1}u\), so
\[
                             R_a V\subset R_{a+1}\qquad(a<H).             \tag{3}
\]
Such sections through any kernel value exist on the constant-rank open set. If \(q_t>0\), then \(R_t\ne0\): if \(R_t=0\), (3) and the absence of socle below degree \(e\) recursively give all \(R_a=0\) for \(a\le t\). The high entries \(x_m,\ldots,x_D\) come from the graded inverse space consisting of \(R_1,\ldots,R_t\) and the lower contractions of \(R_t\); (3) proves their Macaulay growth. If \(q_t=0\), the necessity in (1) is trivial and (2) follows from injectivity. Henceforth take \(q_t>0\) and let \(R=R_t\).

For general \(X\in V\), write \(z_l=\dim R X^{m-l}\) for \(0\le l\le m\), and \(z_l=x_l\) for \(l\ge m\). The lower \(z_l\) satisfy Macaulay growth by the contraction lemma of R401 §2: put \(T_l=RX^{m-l}\) and \(K_l=\ker(X:T_l\to T_{l-1})\) with \(T_{-1}=0\). The maps are surjective, \(z_0=1\) by polarization, and \(K_{l+1}V\subset K_l\) follows by differentiating \(X^{m-l}g(X)=0\) through local rational sections \(g(X)\) in \(R\); the coefficient \(m-l\) is invertible. Thus \(z_l-z_{l-1}\) is the Hilbert function of an inverse system, and adjoining a free variable gives the cumulative \(z_l\). Consequently \(z_l\ge\theta_l(x_m)\) for \(l<m\), by downward inversion of Macaulay growth.

The rank of the symmetric pairing \(B=P^H:A_i\to A_{e-i}\) has radical \(U_H\); (3) gives
\[
                  \dim U_H\ge\sum_{l=i+1}^D z_l.                          \tag{4}
\]
Indeed \(R_a\supset R_t V^{a-t}\) for \(a>t\), and the last of these has contraction degree \(m-(H-t)=i+1\). Follow the rational sections of \(U_t\) on the same line \(P+sX\). If \(u(s)\) and \(v(w)\) are two such sections, regular at zero, expand
\((w-s)^H P^H=(w(P+sX)-s(P+wX))^H\).
Every term kills either \(u(s)\) or \(v(w)\), because \(H\ge 2t-1\). Therefore all Taylor coefficients of these sections span a totally isotropic subspace \(L\) for \(B\), and \(\operatorname{rank} B\ge2\dim BL\). This allows \(t=\lceil e/2\rceil-i\), including the odd middle crossing.

If \(u_b\) denotes the coefficient at order \(b\), expansion by \(P=(P+sX)-sX\) yields
\[
       P^{t-1+b}u_b=(-1)^b\binom{t-1+b}{b}X^bP^{t-1}u_0,\qquad
       P^{t+b}u_b=0.                                                       \tag{5}
\]
Terms with at least \(t\) factors \(P+sX\) vanish; the first equality then has exactly \(b\) factors \(sX\) in order \(b\), and the second would need \(b+1\). In succession take \(b=H-t+1+k\) for \(k=0,\ldots,i\). On the images \(Bu_b\), multiplication by \(P^k\) kills all earlier orders in this succession by (5), and the current images span a copy of \(RX^{m-i+k}\), of dimension \(z_{i-k}\). The binomial coefficients are nonzero and \(u_0\) can be arbitrary in \(U_t\). Thus \(\dim BL\ge\sum_{l=0}^i z_l\). With (4) this proves \(n\ge\sum_{l=0}^D z_l+\sum_{l=0}^i z_l\), hence (1).

## 2. All conditional Hilbert lower bounds use the same \(R_t\)

For \(1\le a\le t\), in the dual degree \(D-a=e-i-a\) the space
\[
              K_a=P^{t-a}U_t A_{H-t}
\]
is killed by \(P^a\). Hence it is orthogonal to \(P^a A_i\) under the socle pairing, giving \(h_{i+a}\ge n-q_a+\dim K_a\). Filter \(K_a\) by \(P^{t-a+b}U_t A_{H-t-b}\), for \(0\le b<a\). Multiplication by \(P^{a-1-b}\) kills the next term and maps the current one onto \(R_t A_{H-t-b}\). At the final term there is no need to define an extra factor of negative degree; \(H-t-(a-1)\ge0\). The image dimension is at least \(\dim R_t X^{H-t-b}=z_{i+1+b}\). Summing proves (2) as a lower bound.

## 3. One monomial model attains the whole profile and every lower bound

The merged sequence \(x_0,\ldots,x_D\) in the theorem is an \(O\)-sequence if positive (Macaulay's criterion, since its low part is a colex shadow and the high growth holds). Choose a finite monomial order ideal \(\mathcal T\) in variables \(u_1,u_2,\ldots\) with exactly \(x_l\) degree-\(l\) monomials. Homogenize every member \(u^\alpha\in\mathcal T\) to \(T_\alpha=y^{D-|\alpha|}u^\alpha\). For each \(\alpha\) take a separate variable \(Z_\alpha\). Use as divided-power inverse generator
\[
             \mathcal F=\sum_{\alpha\in\mathcal T} Z_\alpha\, T_\alpha^{+}
                                    +\sum_{s=1}^{n-C} w_s^{[e]},           \tag{6}
\]
where \(T_\alpha^{+}\) has \(y\)-exponent raised by \(i-1\) relative to \(T_\alpha\); all monomial entries in (6) are divided-power symbols (the shift is an exponent operation, not a factorial multiplication). For the zero profile use \(n\) pure powers.

For \(l\le D\), the degree-\(l\) divisors of the shifted caps \(T_\alpha^{+}\) are exactly the homogenizations to degree \(l\) of the members of \(\mathcal T\) of weight at most \(l\). For necessity drop the \(y\) exponent and use downward closure, and for sufficiency extend by \(y\) using that same member's cap. Denote this count by \(p_l=\sum_{j=0}^l x_j\). As spaces of derivatives (at any rank \(i\le l\le D\)), the pure old-variable sector of \(A_l\), from operators containing one \(Z_\alpha\)-derivative, has dimension \(p_{e-l}\). Its quotient has the independent old-operator images with one \(Z_\alpha\) factor, of dimension \(p_l\), as well as an independent fresh pure-power sector of dimension \(n-C\). The old images are independent because for each fixed \(\alpha\), distinct surviving monomial operators give distinct coefficient monomials. Operators involving two \(Z_\alpha\)'s give zero.

For every \(a\le t\), on the pure old-variable sector the rank of \(P^a\) attains \(p_{D-a}\) at \(\partial_y\), since every permitted target divisor can be extended by \(y^a\) in degree \(D\). On the \(Z\)-linear quotient its old part is injective at \(\partial_y\), since every old operator allowed at degree \(i\) extends by \(y^a\) to an allowed one at degree \(i+a\). Both rank conditions hold simultaneously for a general \(P\). If fresh powers are present choose \(\partial_y+\sum_s\partial_{w_s}\) for the simultaneous specialization, so their maps too are injective. For general \(P\), the pure-sector upper bound \(p_{D-a}\) is intrinsic, since this sector maps within the pure old sector. The quotient is injective, so the exact nullity is \(p_D-p_{D-a}=q_a\). Also
\[
             h_{i+a}=p_{i+a}+p_{D-a}+n-C
                      =n-q_a+\sum_{l=i+1}^{i+a}x_l.
\]
At these indices \(x_l=\theta_l(x_m)\), giving (2) simultaneously. For instance \(e=9,i=1,t=4\), the monomials \(1,u,\ldots,u^8,v,uv,\ldots,u^5v\) give \(n=18\), nullities \((1,2,4,6)\), and target entries \((19,20,20,20)\); the final map crosses the two equal middle dimensions.

## 4. A sharp three-Hilbert-entry slice: a plateau followed by a rise

Let \(e\ge2i+4\). Then
\[
              h_i=h_{i+1}=n<h_{i+2}
        \quad\text{is possible if and only if}\quad
              n\ge (i+2)(e-i+1).                                         \tag{7}
\]
It is possible at every such \(n\) with \(h_{i+2}=n+1\) in a unimodal Hilbert function. Thus this pin is strictly stronger than mere pairwise projection and furnishes an exact slice of the early Stanley–Iarrobino obstruction.

For necessity take \(q=\dim\ker(P:A_i\to A_{i+1})\), \(R=U_1\). The linear quotient \(A/(P)\) has entry \(q\) in degree \(i+1\); its entry at \(i+2\) is at most \(F_{i+1}(q)\), the Macaulay successor. Since \(RV\subseteq\ker(P:A_{i+1}\to A_{i+2})\), the positive increase is at most \(F_{i+1}(q)-\dim RV\). For \(q\le i+1\), \(F_{i+1}(q)=q\) and \(\dim RV\ge q\), because the top two entries of the inverse system generated by \(R\) are in degrees \(D-1,D\) with \(D-1\ge i+1\), where all numbers at most \(q\) have constant Macaulay successor. Thus \(q\ge i+2\). Apply (1) with \(t=1\): \(\theta_l(q)\ge\min(l+1,i+2)\) because a number \(\le l\) cannot increase to a larger number by subsequent Macaulay steps. Summing both parts of (1) gives (7).

For attainment set \(p=i+2\) and take all ternary caps of degree \(D\) in \(y,u,v\) with \(v\)-exponent at most \(p-1\), as in (6). Before the fresh pure powers add \(v^{[e]}\) to the inverse generator. The divisor count in degree \(l\ge i=p-2\) is \(p(l+1)-\binom p2\), so the unperturbed \(h_l\) equals \(n_0=p(e-i+1)\) for \(i\le l\le e-i\). At \(l\le i+1\) every monomial old operator is already supported in the \(Z\)-linear block, so the added pure term changes no rank. At \(l=i+2\) the only previously missing operator is \(v^{i+2}\); on the pure term it produces \(v^{[e-i-2]}\), outside the pure old capped subspace. This adds exactly one. More generally the addition raises precisely the ranks \(i+2\le l\le e-i-2\), with the same argument for the only unsupported operator acting on \(v^{[e]}\), namely \(v^l\). In ranks \(1\le l<i\), the unperturbed Hilbert entry is \(M+\binom{l+2}{2}\), where \(M\) is the number of degree-\(D\) caps: the pure-old derivatives there correspond to monomials of degree \(e-l\) with mandatory \(y\)-exponent \(i-l\) and cap \(v\le i+1\). Hence the first half is nondecreasing. Add fresh pure powers to hit arbitrary \(n\ge n_0\). Everything in this construction is contraction of the specified divided-power symbols, giving the same ranks in every characteristic.

For \(e\ge3i+3\), an increase of at least two at this pin requires
\[
 n\ge (2i+3)(e-i+1)-\binom{2i+3}{2}+\binom{i+2}{2}.
\]
Indeed \(q\le2i+2\) has \(\dim RV\ge q\) since \(D-1\ge2i+2\), and \(F_{i+1}(q)-q\le1\) by its one initial nontrivial binomial (the remainder is \(\le i\)). Thus \(q\ge2i+3\); sum \(\min(l+1,2i+3)\) in (1). From the threshold in (7) up to this second bound the possible **nonnegative** increments are exactly 0 and 1 (omit or retain \(v^{[e]}\)); no assertion about negative increments is made. For example \(i=1\) gives first threshold \(3e\), second bound \(5e-7\), and the sextic example \((1,18,18,19,18,18,1)\).
