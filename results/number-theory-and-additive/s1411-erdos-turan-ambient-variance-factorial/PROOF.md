# Ambient variance for additive bases: a strict oscillation gap, and factorial constants in every order

Fix an integer \(h\ge2\). For \(A\subseteq\mathbf N_0\) put \(F(z)=\sum_{a\in A}z^a\) and
\[
 R(n)=[z^n]F(z)^h,\qquad
 M(t)=F(e^{-2t}),\qquad S(t)=M(t)^h=\sum_n R(n)e^{-2tn}.
\]
Thus representations are ordered and repetitions are allowed. The following constants are convenient, not asserted optimal:
\[
 c_2=1+10^{-9},\qquad c_h=h!-\lfloor h/2\rfloor!\lceil h/2\rceil!\quad(h\ge3).
\]

**Theorem 1 (residual energy).** Suppose \(S(t)\asymp 1/t\) as \(t\downarrow0\). For each Besicovitch square-mean almost periodic sequence \(b_n\) (in particular every periodic sequence, including constants),
\[
 \limsup_{t\downarrow0}
 \frac{\sum_n|R(n)-b_n|^2 e^{-2tn}}{S(t)}
 \ \ge\ c_h,\qquad
 \limsup_{N\to\infty}
 \frac{\sum_{n\le N}|R(n)-b_n|^2}{\sum_{n\le N}R(n)}
 \ \ge\ c_h. \tag{1}
\]
For \(h\ge3\) the *limsup* in the **Abel** assertion can be replaced by *liminf*. No such assertion is needed for ordinary prefixes. Here square-mean almost periodic means approximable by finite trigonometric sequences in the seminorm
\(\limsup_N (N^{-1}\sum_{n<N}|\cdot|^2)^{1/2}\).

**Theorem 2 (finite prefixes).** Given \(h\ge2\), fixed \(0<a\le b<\infty\), and \(B<\infty\), if
\[
 (\sqrt b-\sqrt a)^2<c_h, \tag{2}
\]
there are \(\kappa>0,N_0\) such that whenever \(N\ge N_0\) and \(R(n)\le B\) on \(0\le n\le N\), at least \(\kappa N\) of those integers have \(R(n)\notin[a,b]\). The same holds for finitely many residue-dependent bands with all endpoints positive and the maximum squared gap strictly below \(c_h\).

In addition to the self-contained constants above, using Jana Hesse’s random-analytic-field estimate as an external input, one may take \(c_2=1.0937128\) in Theorem 2 and also in Theorem 1 when \(\liminf_{t\downarrow0}(1-e^{-2t})S(t)\ge 0.274\). See Section 5.

In particular, for a bounded-representation asymptotic basis of order \(h\ge2\), a set of **positive lower natural density** has at least \(4h!\) ordered representations, in fact at least four distinct unordered representations with no repeated summands. Indeed \(|A\cap[0,N]|^h\le\sum_{n\le hN}R(n)=O(N)\), so only \(O(N^{1-1/h})\) sums up to \(N\) have a representation with repetitions. Outside these the representations come in multiples of \(h!\); apply Theorem 2 to \([h!,3h!]\), since \(4-2\sqrt3<2/3\le c_h/h!\) for \(h\ge3\) and \(2(4-2\sqrt3)<1.0937128\) for \(h=2\). Accordingly \(\limsup R\ge4h!\) for **every** order-\(h\) asymptotic basis, the unbounded case being immediate.

In order two, writing \(E=\mathbf N_0\setminus(A+A)\), one obtains
\[
 \limsup R\le5 \quad\Longrightarrow\quad
 \overline d(E)\ \ge\ 1-\frac{(6-c_2)^2}{32}>\frac7{32}. \tag{3}
\]
This breaks a one-parameter density threshold but is **weaker than Hesse's prior theorem** (see Section 6). It is included only to illustrate the elementary multiscale argument, not as a new record or a proof of the Erdős–Turán conjecture. The main analytic feature is the strict gain independent of band size, center and implicit growth constants. The large-order deficit from \(h!\) in (1) is only a reciprocal central binomial coefficient in relative terms.

## 1. Normalizations and angular models

All angular integrals use probability measure. Write \(z=e^{-t+i\theta}\), \(Z=F(z)/\sqrt{M(t)}\), \(u=|Z|^2\), \(p=2/h\), \(C(z)=\sum b_n z^n\). Then
\[
 \int u=1,\quad
 V(t)=\frac{\sum_n|R(n)-b_n|^2 e^{-2tn}}{S(t)}
       =\int \left|Z^h-\frac{C(z)}{\sqrt{S(t)}}\right|^2.
\]
We will use
\[
 \int |C(z)|^2=O(S(t)),\qquad
 \int |C(z)|^p=o(M(t)). \tag{4}
\]
These follow for trigonometric sequences, since each frequency gives a geometric kernel with \(L^1\) norm \(O(\log(2/t))\). For Besicovitch approximation, Parseval and summation by parts bound the squared \(L^2\) error by \((\epsilon^2+o(1))/(1-e^{-2t})\) if the approximant has error seminorm below \(\epsilon\). Use \(L^p\) controlled by \(L^2\) and \(|v+w|^p\le |v|^p+|w|^p\), then let \(\epsilon\downarrow0\). Finiteness of the generating series inside the disk follows from the square-mean bound on its coefficients. In fact (4) alone suffices under the stated growth.

The second inequality in (1) follows from the first by summation by parts: if all sufficiently large prefix ratios are at most \(c'<c_h\), multiply the prefix inequalities by \((1-r)r^N\), \(r=e^{-2t}\), and sum, at cost \(O(1)/S(t)=o(1)\).

## 2. Higher orders: disjoint collisions and cancellation of contractions

Take any sequence of scales \(t\) with \(M(t)\to\infty\), (4) and \(V(t)=O(1)\); no conclusion is needed at divergent residuals. Then \(\int u^h=O(1)\). For \(0\le i,j\) define the polynomials
\[
 W_{i,j}(Z)=\sum_{\ell=0}^{\min(i,j)}(-1)^\ell
 \binom i\ell\binom j\ell \ell!\,Z^{i-\ell}\overline Z^{j-\ell}.
\]
Equivalently this is the signed sum over partial matchings between \(i\) positive and \(j\) negative labeled slots; unmatched slots contribute \(Z\) or \(\bar Z\). We claim
\[
 \int W_{k,k}(Z)\ge-o(1)\qquad(0\le k\le h). \tag{5}
\]
Indeed by the \(L^{2h}\) bound on \(F(z)/\sqrt M\), and by angular orthogonality and coefficient positivity,
\(\|F(z^2)\|_{2h}\le\|F(z)\|_{2h}=O(\sqrt M)\).
The contribution to \(F(z)^k\) from tuples with an internal repetition has \(L^2\)-norm \(O(M^{(k-1)/2})\): coefficientwise it is bounded by
\(\binom k2 F(z^2)F(z)^{k-2}\), whose \(L^2\) norm has this bound by Hölder. Thus after dividing by \(M^k\), collisions between two ordered \(k\)-tuples having equal sum but an internal repetition on either side contribute \(O(M^{-1/2})\) by Cauchy–Schwarz. Here a collision has weight \(e^{-t(\sum a_i+\sum b_i)}\).

For tuples without internal repetitions, edges joining equal terms on opposite sides form a matching. Inclusion-exclusion for the absence of these edges gives exactly \(\int W_{k,k}\), up to \(o(1)\): for a prescribed partial matching of \(\ell\) edges, first allow arbitrary tuples, assigning each matched pair an independent common value with total weight \(M\); the remaining positions contribute \(\int |F|^{2(k-\ell)}\). Reintroducing the no-internal-repetitions condition changes this by at most the repeated-tuple error above after normalization. The resulting disjoint collision count is nonnegative. This proves (5).

Put \(a=\lfloor h/2\rfloor,\ b=h-a\) in this section only. The polynomial
\[
 P(u)=u^h-|W_{a,b}(Z)|^2
\]
is a nonnegative linear combination of the \(W_{k,k}\), \(k<h\), with coefficient \(h!-a!b!\) on \(W_{0,0}=1\). Indeed \(u^h\) expands as the sum over all partial matchings between \(h\) positive and \(h\) negative slots of \(W\) on the unmatched slots. This is just binomial inversion on the subsets of each matching. With slots divided into blocks of types \((a,b),(b,a)\), the product \(W_{a,b}W_{b,a}\) expands the same way, but permits only matchings **across** blocks: when expanded into monomials, matchings containing a cross-edge cancel by summing over its two possible stages. The empty matching cancels in the difference; of \(h!\) complete matchings, precisely \(a!b!\) use only cross-edges. This proves the assertion and \(\int P(u)\ge c_h-o(1)\).

By (4) the set \(|C|/\sqrt S>\epsilon\) has angular measure \(o(1)\) for any fixed \(\epsilon>0\). On that set \(\int |P(u)|=o(1)\) by Hölder, since its degree is at most \(h-1\). On the complement,
\[
 V(t)\ge\int_{\rm comp} u^h-O(\epsilon)
 \ \ge\int_{\rm comp} P(u)-O(\epsilon)
 \ \ge c_h-o(1)-O(\epsilon)
\]
using \(\int u^h=O(1)\). Let \(\epsilon\downarrow0\). This proves the Abel claim of (1) when \(h\ge3\).

## 3. Strict gain over the order-two Cauchy–Schwarz barrier

We record first a local analytic discrepancy estimate. Let \(D\) be the disk with center \(1/2\) and radius \(7/4\). Suppose \(w(x)>0\) is smooth on \([-5/4,9/4]\), \(e^{-1}\le w\le e\), and \(\ell=\log w\) convex, with
\[
 \ell(-1)-\tfrac32\ell(0)+\tfrac12\ell(2)\ge\tfrac14.
\]
Every holomorphic \(g\) on a neighborhood of \(\bar D\) satisfies
\[
 E:=\fint_D(|g(\zeta)|-w(\Re\zeta))^2\,dA(\zeta)>10^{-8}. \tag{6}
\]
To see this suppose otherwise. On every disk of radius \(0.15\) centered in the concentric closed disk \(D_0\) of radius \(r=1.6\), the mean square root of \(|g|^2\) is at most \(e+(1.75/0.15)\sqrt E<3\). On such a disk the power series \(g=\sum c_j z^j\) in centered, radius-normalized coordinates has \(\sum |c_j|^2/(j+1)<9\). At relative radius at most \(0.02\), Cauchy–Schwarz bounds \(|g-g(0)|\) in those coordinates by
\[
 3\sqrt{(1-0.02^2)^{-2}-1}<0.09.
\]
If at any such center \(|g|\le0.1\), the discrepancy throughout a disk of radius \(0.003\) is at least \(0.17\), forcing \(E\ge0.17^2(0.003/1.75)^2>10^{-8}\). Hence \(\log|g|\) is harmonic throughout \(D_0\), and \(|\ell-\log|g||\le10\,|w-|g||\).

With \(\phi=(r^2-|\zeta-1/2|^2)^2\) on \(D_0\), both boundary value and normal derivative vanish. As \(\|\Delta\phi\|_2=8r^3\sqrt{\pi/3}\), integration by parts gives
\[
 \int_{D_0}\phi\,\ell''(x)\,dA
 \le 10(7/4)\sqrt{\pi E}\,8r^3\sqrt{\pi/3}<0.11.
\]
On the other hand write \(\Lambda(x)=1+x\) on \([-1,0]\) and \(1-x/2\) on \([0,2]\). Then \(\int_{-1}^2\Lambda\ell''\ge1/4\). For each such \(x\), set \(d=\min(x+1,2-x)\ge\Lambda(x)\). The vertical integral of \(\phi\) is
\[
 \frac{16}{15}\left(0.31+3d-d^2\right)^{5/2}
 \ \ge \frac{16}{15}\cdot\frac52\cdot0.31^{3/2}\cdot1.5d>0.6\Lambda(x)
\]
in the interior, since \(d\le1.5\). Thus the left side exceeds \(0.15\), a contradiction. This proves (6).

### Selecting a nonflat disk without knowing the growth constants

Suppose \(S(t)\) is strictly decreasing with convex logarithm on a real interval \([u,v]\subset(0,\infty)\), where \(c/t\le S(t)\le C/t\) for two fixed positive constants. If \(v/u\) is sufficiently large in terms of \(c,C\), there exist consecutive levels
\(\log S(t_k)=k\) with
\[
 d_k=t_k-t_{k+1},\qquad
 d_{j-1}\ge2d_j,\qquad d_{j+1}\ge d_j/4. \tag{7}
\]
In fact the number of available consecutive integer levels tends to infinity with \(v/u\). By monotonicity and convexity the \(d_k\) are nonincreasing (the decreasing inverse of a strictly decreasing convex function is convex). We have \(ce^{-k}\le t_k\le Ce^{-k}\), and if \(m\) is fixed with \(Ce^{-m}\le c/2\), then, omitting only the last \(m\) levels,
\[
 \frac{c}{2m}e^{-k}\le d_k\le Ce^{-k}
\]
by summing the next \(m\) differences. Therefore neither the inequalities \(d_{k-1}<2d_k\) nor the inequalities \(d_k<d_{k-1}/4\) can hold for more than a bounded run, as \(2<e<4\). Choose a first index with the first inequality of (7) well inside the available levels. If the second fails, advance one step; the new first inequality holds automatically, and a long run of these failures is impossible. This proves (7).

On this disk define \(s(x)=t_j+d_j x\), \(w(x)=\sqrt{S(s(x))/S(t_j)}\). Then \(s(x)\in[u,v]\) on \([-5/4,9/4]\), provided the chosen levels include \(j-2,\ldots,j+2\): indeed \(t_{j+2}\le s(-5/4)\) by (7), and \(t_{j-2}\ge s(9/4)\) by the first inequality and monotonicity of the differences. Consequently \(e^{-1}\le w\le e\). Also \(\log w(-1)=1/2,\ \log w(0)=0,\ \log w(2)\ge-1/2\) by (7) and monotonicity of \(S\). Its logarithm is convex. Thus (6) applies.

### Application

For \(h=2\) let \(G(z)=F(z)^2-C(z)\). By (4), \(\int|G|/\sqrt S=1+o(1)\), since \(\int |F|^2=M=\sqrt S\). Hence if \(V(t)\le c_2+o(1)\) uniformly on a sequence of windows \([u,v]\) with \(v\to0\), \(v/u\to\infty\) and the same growth bounds, then uniformly there
\[
 \int (|G|/\sqrt S-1)^2\le10^{-9}+o(1).
\]
Our \(S\) has convex logarithm by Hölder and is strictly decreasing unless \(A\subseteq\{0\}\), excluded by the growth assumption on long windows. Select levels as above. Apply (6) for each angle \(\theta\) to
\[
 g_\theta(\zeta)=
 \frac{G(\exp(-t_j-d_j\zeta+i\theta))}{\sqrt{S(t_j)}}.
\]
Averaging over angles and interchanging the integrals, angular translation invariance and \(w^2\le e^2\) bound the mean of \(E\) by \(e^2(10^{-9}+o(1))<10^{-8}\). This contradiction establishes (1), with a strict Abel gain for \(h=2\).

## 4. Finite prefixes and the density bound

If Theorem 2 failed, there would be arbitrarily large \(N\) with at most \(m_N=o(N)\) exceptions. Crop each \(A\) to \([0,N/h]\). Its new \(R\) agrees through \(\lfloor N/h\rfloor\), vanishes past \(N\), and is everywhere bounded by \(B\). For \(L=(N/(m_N+1))^{1/3}\to\infty\), take
\[
                 L/N\le t\le L^2/N.
\]
Uniformly there \(t\,m_N=o(1)\), \(t\to0\), and \(e^{-2tN/h}=o(1)\). Thus \(S(t)\asymp1/t\) with fixed constants. With \(b_n\) the geometric mean of the two band endpoints (residue-dependent if applicable), the pointwise inequality
\((R-b_n)^2\le(\sqrt b-\sqrt a)^2 R\) on the corresponding band gives
\[
 V(t)\le \max_{\rm bands}(\sqrt b-\sqrt a)^2+o(1),
\]
since the bounded missing terms beyond the crop and all exceptions have weight \(o(1/t)\). The trigonometric model bounds (4) are uniform here. Section 2 for \(h\ge3\), or the long-window argument in Section 3 for \(h=2\), gives the desired contradiction.

For (3) assume \(\overline d(E)<1\), else there is nothing to show. The lower density of represented integers gives \(S(t)\gg 1/t\) by counting those up to \(1/t\); the upper bound follows from boundedness. Also \(|A\cap[0,N]|=O(\sqrt N)\), so the odd representation levels, occurring only on \(2A\), have zero Abel density. Use the Abel assertion of (1) with center \(\lambda=(6-c_2)/2\) and a sequence realizing the limit superior; pass to a subsequence on which the distribution of \(R(n)\) under weights \((1-e^{-2t})e^{-2tn}\) tends to a law on \(\{0,2,4\}\). For a random variable \(X\) with this law,
\[
 0\le \mathbf E[(X-\lambda)^2-c_2 X]
      =\lambda^2-8\mathbf P(X>0).
\]
The limiting mass at zero is at most the upper natural density of \(E\), by summation by parts. This proves (3).

## 5. Order-two stronger version, using Hesse

This section is an application of Jana Hesse, [On representation counts of asymptotic additive bases of order two, §6, (6.1)](https://github.com/azxer-gif/erdos-turan-lower-bound-8/blob/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf), not an independent proof of her numerical constant. Her input is: if a random analytic function \(X\) on the right half-plane has law invariant under both \(X(w)\mapsto X(w+iy)\) and \(X(w)\mapsto c^{1/4}X(cw)\), \(y\in\mathbf R,c>0\), then
\[
 \mathbf E|X(1)|^4\ge\kappa_{\rm opt}(\mathbf E|X(1)|^2)^2,\qquad
 \kappa_{\rm opt}>1.0937128=:\kappa.
\]
We apply this to moving finite-prefix windows and allow square-mean almost periodic models rather than only fixed representation levels.

Suppose along a sequence of windows as in Section 3 that \(m(t)=(1-e^{-2t})S(t)\) is bounded above, bounded below by \(0.274-o(1)\), and \(V(t)\le\kappa+o(1)\), all uniformly. The model \(b_n\) is fixed. Apart from (4) we need only convergence of \(\mu_t=(1-e^{-2t})\sum b_ne^{-2tn}\) to a constant \(\mu\), immediate for trigonometric sequences and then by the square-mean approximation. Restrict the log-coordinate to the middle half of each window (thus every fixed multiplicative rescaling eventually stays in the original window). Use independent uniform log-scale \(t\) there and uniform angle \(\theta\); denote log-scale averages by brackets.

Define the random analytic functions
\[
 X_{t,\theta}(w)=(2t)^{1/4}F(e^{-tw+i\theta}).
\]
On each compact subregion their pointwise fourth moments are bounded uniformly: at \(\Re w=x\) the angular integral is \(2t\int |F(e^{-tx+i\theta})|^4\), which is \(O(tS(tx))=O(1/x)\) by the residual and model bounds. The submean inequality on disks within a larger compact then bounds the expected fourth power of the supremum on every compact. Markov's inequality, a summably weighted compact exhaustion and Montel's theorem give tightness in the compact-open topology. Pass to a distributional limit \(X\). Vertical translations preserve the laws exactly by angular invariance, and fixed dilations in the stated normalized action change the laws by vanishing total variation by the diverging log-window length. Thus \(X\) meets the invariance hypotheses. By uniform integrability of the squares and Parseval,
\[
 \mathbf E|X(1)|^2=\lim\langle \sqrt m\rangle.
\]
Pass further as needed so all bounded scalar averages below converge.

With \(z=e^{-t+i\theta}\), the geometric-kernel projection of \(F(z)^2-C(z)\) is \((m(t)-\mu_t)/(1-z)\) by angular orthogonality. Consequently
\[
 Y_{t,\theta}=(2t)^{1/2}\left(F(z)^2-C(z)-\frac{m(t)-\mu_t}{1-z}\right)
\]
has expected square modulus
\[
 \left\langle \frac{2t}{1-e^{-2t}}\left(m(t)V(t)-|m(t)-\mu_t|^2\right)\right\rangle .
\]
By (4) for \(p=1\) and the geometric kernel \(L^1\) estimate, \(Y_{t,\theta}-X_{t,\theta}(1)^2\to0\) in probability. Hence, by lower semicontinuity of the second moment,
\[
 \kappa_{\rm opt}\lim\langle\sqrt m\rangle^2
 \le\mathbf E|X(1)|^4
 \le\lim\left(\kappa\langle m\rangle-\langle|m-\mu|^2\rangle\right).
\]
But \(\langle|m-\mu|^2\rangle\ge\operatorname{Var}(m)\ge4\inf m\,\operatorname{Var}(\sqrt m)\) by taking two independent scales. As \(4(0.274)>\kappa\), the right side is at most \(\kappa\lim\langle\sqrt m\rangle^2\), a contradiction. This proves the claimed upgrade of Theorem 1. In the finite-prefix contradiction, the positive lower band endpoint ensures \(R(n)\ge1\) except for the negligible terms through the crop, so \(m(t)\ge1-o(1)\) on that window; the same proof upgrades Theorem 2. In particular $(\sqrt6-\sqrt2)^2=8-4\sqrt3<\kappa$, so the window corollary for $[2,6]$ forces positive lower natural density of $R(n)\ge8$ in a bounded-representation asymptotic basis of order two. The finitely many unrepresented integers and the $O(\sqrt N)$ diagonal sums do not affect that density. This applies Hesse’s constant; her existing $\limsup R\ge8$ is not new here.

## 6. Relation to earlier work

Csaba Sándor, [A note on a conjecture of Erdős–Turán](https://math.bme.hu/~csandor/Publications/ErdosTuran.pdf), Integers 8 (2008), proves the squared threshold 1 in order two for eventual intervals. Huixi Li and Zihan Zhang, [An improvement of Konstantoulas’ density constant](https://arxiv.org/pdf/2605.30922), Acta Arithmetica 225 (2026), Theorems 1 and 3 and Lemma 2, obtain \(7/32\) and explain its optimality in their one-scale inequality. Section 3 uses an additional multiscale restriction. The impossibility of a holomorphic modulus approximating a curved log-profile in area is related to Håkan Hedenmalm’s [geometric zero-packing](https://people.kth.se/~haakanh/publications/hed-AJM2020.pdf); the elementary local estimate and selection in Section 3 are supplied here. Hesse (2026), cited in Section 5, **already** proves \(\limsup R\ge8\) for order-two bases, even if the upper Abel density of missing sums is at most about \(0.6317\%\), and \(\limsup R\ge6\) for upper Abel density at most about \(24.7761\%\). In particular (3) is not a new density threshold. The order-two finite-window and model versions with her constant should be read as corollaries of her analytic theorem. The restriction to bounded representations in the positive lower density statement matters: large isolated spikes need not be negligible in square mean.


## Reviewed companion from the December campaign

# K1203 — PASS (scoped)  ## Scope Positive power-growth sets, h-fold cap K_N and arbitrary polynomial relation mod x^N of F^m over any field: K_N^α log(2p(1+E_N))≫log N at critical growth, K_N^(2α) similarly otherwise. Distinct algebraic approximation partial, not arbitrary prefix obstruction or ET closure; companion under K1202 editorial package.  ## Primary literature and proof audit [Erdős–Turán 1941; Adamczewski–Bostan–Caruso section-span theorem](https://arxiv.org/pdf/2601.14920#page=7). Bounded ordered h-sum cap forbids binary independent digit boxes of d≈log_C K. Across digit cuts, linear rank r controls cover by row/column bases; adaptive common-tail intersections rank r^(2^i) give critical bound, sparse half-split induction via cap K/C gives 4^d. Polynomial relation reduces prime field, low-degree irreducible factor large residual, resultant bounds derivative valuation and separability, Hensel exact algebraic replacement to N/(2D). ABC section span ≤(D+1)² gives width, apply rank cap. Prior Davis Dec15 MCFG/BP finite prefix bounds and Erdős158 multiscale boxes related but not arbitrary algebraic approximation.  ## Fresh prior-work check Fresh Dec 22 targeted searches using author names, precise target wording, 2026, GitHub/Zenodo variants and public AI results; cached solved-conjectures README title check found no exact earlier result in searched material beyond credited overlap. This is a targeted novelty check, not exhaustive or a proof of priority.  ## Installation Lead: erdos-turan/et-expansion-width.md  Reviewed companions: none  MSC: 11B30, secondary 11B85 68Q. Keep revised tier 6 anchor #565. See [et-expansion-width](supporting/et-expansion-width.md).
