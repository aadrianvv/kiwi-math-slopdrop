# Centered Gaussian differences, uniformly in the upper aspect ratio

**Priority and scope.** [Jaime Nistal’s 2 December 2026 proof](https://github.com/n1stal/conjecture-lab/blob/fd342d82b13372a41d92fd246e77983bcb55b44f/PalomarPackages/StanleyZanello/PROOF.md) had already resolved the original named conjecture for fixed upper height and a two-smaller comparator. The distinct result here fixes the lower height, lets both upper sides vary, and proves a uniform eventual statement over all upper aspect ratios. No new priority is claimed for the earlier named solve.

Companion proof draft, 17 December 2026. This extends the [fixed-upper-height theorem](stanley-zanello-centered-gaussian-unimodality.md); it does not prove the unrestricted equal-area conjecture with the lower height allowed to grow.

Write \(G_{h,w}(q)={h+w\brack h}_q\), \(G_{0,w}=1\), and \(D_{h,w}(j)=[q^j] (1-q)G_{h,w}\), with negative coefficients indexed as zero.

**Theorem.** For each fixed nonnegative integer \(r\), there is an area threshold \(A_0(r)\) such that for all integers \(k,n\) with \(\min(k,n)\ge5\), \(\min(k,n)>r\), and \(kn\ge A_0(r)\), and every nonnegative integer \(l\) with \(rl\le kn\) and \(rl\equiv kn\pmod2\), the symmetric polynomial
\[
G_{k,n}(q)-q^sG_{r,l}(q),\qquad s=(kn-rl)/2,
\]
has nonnegative unimodal coefficients if and only if \(s\ne1\). In particular, both upper sides may grow without any constraint on their ratio. The threshold does not depend on either upper side separately.

**Equal-area consequence.** [Zanello, *On Bergeron’s Positivity Problem for \(q\)-Binomial Coefficients*, Conjecture 1.1](https://arxiv.org/pdf/1709.06187#page=1), arXiv 2017 / [EJC 25(2) (2018), #P2.17](https://doi.org/10.37236/7358), asks for nonnegative unimodality of \(G_{b,c}-G_{a,d}\) when \(a\le b\le c\le d\) and \(ad=bc\). For every fixed \(a\) this holds once \(bc\) is sufficiently large, uniformly over \(b,c\) and without requiring \(a\mid b\) or \(a\mid c\). Apply the theorem with \(r=a,k=b,n=c,l=d,s=0\) for \(b>a\ge4\); \(b=a\) gives zero, and \(a\le3\) is already proved by Zanello (with \(a=1\) immediate from ordinary unimodality). This equivalently gives eventual \(\mathrm{SL}_2(\mathbb C)\) character dominance in the same equal-area setting.

## 1. Three first-difference inputs

**Fixed height.** The companion note, equation (3), proves for each fixed \(h\ge5\), uniformly for \(w/2\le j\le hw/2\) and large \(w\),
\[
D_{h,w}(j)\ge c_h(w+1)^{h-3}(hw/2-j+1).
\]
In the range \(0\le j\le w/2\), \(D_{h,w}(j)=[q^j]\prod_{i=2}^h(1-q^i)^{-1}\), and the same note's pole expansion gives leading term \(j^{h-2}/(h!(h-2)!)\) as \(j\to\infty\). Combining the two, for each fixed \(h\ge5\) there are \(c_h>0,J_h,W_h\) such that
\[
D_{h,w}(j)\ge c_h(j+1)^{h-3}\qquad(w\ge W_h,\ J_h\le j\le hw/2). \tag{1}
\]

**Degree raising at fixed width.** For \(K\ge h\ge1\) and \(0\le j\le hn/2\),
\[
D_{K,n}(j)\ge D_{h,n}(j). \tag{2}
\]
Indeed, in \(\operatorname{Sym}^h V_n\), \(V_n=\operatorname{Sym}^n\mathbb C^2\), the weight \(hn-2j\) has multiplicity \([q^j]G_{h,n}\): the monomials in the weight basis \(v_0,\ldots,v_n\) record a partition of \(j\) into at most \(h\) parts of size at most \(n\). For \(j\le hn/2\), this first difference counts highest-weight vectors of that weight, that is, the kernel of the raising operator there, by the ordinary irreducible strings of \(\mathfrak{sl}_2\). Multiplication by \(v_0^{K-h}\) in the polynomial algebra \(\operatorname{Sym}(V_n)\) is injective, takes this weight to \(Kn-2j\), and maps the raising kernel into the raising kernel by the derivation rule and \(e v_0=0\). This proves (2). The injection is only asserted on the highest-weight spaces at fixed \(j\), not as an equivariant map of the entire modules. See [Chen–Jia, Theorems 2.2 and 3.2](https://cam.tju.edu.cn/research/downAchiev.php?id=524) for the standard binary-form semi-invariant realization and a related multiplication argument preserving a different chosen degree/weight shift.

**Lower crude bound.** For any fixed \(r\), \(s\ge0\), and \(j\ge0\),
\[
|D_{r,l}(j-s)|\le C_r(j+1)^{\max(r-2,0)}, \tag{3}
\]
uniformly in \(l\). For \(r\ge2\), expand the at most \(2^r\) numerator terms after removing the denominator factor \(1-q\). For each nonnegative residual degree \(v\le j\), the coefficient of \(\prod_{a=2}^r(1-q^a)^{-1}\) is bounded by \((v+1)^{r-2}\) since the number of 2-parts is determined by the counts for \(a\ge3\). For \(r=0,1\) use the actual constant or string polynomial.

## 2. A dominant KOH summand at large upper height

By Gaussian symmetry put \(n\ge k\). Fix \(p=\max(6,r+3)\), and suppose \(k\) exceeds a constant depending on \(p\), at least \(10p^2\). Write \(k=pu+t\), \(0\le t<p\), so \(u\ge10p\). In Zeilberger's KOH formula for \(G_{k,n}\) choose the partition \(\lambda=(p^u,1^t)\) of \(k\). Here \(p^u\) denotes \(u\) parts of size \(p\); the sole exceptional small parts are \(t\) additional 1's. The formula [as stated in Zanello, Lemma 2.3](https://arxiv.org/pdf/1709.06187#page=3) is
\[
F_\lambda(q)=q^{\,2\sum_i\binom{\lambda_i}{2}}
 \prod_{a\ge1}{a(n+2)-Y_{a-1}-Y_{a+1}\brack \lambda_a-\lambda_{a+1}}_q,\qquad
 Y_a=\sum_{i\le a}\lambda_i.
\]
These summands have nonnegative unimodal coefficients all symmetric about \(kn/2\).

Set \(S=p(p-1)u\) and \(W=u(n+2-2p)\). When \(t=0\) the only drop is \(p\) at \(a=u\), yielding \(q^S G_{p,W}\). When \(t>0\) the drop at \(a=u\) is \(p-1\) and the drop at \(a=u+t\) is 1. At the first drop \(Y_{u-1}=(u-1)p\), \(Y_{u+1}=up+1\); at the second \(Y_{u+t-1}=k-1\), \(Y_{u+t+1}=k\). The term is exactly
\[
q^S A(q)(1+q+\cdots+q^L),\qquad
 A(q)=G_{p-1,W}(q),\qquad L=(u+t)(n+2)-2k=W+tn .
\]
In the second case let \(D=(p-1)W\). Then \(2S+D+L=kn\), \(W\ge un/2\), and \(L\le(1+2t/u)W\le2W\le D/2\). In the first case \(2S+pW=kn\). Also \(S\le(p-1)k\le(p-1)n\).

For \(2pn\le j\le kn/2\), put \(i=j-S\ge j/2\). In the first case \(i\le pW/2\), and (1) bounds the chosen summand's first difference below by \(c_p(j+1)^{p-3}\) (decreasing \(c_p\) as needed).

In the second case the first difference is exactly \(A_i-A_{i-L-1}\), where \(A_a=[q^a]A\), zero outside its support. Write \(z=\min(i,D-i)\), so \(A_i=A_z\), \(z\le D/2\). Since \(i\le(D+L)/2\le3D/4\), one has \(z\ge i/3\ge j/6\). Moreover \(i-L-1<z\): for \(i\le D/2\) this is immediate, and otherwise the difference of the two indices is \(D+L+1-2i\ge1\). Thus \(A_i-A_{i-L-1}\) is a sum of nonnegative first differences of \(A\) through \(z\), and in particular at least \(D_{p-1,W}(z)\ge c_p(j+1)^{p-4}\) by (1). This handles the very last step at the center as well, irrespective of parity.

Since all other KOH terms contribute nonnegative first differences on the left half, we have obtained
\[
D_{k,n}(j)\ge c_p(j+1)^{p-4}\qquad(2pn\le j\le kn/2).
\]
Here \(p-4>\max(r-2,0)\) by our choice of \(p\). Hence (3) is strictly smaller throughout this range once \(k,n\) are large enough in terms of \(r\).

## 3. The other degrees, and uniformity in area

For \(n/2\le j\le2pn\) let \(h=4p+2\le k\). Then \(j\le hn/2-n\); (2) and the fixed-height estimate give \(D_{k,n}(j)\ge D_{h,n}(j)\ge c_h(n+1)^{h-2}\). This dominates (3), whose right side is \(O_r((n+1)^{\max(r-2,0)})\) here.

For \(0\le j\le n/2\), use the edge proof of the fixed-upper-height theorem: the upper difference is \(P_k(j)=[q^j]\prod_{a=2}^k(1-q^a)^{-1}\); if \(s>j\), the lower term is absent, and if \(s\le j\) and \(r\ge1\), then \(l=(kn-2s)/r\ge(k-1)n/r\ge n\), so its difference is \(P_r(j-s)\) (with \(P_1=[q^{j-s}]1\)). Adding a fixed decomposition of \(s\) into 2's and 3's embeds the lower partitions into the upper when \(s\ne1\). For \(r=0\) the lower term is absent in this edge range. Symmetry and all nonnegative left first differences give the desired nonnegative unimodality. If \(s=1\), the coefficients in degrees \(0,1,2\) form a strict valley \(1,0,2-\mathbf 1_{\{rl>0\}}\) when \(n\ge k\ge5\).

This proves the theorem for all \(k\ge K(r)\), \(n\ge k\), for a single \(K(r)\) chosen after the constants in (1)–(3). For each of the finitely many remaining \(k\) with \(\max(5,r+1)\le k<K(r)\), the fixed-upper-height theorem gives a threshold on \(n\) independent of \(l\). Taking the maximum required product \(kn\) over this finite list proves the stated uniform area threshold.

## 4. Priority and limits

Zanello's original article proves \(a\le3\). [Gangl–Gutiérrez–Szwej, arXiv:2507.06220 latest version, Corollary 1.6](https://arxiv.org/pdf/2507.06220#page=4) proves the equal-area unimodality statement under \(a\mid b\) or \(a\mid c\) in the notation of this note, without an area threshold. Earlier versions listed Gutiérrez–Szwej. For example, \(a=4\), \(b=c=4u+2\), \(d=(2u+1)^2\), \(u\) sufficiently large, falls outside that divisibility hypothesis. The ordinary nonnegative-coefficient claims of [Phan, Hexagon 2610.00579v1](https://hexagonmath.org/pdf/2610.00579v1) do not provide first-difference positivity; its §8.6 explicitly separates this unimodality question. Results comparing the two swapped factors in the classical Foulkes problem are also different: in dimension two those swapped characters are equal by Gaussian symmetry. No later exact fixed-\(a\), all-aspect-ratio unimodality theorem was found in the targeted priority check.

[Nistal, 2 December 2026](https://github.com/n1stal/conjecture-lab/blob/fd342d82b13372a41d92fd246e77983bcb55b44f/PalomarPackages/StanleyZanello/PROOF.md) already proves the exact Stanley–Zanello conjecture, using a closely related centered spline estimate for a fixed upper height and lower height exactly two smaller. This does not compare rectangles of arbitrary upper aspect ratio at fixed lower height, nor handle the arbitrary centered shift with upper height one larger. The proof gives no uniform area bound as \(r\) grows and no claim covering all sizes for any \(r\ge4\). It is a same-package scope expansion of the Gaussian difference theorem, not a second proof of the fixed-height statement.
