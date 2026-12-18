# Sharp symmetric-power character dimensions for all generalized symmetric groups, ordinary and Brauer

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

Fix \(k\ge1\). Let \(D_{p,k}(n)\) be the dimension over \(\mathbb C\) of the span of the characters of all symmetric powers of the natural monomial representation of \(C_k\wr S_n\). Here \(p=0\) means the ordinary characters, and \(p>0\) is prime and means the complex-valued Brauer characters in characteristic \(p\), on the \(p\)-regular classes. Write \(\ell=k\) for \(p=0\), and \(\ell=k/p^{v_p(k)}\) otherwise. Put
\[
 e=\begin{cases}1/2,&p=2,\ \ell=1,\\1,&\text{otherwise},\end{cases}
 \quad
 \kappa=\begin{cases}1,&p=0,\\p/(p+1),&p>0,\end{cases}
 \quad
 \eta=\begin{cases}1,&p=0,\\1-1/p,&p>0,\end{cases}
 \qquad A=\frac{e\ell\kappa}{2}.
\]
**Theorem.** For all fixed \(p,k\),
\[
 D_{p,k}(n)= A n^2-
 \frac{2e^{3/2}\ell\eta\,\zeta(5/2)}{3\sqrt A}
 \prod_{q\mid\ell,\ q\ {\rm prime}}(1-q^{-2})
 \prod_{\substack{q\ {\rm prime}\\q\nmid\ell,\ q\ne p}}
 \left(1-\frac1q+\frac{(1-1/q)^{3/2}}q\right)n^{3/2}
 +o(n^{3/2}).                                                \tag{1}
\]
In particular the leading terms are \(kn^2/2\) in characteristic zero; \(\ell p n^2/(2(p+1))\) for the Brauer dimensions except when \(p=2,\ell=1\); and \(n^2/6\) in that exceptional case. The theorem is for fixed parameters, not an error estimate uniform in growing \(p,k\).

**Prior and scope.** [O'Donovan, arXiv:1506.00184, §§2–4](https://arxiv.org/pdf/1506.00184#page=4) (journal DOI [10.1080/00927872.2016.1177827](https://doi.org/10.1080/00927872.2016.1177827)) established the rational generating-function formulation. Proposition 3 gives the ordinary \(kn^2/2+O_k(n)\) upper bound; Proposition 4 reports lower bounds of order \(\max(n^2/2-O(n^{3/2}),kn\log n)\); Corollary 12 and Proposition 15 give the \(p/(2(p+1))\) and wreath-product Brauer upper bounds without the exceptional halving. Those denominator bounds are credited, not claimed new. We obtain the matching leading orders, the exceptional smaller leading term, and the subleading constants by proving saturation of all but a narrow top-pole window. The case \(p=0,k=1\) agrees with the [ordinary Savitt–Stanley companion](savitt-stanley-symmetric-power-dimension-second-order.md), which also gives its simple exact conductor formula. No claim about exterior powers or modular representations outside the Brauer-character span.

## 1. Pole blocks and the ambient dimension

Call a weight \(i\) admissible if \(p=0\) or \(p\nmid i\), and fix \(\omega=\exp(2\pi i/\ell)\). On a colored cycle of size \(i\) and color \(\xi\in\mu_\ell\), the symmetric-power generating factor is \((1-\xi x^i)^{-1}\), by counting fixed monomials and their eigenvalues. All such collections of colored cycles of total weight \(n\) occur. For the Brauer case, the element is \(p\)-regular exactly when all cycle sizes and cycle-color orders are prime to \(p\): its order is the least common multiple over cycles of size times color order. Reducing the monomial representation's roots of unity gives the characteristic-\(p\) representation (possibly nonfaithful); on the \(p\)-regular classes, the Brauer lifts of its eigenvalues are the corresponding prime-to-\(p\) complex roots. They give the same rational factor with color in \(\mu_\ell\). Thus, multiplying by \((1-x)^n\) and padding with the weight-one factor \(b_{1,1}=1\), the dimension is that of the complex span \(R_n\) of products of \(b_{i,\xi}=(1-x)^i/(1-\xi x^i)\) of admissible individual weights and total weight at most \(n\).

Normally use coordinate \(x\). The one exception \(p=2,\ell=1\) uses coordinate \(y=((1-x)/(1+x))^2\): all allowed \(i\) are odd and \(b_{i,1}(x^{-1})=(-1)^{i-1}b_{i,1}(x)=b_{i,1}(x)\), so the products are rational in \(y\). The possible pole \(x=-1\) is absent, and hence these functions are bounded at \(y=\infty\); in the ordinary coordinate all \(b_{i,\xi}\) are also bounded at infinity. At roots other than \(x=\pm1\) the map to \(y\) is locally invertible and identifies exactly each inverse pair of roots, preserving pole orders.

A root \(x\ne1\) has **cost** \(w=\operatorname{ord}(x^\ell)\), the smallest positive weight carrying a pole there (only admissible \(w\) can occur). For each \(a\bmod\ell\) separate the points of cost \(w\) with \(x^w=\omega^a\) into a block \(P_{w,a}\) in the chosen coordinate. It is precisely \(b_{w,\omega^{-a}}\) that has a simple pole on this block at weight \(w\); it may have other poles only of smaller cost. Write \(m_{w,a}=|P_{w,a}|\), so \(m_{w,a}\le w\). For each \(w\ge2\) their total \(m_w\) is \(e\ell\varphi(w)\), since \(x\mapsto x^\ell\) maps \(\ell\)-to-one to the \(\varphi(w)\) primitive \(w\)-th roots before the exceptional quotient. At \(w=1\) there are \(\ell-1\) roots (none in the exceptional case).

Let \(\mathcal A_n\supseteq R_n\) be all rational functions bounded at coordinate infinity with poles at these points of order at most \(\lfloor n/w\rfloor\). Its dimension \(1+\sum_{w\le n}m_w\lfloor n/w\rfloor\) is
\[
 A n^2+O_{p,k}(n\log(n+1)).
 \tag{2}
\]
Indeed the weighted totient divisor sum before multiplying by \(e\ell\) equals \(\sum_{m\le n}m\) when \(p=0\), and \(\sum_{m\le n}m/p^{v_p(m)}\) for \(p>0\). In the latter case grouping \(m=p^a j\) gives \(\sum_{a\ge0}\sum_{j\le n/p^a,\ p\nmid j}j=\frac{p}{2(p+1)}n^2+O_p(n\log(n+1))\). Removal of the point \(1\) is only a linear term. Formula (2) includes the exceptional halving at the outset.

## 2. Arbitrarily large truncated slope and the leading term

There is an admissible generator \(c\) that is a nonconstant Möbius function of the chosen coordinate, of weight \(w_0\): take \(b_{1,\xi}\) with \(\xi\ne1\) if \(\ell>1\) (then \(w_0=1\)), \(b_{2,1}\) if \(\ell=1,p\ne2\) (then \(w_0=2\)), and \(b_{3,1}=4y/(y+3)\) in the exceptional case (then \(w_0=3\)). Every block of cost \(\le w_0\) has size at most one. On a block of later cost \(w>w_0\), powers \(1,c,\ldots,c^{m_{w,a}-1}\) evaluate onto the full block, by Vandermonde at its distinct finite \(c\)-values.

For fixed \(M\ge w_0\), let \(R_{s,M}\) use only index weights \(i\le M\). The truncated ambient space \(\mathcal A_{s,M}\) keeps only its pole costs \(w\le M\). The codimension of \(R_{s,M}\) in it is bounded by a constant depending on \(M,\ell\), independently of \(s\). In fact take \(b_{w,\omega^{-a}}^t\) for order \(t\le\lfloor s/w\rfloor\) and multiply by powers of \(c\) as above, or just by \(1\) for singleton blocks of cost \(\le w_0\). The whole layer is filled if \(s-tw\ge w_0(m_{w,a}-1)\). This omits only a bounded number of top orders at each fixed block. All the chosen functions and the constant are independent: take largest cost in a relation, then restrict to one block at that cost and examine highest pole order. Other blocks of the same cost are regular at those points for those selected functions; the leading coefficients on the selected block are the evaluated Vandermonde basis times fixed nonzero pointwise factors. It follows that
\(\dim\mathcal A_{s,M}=\lambda_M s+O_{p,k,M}(1)\), with \(\lambda_M=\sum_{w\le M}m_w/w\to\infty\) (the admissible prime costs alone suffice).

We use a finite-dimensional multiplication test. A subspace \(W\subseteq\mathbb C^P\) has products spanning \(\mathbb C^P\) if its projection to every nonempty \(T\subseteq P\) has dimension \(>|T|/2\). Indeed a nonzero annihilator of all products has a support \(T\), and the form \(\sum_{z\in T}a_z u_z v_z\), with each \(a_z\ne0\), is nondegenerate there. Its vanishing on the projected subspace contradicts the dimension bound.

Fix any \(0<\epsilon<1\), choose \(M\) with \(\epsilon\lambda_M/3>2\), and let \(s=\lfloor\epsilon w/3\rfloor\) for a new sufficiently large cost \(w>M\). Evaluation of \(\mathcal A_{s,M}\) at any subset \(T\) of a block of cost \(w\) is onto, since its common denominator is nonzero there and its allowed polynomial numerators have degree at least \(w-1\). Evaluation of \(R_{s,M}\) thus has rank at least \(|T|-C_M\) with \(C_M\) fixed, enough for \(|T|>2C_M\). For smaller subsets powers of \(c\) alone give surjectivity at these increasing weights. By the multiplication test and \(R_{s,M}R_{s,M}\subset R_{2s,M}\), full evaluation uses weight at most \(\epsilon w\) and indices \(<w\).

Consequently every nontop pole order is filled for all large \(w\) (a nontop order leaves weight at least \(w\)). At each of the finitely many remaining costs, the direct powers of \(c\) can miss only a bounded number of nontop orders, uniformly in \(n\). The top layer at a block of cost \(w\), with \(r=n\bmod w\), can only arise from \(\lfloor n/w\rfloor\) copies of its minimal-weight generator, times a product in \(R_r\), exactly as ordinary: each pole-producing factor costs a positive multiple of \(w\). Its leading rank is therefore \(a_{w,a,r}:=\dim_{\mathbb C} R_r|_{P_{w,a}}\). It is realized by these products and is independent of the other layers by the same largest-cost triangular proof. We have obtained
\[
 \dim\mathcal A_n-D_{p,k}(n)
  =\sum_{w,a}(m_{w,a}-a_{w,a,n\bmod w})+O_{p,k}(1).
 \tag{3}
\]
The error vanishes entirely for \(\ell>1\), since \(c\) then costs one and its powers fill every nontop layer even at the small costs. In any case the only large-cost deficits have \(r<\epsilon w\). For \(h=\lfloor n/w\rfloor\), such \(w\) belong to an interval of length at most \(\epsilon n/h^2\) below \(n/h\), with total deficit per \(w\) at most \(\ell n/h\). Their sum is \(O(\ell n\log(n+1))+O(\ell\epsilon n^2)\), independently of the threshold where saturation starts. Letting \(n\to\infty\) then \(\epsilon\to0\), (2)–(3) prove \(D_{p,k}(n)\sim A n^2\).

## 3. Square-root saturation and sharp deficit

Now \(\delta_s=\dim\mathcal A_s-D_{p,k}(s)=o(s^2)\). For a new block cost \(w\) and \(s<w\), evaluation on any \(t\) of its points has
\[
 \min(t,\dim\mathcal A_s)-\delta_s
 \ \le\ \dim(R_s|_T)\ \le\ \min(t,\dim\mathcal A_s).
\]
The full ambient space achieves the minimum by polynomial interpolation. For a large support size \(t\le w\) take \(s_t=\lceil L\sqrt t\rceil\), with \(L\) fixed so \(AL^2>2\). For all large \(w\), \(s_t<w\), and for large \(t\) the rank is \(t-o(t)>t/2\). For finitely bounded \(t\), again the powers of \(c\) do the job at bounded weight. Apply the multiplication test with the one weight \(S=\max(S_0,\lceil L\sqrt w\rceil)\) that covers all these choices. This proves full top evaluation whenever \(r\ge C\sqrt w\), for some fixed \(C\) and all large \(w\).

For \(r\le C\sqrt w\) the same ambient comparison and (2) give
\[
 a_{w,a,r}=\min(m_{w,a},A r^2)+o(w)
\]
uniformly in those \(r\) and \(a\) as \(w\to\infty\): the error is \(o(r^2)\) for large \(r\), and bounded when \(r\) is bounded. Increase \(C\) so \((m_{w,a}-Ar^2)_+=0\) for \(r\ge C\sqrt w\). Now (3) implies
\[
 A n^2-D_{p,k}(n)
 =\sum_{w,a}(m_{w,a}-A(n\bmod w)^2)_+ +o(n^{3/2}).
 \tag{4}
\]
For the error, the cost interval in the \(h=\lfloor n/w\rfloor\) block has at most \(1+C\sqrt n/h^{3/2}\) integer points, each of weight at most \(n/h\). Thus the sum of the weights over these intervals is \(O(n^{3/2})\); multiplying by a uniform \(o(1)\) for large \(w\) and separating any fixed finite initial costs verifies (4).

## 4. Evaluating the residue average

For \(w\ge2\) the block sizes before the possible inverse pairing count \(b\bmod \ell w\) with \(b\equiv a\bmod\ell\) and \(\gcd(b,w)=1\), by writing \(x=\exp(2\pi i b/(\ell w))\). Hence
\[
 m_{w,a}
 =e\,w\,\mathbf 1_{\gcd(a,\gcd(w,\ell))=1}
                \prod_{q\mid w,\ q\nmid \ell}(1-1/q).
 \tag{5}
\]
A prime dividing both \(w,\ell\) either forbids the whole residue if it divides \(a\), or makes no further restriction; the other primes dividing \(w\) give their independent fractions. Set \(X_{w,a}=m_{w,a}/w\), and make it zero at inadmissible \(w\).

Fix \(h\) and write \(J=n/h,\ t_w=h(J-w)/\sqrt J\). The positive part of the \(h\)-block lies in \(0\le t_w\le1/\sqrt A\); replacing \(w X_{w,a}\) by \(J X_{w,a}\) on this interval costs \(O_{p,k,h}(n)\). The \(t_w\)-step is \(h/\sqrt J\). The mean along this interval converges to the prime-residue average: truncate the primes in (5) at a fixed cutoff containing the primes dividing \(p\ell\), use residue classes modulo their product and Riemann sums, then remove the cutoff. As in the ordinary comparison, the averaged omission is at most \(\sum_{q>P}q^{-2}+O_{p,k,h}(\log n/\sqrt n)\) by counting multiples in the interval. Thus the limiting contribution divided by \(n^{3/2}\) is \(h^{-5/2}\) times \(\sum_a \mathbb E\int_0^{1/\sqrt A}(X_a-At^2)_+\,dt\), with independent prime divisibility of the sampled \(w\). Uniformly the \(h\)-tail from \(h\ge H\) is \(O_{p,k}(n\log(n+1)+n^{3/2}\sum_{h\ge H}h^{-5/2})\) by the same interval count used in (4).

The integral is \(2X_a^{3/2}/(3\sqrt A)\). At \(p>0\) the admissibility condition supplies \(\eta=1-1/p\) and removes its totient factor, since \(p\nmid\ell\). For each prime \(q\mid\ell\), averaging \(a\) uniformly among residues modulo \(\ell\) and the prime divisibility of \(w\) gives a factor \(1-q^{-2}\): the only excluded combination is simultaneous divisibility of \(a,w\) by \(q\). Different such primes are independent by the Chinese remainder theorem. The other primes give \(1-1/q+(1-1/q)^{3/2}/q\) and the deterministic pairing factor is \(e^{3/2}\). Multiplying by the number \(\ell\) of residues, summing \(h^{-5/2}\), and using (4) proves (1).

Elementary checks: in characteristic zero, \(D_{0,k}(1)=k\), and the exact pole formula (3) gives \(D_{0,k}(2)=3k-1\) for odd \(k\) and \(5k/2-1\) for even \(k\). With \(p=0,k=1\), the second term is exactly the Savitt–Stanley companion constant.
