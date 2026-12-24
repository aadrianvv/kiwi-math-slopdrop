# Infinitely many prime fields with superquadratic abundance of stable quadratics

## 1. Result and scope

Let \(S_p\) be the number of quadratic polynomials in \(\mathbb F_p[X]\), with arbitrary nonzero leading coefficient, whose every iterate is irreducible. Then
\[
 \limsup_{\substack{p\to\infty\\p\ {\rm prime},\ p\equiv1\bmod4}}\frac{S_p}{p^2}=\infty.
 \tag{1}
\]
Quantitatively, on an infinite sequence of such primes,
\[
 S_p\ \ge\ c\,p^2(\log\log\log p)^2                           \tag{2}
\]
for an absolute \(c>0\). The monic count has the corresponding bounds with \(p^2\) replaced by \(p\). This is a subsequence lower bound, not an asymptotic or a uniform superquadratic bound.

[Ostafe–Shparlinski, *On the Length of Critical Orbits of Stable Quadratic Polynomials*, arXiv:0909.3972, §3](https://arxiv.org/pdf/0909.3972#page=5) explicitly ask for nontrivial estimates of this count and discuss a prospective upper bound. The present theorem concerns the lower side, not their already improved upper-bound route. Over all odd fields Gómez-Pérez–Nicolás gave a lower bound \((q-1)^2/4\) in 2010; [Lin–Wang, *On stable polynomials of degrees 2,3,4*, Corollary 3.2](https://arxiv.org/pdf/2304.03992#page=5), published FFA 2024, improve it to \((q^2-1)/2\) for \(q\equiv1\bmod4\), including prime fields. Their family yields a constant times \(q^2\), not (1). The underlying critical-portrait count and stability criterion below are known and credited. The amplification is to count all short strictly preperiodic portraits simultaneously over suitable prime fields.

## 2. Each exact critical portrait pays a linear family of translations

Put \(f_c(X)=X^2+c\), \(y_0(c)=0\), and \(y_{j+1}(c)=y_j(c)^2+c\). A critical portrait of type \((h,m)\) means that \(h\) is the exact tail length and \(m\) the exact cycle length: \(y_0,\ldots,y_{h+m-1}\) are all distinct and \(y_{h+m}=y_h\). For \(h,m\ge2\), the number \(C_{h,m}\) of such parameters \(c\) over \(\mathbb C\) satisfies
\[
 C_{h,m}\ \ge\ (2^{h-1}-1)\sum_{d\mid m}\mu(m/d)2^{d-1}
       \ \ge\ 2^{h+m-4}.                                     \tag{3}
\]
The first inequality is [Hutz–Towsley, *Misiurewicz Points for Polynomial Maps and Transversality*, NYJM 21 (2015), Corollary 3.3 and its proof](https://nyjm.albany.edu/j/2015/21-13p.pdf#page=8): for the quadratic family the prefactor is \(2^{h-1}-\mathbf1_{\{m\mid h-1\}}\); the divisor sum is over \(d\mid m\), as in their proof. The sum is at least \(2^{m-1}-\sum_{d=1}^{\lfloor m/2\rfloor}2^{d-1}\ge2^{m-2}\). Also \(2^{h-1}-1\ge2^{h-2}\).

Fix \(M\ge4\). Suppose a prime \(p\equiv1\bmod4\) contains distinct reductions of all these parameters at types \(h,m\ge2,\ h+m\le M\), preserving the exact types. For any such \(c\) and \(\gamma\in\mathbb F_p\) put \(f_{c,\gamma}(X)=(X-\gamma)^2+\gamma+c\). Its critical point is \(\gamma\), and \(f_{c,\gamma}^{\,j}(\gamma)=\gamma+y_j(c)\). The Jones–Boston criterion says that stability is equivalent to nonsquareness of \(-f_{c,\gamma}(\gamma)\) and every \(f_{c,\gamma}^{\,j}(\gamma)\) for \(j\ge2\). For this monic case the proof is short: the first condition is the discriminant test; if \(f^{\,n}\) is irreducible and \(\alpha\) is one root, Capelli's lemma tests nonsquareness of \(\alpha-f(\gamma)\) over \(\mathbb F_{p^{2^n}}\). Its norm to \(\mathbb F_p\) is \(f^{\,n}(f(\gamma))\) since \(2^n\) is even, and a finite-field element is a nonsquare iff its norm is a nonsquare. Zero is not allowed in a nonsquare constraint. See [Lin–Wang's primary introduction and §2](https://arxiv.org/pdf/2304.03992#page=2) for the criterion and the Jones–Boston erratum.

Since \(-1\) is a square, this is exactly the demand that the \(r=h+m-1\) values \(\gamma+y_j(c)\), \(1\le j\le r\), all be nonsquares. The shifts are distinct. With \(\chi(0)=0\), expand \(2^{-r}\prod_{j=1}^r(1-\chi(\gamma+y_j))\). The constant term sums to \(p/2^r\), every nonempty subproduct is squarefree and has quadratic character sum bounded by \((|J|-1)\sqrt p\) for a subproduct indexed by \(J\), and the at most \(r\) zero-shift points can each contribute an error at most one. Thus the exact count of admissible \(\gamma\) differs from \(p/2^r\) by at most \(r\sqrt p+r\). If \(p>16M^2 4^M\), this is at least \(p/2^{h+m}\).

Different \(c,\gamma\) give different monic polynomials (recover \(\gamma\) from the linear coefficient and then \(c\) from the constant). By (3) each type therefore gives at least \(p/16\) monic stable polynomials. There are \((M-3)(M-2)/2\) types in this range. For each monic \(f\), the polynomials \(u^{-1}f(uX)\) for \(u\in\mathbb F_p^\times\) are stable by conjugation, with leading coefficients \(u\); all resulting polynomials are distinct. Consequently
\[
 S_p\ \ge\ \frac{p(p-1)}{32}(M-3)(M-2).                        \tag{4}
\]

## 3. Splitting primes, with an elementary quantitative size bound

Let \(G_M\in\mathbb Z[C]\) be the monic squarefree part over \(\mathbb Q\) of
\[
 (C^2+1)\prod_{0\le i<j\le M}\bigl(y_j(C)-y_i(C)\bigr).
\]
It is integral since each factor is monic integral. Its degree \(D\) is \(O(M2^M)\) since \(\deg y_j=2^{j-1}\) for \(j\ge1\). All its complex roots have absolute value at most 2: a root of a recurrence difference has finite critical orbit; if \(|c|>2\), then from \(y_1=c\), \(|y_{j+1}|\ge |y_j|^2-|c|\) increases by at least \(|c|(|c|-2)>0\) at each step. The extra two roots have modulus one.

Let \(K/\mathbb Q\) be the splitting field of \(G_M\). At a completely split prime \(p\) not dividing \(2\operatorname{disc}G_M\), reduce at one prime ideal of \(K\) over \(p\). The roots of \(G_M\) reduce in \(\mathbb F_p\) and are pairwise distinct. Each recurrence difference is monic with all roots in this list, so all vanishing and nonvanishing statements at the chosen parameters for \(0\le i<j\le M\) persist after reduction, regardless of any multiplicities in the individual difference polynomials. Thus every required exact type persists. Also \(K\) contains \(i=\sqrt{-1}\); its reduction gives \(p\equiv1\bmod4\). Chebotarev would already give arbitrarily large such primes for every fixed \(M\), proving (1) by (4). For (2) the following elementary selection ensures a quantitative size.

Write \(L=[K:\mathbb Q]\le D!\) and let \(a_1,\ldots,a_D\) list the distinct roots. Some integer \(b\in[1,DL^2+1]\) makes \(\theta=\sum_{j=1}^D b^j a_j\) primitive for \(K\): for each pair of distinct Galois automorphisms, the difference of the values at variable \(b\) is a nonzero polynomial of degree at most \(D\), so at most \(DL^2\) integers are forbidden. Its conjugates have modulus at most the integer \(V=2D b^D\). Let \(J\) be its monic integral minimal polynomial of degree \(L\); \(J(0)\ne0\) since \(K\) contains \(i\) and \(\theta\) is primitive. Let \(T=\lceil16M^2 4^M\rceil\), and set
\[
 B=3V\,T!\,|\operatorname{disc}J\,\operatorname{disc}G_M|,
 \qquad k=BJ(0).
\]
The integer \(J(k)/J(0)\) is \(1\bmod B\), by direct expansion. Its magnitude is greater than one: \(|k|\ge3V|J(0)|\) and every root of \(J\) has modulus at most \(V\), so \(|J(k)|\ge(|k|-V)^L>|J(0)|\). A prime divisor \(p\) of this quotient satisfies \(p>T\), avoids both discriminants, and divides \(J(k)\). As \(p\nmid\operatorname{disc}J\), Dedekind factorization applies to \(\theta\); the root \(k\bmod p\) gives a prime of residue degree one. The extension is Galois and unramified there, so all residue degrees are one: \(p\) splits completely. This supplies a prime to which (4) applies.

For its size, \(|J(0)|\le V^L\), \(|\operatorname{disc}J|\le(2V)^{L(L-1)}\), \(|\operatorname{disc}G_M|\le4^{D(D-1)}\), and \(p\le|J(k)/J(0)|\le(2|k|)^L\). Therefore
\[
 \log p=O\!\left(L^3\log(2V)+LD^2+LT\log T\right)
        \le \exp(\exp(O(M))),
\]
using \(D=O(M2^M)\), \(L\le D!\) and \(\log V=O(D^2\log(2D))\). Hence \(\log\log\log p=O(M)\); along the constructed primes \(p>T\to\infty\), (4) proves (2).

## 4. Priority limits

For every fixed \(M\), the argument identifies the new source of abundance: distinct exact short strictly preperiodic critical portraits in one field, each populated by many translates that are no longer required to stay stable under arbitrary translates. Hutz–Towsley's counts concern critical portraits, not irreducible iterates of the shifted polynomial. The character-pattern estimate and the stability criterion are standard ingredients, not standalone claims. Targeted primary and Cinna/OpenAI/aiXiv/Hexagon searches on stable-quadratic counts, preperiodic critical portraits and completely split primes located no such superquadratic subsequence; this is negative search evidence, not an exhaustive claim. Formula (2) does not address conjectured generic orders of magnitude or the difficult uniform upper bounds.
