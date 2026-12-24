# Real and rational monomial ranks in a two-growing-exponent window

Research proof, 19 December 2026. A companion to the [fixed-form apolar-curve characterization](real-waring-growth-apolar-curves.md), not a new characterization of fixed-form rank.

Fix \(a\ge2\) and put \(s=a+1\). For integers \(B\ge b>a\), let
\(F_{b,B}=x^a y^a z^b w^B\), where \(b\) is the intermediate exponent and \(B\) the largest. Then
\[
 1\ \le\
 \frac{\operatorname{rk}_{\mathbb R}(F_{b,B})}{s(b+1)(B+1)}
 \ \le\
 \frac{\operatorname{rk}_{\mathbb Q}(F_{b,B})}{s(b+1)(B+1)}
 \ \le\ 1+O_a\left(\frac1b+\frac bB\right).
 \tag{1}
\]
Ranks allow signed scalar coefficients. In particular, if \(b\to\infty\) and \(b=o(B)\), both ranks are asymptotic to the complex rank, even though for every fixed \(b>a\) the repeated-minimum obstruction forces a strictly larger real leading coefficient in \(B\). Thus (1) is a uniform two-exponent conclusion, not an assertion of equality, asymptotic equality for fixed \(b\), or a result in the proportional window \(b\asymp B\).

The denominator is the exact complex rank by [Carlini–Catalisano–Geramita (2012), Corollary 3.3](https://doi.org/10.1016/j.jalgebra.2012.07.028), so the lower side is classical. [Carlini–Kummer–Oneto–Ventura, Theorem 3.5](https://arxiv.org/pdf/1602.01151#page=5) already excludes exact equality of real and complex ranks here. [Han–Moon, Theorem 1.1 and Remark 3.22](https://arxiv.org/pdf/2101.02911) give a real/rational upper coefficient tending to \(2a\) after division by \(bB\) in this window; \(2a>a+1\). The earlier [mixed-radix apolar curve](real-waring-growth-apolar-curves.md) likewise has degree \((a+2)(b+1)\) for these fixed exponents, not \(s(b+1)+O_a(1)\). A targeted search for the distinct two-growing-exponent regime and its rational equivalent found no exact match.

## Coupled weights

Take \(q=s+1\), and choose \(p\ge b+1\) least with \(p\equiv1\pmod q\). Then \(p\ge q\), \(p\le b+1+s\), and \(\gcd(q,sp)=1\). More generally the calculation below works with \(p\ge\max(b+1,q)\), \(q\ge s\), and \(\gcd(q,sp)=1\). Use the three coordinate weights
\[
 (m_1,m_2,m_3)=(sp,sp+q,sq).
\]
They isolate every exponent vector in the box \([0,a]\times[0,a]\times[0,b]\) among **all** nonnegative exponent triples. Indeed, suppose
\(\sum_i m_i j_i=\sum_i m_i v_i\), with \(v\) in this box. Reduction modulo \(s\) gives \(j_2=v_2+sk\) for an integer \(k\ge0\), since \(v_2<s\). Dividing the remaining equation by \(s\) gives
\[
  p(j_1-v_1+sk)+q(j_3-v_3+k)=0.
\]
By coprimality there is an integer \(h\) such that
\[
 j_1=v_1-sk+qh,\qquad j_3=v_3-k-ph.
\]
Positive \(h\) is impossible by \(j_3\ge0\) and \(v_3\le b<p\). Then positive \(k\) is impossible by \(j_1\ge0\) and \(v_1<s\). Negative \(h\) with \(k=0\) is also impossible since \(q\ge s>v_1\). Thus \(h=k=0\) and \(j=v\).

Put \(N=sp+q\) and \(D=2a+b+B\). The irreducible rational monomial curve
\[
 [\xi:\eta]\ \longmapsto\
 [\xi^{m_1}\eta^{N-m_1}:\xi^{m_2}\eta^{N-m_2}:
  \xi^{m_3}\eta^{N-m_3}:\eta^N]
\]
has degree \(N\): the map is everywhere defined, and on the affine parameter torus it is birational onto its image since the weights have gcd one. The four degree-\(N\) coordinate forms then identify the degree by pullback of a general hyperplane. Isolation of the entire box shows that every homogeneous equation of this curve belongs to the extended monomial apolar ideal \((U^s,V^s,Z^{b+1})\) in the four dual variables. Indeed, every monomial outside that ideal has a distinct parameter weight from every other monomial in its homogeneous degree, even allowing arbitrary power of the fourth coordinate. This gives
\[
 s(b+1)+1 \ \le\ e_*(x^a y^a z^b)\ \le\ sp+q\ \le\ s(b+1)+s^2+s+1,
\]
where the lower inequality is precisely the previous [repeated-minimum obstruction](real-waring-leading-complex-equality-tied-minimum.md). These are bounds, not an exact fixed-\(b\) leading coefficient.

For the uniform finite-exponent upper bound, no uniformity of a curve Hilbert-polynomial remainder is needed. The coefficient of \(t^{a m_1+a m_2+b m_3}\) in
\[
      (t^{m_1}x+t^{m_2}y+t^{m_3}z+w)^D
\]
is the multinomial constant \(\binom{D}{a,a,b,B}\) times \(F_{b,B}\), with no other contribution by isolation. Extract this scalar coefficient by polynomial interpolation at \(ND+1\) distinct rational parameters, uniformly in \(b,B\). Each resulting power is defined over \(\mathbb Q\), so
\[
 \operatorname{rk}_{\mathbb Q}(F_{b,B})\le ND+1
 \le [s(b+1)+s^2+s+1] (B+b+2a)+1.
\]
Divide by \(s(b+1)(B+1)\) to obtain the uniform upper estimate (1).
