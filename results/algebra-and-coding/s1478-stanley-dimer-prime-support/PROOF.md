# Stabilization of Stanley's dimer recurrence on each fixed finite prime support

Research proof, December 2026.

For \(N\geq 2\), let \(W_N(b)\) count the domino tilings of a rectangle of width \(N-1\) and length \(b\geq0\). Let \(d_N\) be the degree of the reduced denominator of \(\sum_{b\geq0}W_N(b)x^b\), equivalently the minimum order of a constant-coefficient linear recurrence. Set \(W_1(b)=1\), \(d_1=1\). The degree of Stanley's unreduced transfer polynomial is \(2^{\lfloor N/2\rfloor}\).

**Theorem.** Let \(S\) be any finite set of primes. There is an effectively computable \(S\)-smooth positive integer \(D_S\) such that, for every \(S\)-smooth \(N\), with \(g=\gcd(N,D_S)\),
\[
 \boxed{\frac{d_N}{2^{\lfloor N/2\rfloor}}
       =\frac{d_g}{2^{\lfloor g/2\rfloor}}.}                                                        \tag{1}
\]
Here \(S\)-smooth includes \(1\) and means that all prime factors belong to \(S\). More precisely, every coincidence of the underlying signed transfer roots is inherited from the modes of width \(g-1\): any two coincident roots choose identical branches at every mode not already present at that width, and every base coincidence persists with arbitrary common choices there. The same transfer assertion holds for unsigned multiplicative identities among the positive modes. In particular, the normalized recurrence deficit on every fixed prime support is governed by a finite, effective test, and on each ray \(N=hp^j\) (\(h,p\) fixed, \(p\) prime) it is eventually constant. For \(S=\{2\}\) there are no coincidences at any \(N\), so \(d_N=2^{\lfloor N/2\rfloor}\) for all powers of two.

**Prior scope.** [Stanley, *On dimer coverings of rectangles of fixed width* (1985), pp. 83, 87](https://www-math.mit.edu/~rstan/pubs/pubfiles/64.pdf#page=3) gave the transfer denominator and conjectured that its roots are all simple; equivalently, the conjectured recurrence degree is as in [Propp (1999), Problem 23](https://arxiv.org/pdf/math/9904150). [Guo and Tao, May 2026, Theorem 4 and Remark 5](https://arxiv.org/pdf/2605.28195) already refuted that conjecture, finding \(N=13+1=14\) as the first example and giving the two infinite progressions \(N=14h,30h\). Their Question 8 and Conjectures 9–10 ask about the general classification; (1) is an exact finite-support structural reduction, not a global classification. Their Sect. 3 also points out the link to the Sylvester–Pell cyclotomic numbers and to Robinson's question about their square values. The new arithmetic input below is escape of the squarefree kernel on each fixed radical, not a claim to resolve that unrestricted question. The older odd-prime-width argument of Lagarias, presented by Guo–Tao, uses odd valuations in prime conductor; here the effective escape argument applies to arbitrary exponents and arbitrarily many primes in any prescribed finite set.

## 1. Which roots determine the recurrence order?

Put \(m_N=\lfloor(N-1)/2\rfloor\). For \(1\leq j\leq m_N\) write
\[
 t_{N,j}=2\cos(\pi j/N),\quad
 \delta_{N,j}=t_{N,j}^2+4=6+\zeta_N^j+\zeta_N^{-j},\quad
 \lambda_{N,j}=\frac{t_{N,j}+\sqrt{\delta_{N,j}}}{2}>1,\quad
 \mu_{N,j}=-\lambda_{N,j}^{-1},
\]
where \(\zeta_N=e^{2\pi i/N}\). Let \(a_A\) be the product choosing \(\mu_{N,j}\) for \(j\in A\) and \(\lambda_{N,j}\) otherwise. Let \(\mathscr R_N\) be the set of distinct \(a_A\) when \(N\) is odd, and of distinct \(\pm a_A\) when \(N\) is even.

We recall the positivity needed to identify the **reduced** degree. In the Kasteleyn–Temperley–Fisher product, combine the factors of paired transverse modes \(t\) and \(-t\). The product over the length frequencies for a single \(t\) is \(\det(tI_b+iA_b)\), with \(A_b\) the adjacency of a length-\(b\) path; this determinant satisfies
\[
 p_b(t)=t p_{b-1}(t)+p_{b-2}(t),\qquad p_0(t)=1,\quad p_1(t)=t .
\]
Because \(p_b(-t)=(-1)^bp_b(t)\), taking the positive square root yields \(\prod_{j=1}^{m_N}p_b(t_{N,j})\) multiplied, when \(N\) is even, by the factor \(p_b(0)=(1+(-1)^b)/2\) from the unpaired zero mode. For \(t=t_{N,j}\) the expansion is
\[
 p_b(t)=\frac{\lambda^{b+1}-\mu^{b+1}}{\lambda-\mu},
\]
whose coefficients of \(\lambda^b,\mu^b\) are both strictly positive. Consequently \(W_N(b)\) is a sum of powers with strictly positive coefficients, with bases the elements of \(\mathscr R_N\), including both signs in the even \(N\) case. Coincident contributions add rather than cancel. Every \(\theta\in\mathscr R_N\) therefore gives exactly one genuine simple pole at \(x=1/\theta\):
\[
 d_N=|\mathscr R_N|,\qquad
 \text{number of bases before coincidences}=2^{m_N+{\boldsymbol 1}_{2\mid N}}=2^{\lfloor N/2\rfloor}. \tag{2}
\]
The conventions at \(N=1,2\) give respectively bases \(\{1\}\) and \(\{1,-1\}\).

## 2. Effective escape of the squarefree kernel

For \(M\geq3\), write \(K_M=\mathbb Q(\zeta_M+\zeta_M^{-1})\), and put
\[
 L_M=N_{K_M/\mathbb Q}(6+\zeta_M+\zeta_M^{-1})>0 .
\]
This is exactly the primitive Pell factor. To see the formula we need, let \(\alpha=1+\sqrt2\), \(\beta=1-\sqrt2=-\alpha^{-1}\). Then
\[
 6+\zeta+\zeta^{-1}=(\alpha-\beta\zeta)(\alpha-\beta\zeta^{-1}),
\]
so the product over primitive roots modulo inversion is
\[
 L_M=\alpha^{\varphi(M)}\Phi_M(-\alpha^{-2}),                                                       \tag{3}
\]
where \(\Phi_M\) is the cyclotomic polynomial. This uses its reciprocity (or permutes primitive roots by inversion). Let \(d=\operatorname{rad}(M)\), \(e=M/d\). The identity \(\Phi_M(x)=\Phi_d(x^e)\) follows because a root whose \(e\)-th power has exact order \(d\) must have exact order \(de=M\); \(e\) has no prime divisor outside \(d\). We use the integers
\[
 R_e=(\alpha^e+\beta^e)/2,\qquad P_e=(\alpha^e-\beta^e)/(2\sqrt2),\qquad
 R_e^2-2P_e^2=\epsilon,\quad \epsilon=(-1)^e.                                                       \tag{4}
\]

Suppose first \(d>2\). Let \(\ell=\varphi(d)/2\) and let \(C_d\) be the monic integer polynomial determined by
\[
 \Phi_d(x)=x^\ell C_d(x+x^{-1}).
\]
Its roots are \(\zeta_d^i+\zeta_d^{-i}\) for primitive \(i\) modulo inversion; they are simple and strictly between \(-2\) and \(2\). Applying (3) and \(\alpha^{2e}+\alpha^{-2e}=4R_e^2-2\epsilon\) gives
\[
 L_M=Q_{d,\epsilon}(R_e),\qquad
 Q_{d,\epsilon}(X)=\epsilon^\ell C_d(4\epsilon X^2-2).                                              \tag{5}
\]
Every root of \(Q_{d,\epsilon}\) is simple: the only critical point of the substituting quadratic is \(X=0\), whose image \(-2\) is not a root of \(C_d\). Also \(Q_{d,\epsilon}\) and \(X^2-\epsilon\) have no common root, since the argument of \(C_d\) at either root is \(2\). If \(L_M=c v^2\) for a fixed positive squarefree \(c\) and an integer \(v\), equations (4)–(5) give the integral point
\[
 (2c v P_e)^2=2c\,Q_{d,\epsilon}(R_e)(R_e^2-\epsilon).                                             \tag{6}
\]
For either fixed sign \(\epsilon\), this polynomial in \(R_e\) is squarefree and has degree \(\varphi(d)+2\geq4\). By [Baker's effective bounds for the hyperelliptic equation (1969)](https://doi.org/10.1017/S0305004100044418), an integer equation \(Y^2=f(X)\) with \(f\in\mathbb Z[X]\) having at least three simple roots has an effectively bounded set of integer solutions in this squarefree case. Thus \(R_e\) is effectively bounded, and therefore so is \(e\) by its exponential growth.

If \(d=2\) then \(M=2^a\) with \(a\geq2\), \(e=2^{a-1}\) even, and the same formula (3) with \(\Phi_2(x)=x+1\) gives \(L_M=2R_e\). From \(L_M=c v^2\) and (4) we obtain instead
\[
 (4P_e)^2=2c^2v^4-8,                                                                              \tag{7}
\]
again an equation with a squarefree right-hand side of degree four. Baker's bound gives an effective bound for \(v,P_e,e\) in this case as well.

We have shown: **for every fixed radical \(d\) and every fixed positive squarefree \(c\), effectively only finitely many \(M\geq3\) with radical \(d\) have squarefree kernel \(c\) for \(L_M\)**. In particular, if \(M\) is \(S\)-smooth and sufficiently large in terms of \(S\), then \(L_M\) has at least one prime divisor \(p\notin S\cup\{2\}\) with odd valuation. Otherwise \(d\) and \(c\) would lie among finitely many possibilities, namely divisors of the products of \(S\) and of \(S\cup\{2\}\), respectively. This gives an effective integer threshold \(T_S\geq2\).

## 3. One prime separates one mode

Fix \(S\)-smooth \(N\). A mode \(j\) has conductor \(M=\operatorname{ord}(\zeta_N^j)=N/\gcd(N,j)\geq3\). Its \(\delta_{N,j}\) is a conjugate in \(K_M\) of \(6+\zeta_M+\zeta_M^{-1}\). If \(M>T_S\), pick the prime \(p\notin S\cup\{2\}\) above with odd valuation in its norm. This gives some prime of \(K_M\) above \(p\) with odd valuation on \(\delta_{N,j}\), by the norm formula for principal ideals. Extend that prime to \(K=\mathbb Q(\zeta_{2N})\), which also contains all the \(t_{N,i}\). The valuation stays odd because \(p\nmid2N\), so \(p\) is unramified in \(K\).

At this prime \(\mathfrak p\) of \(K\), all the \(\delta_{N,i}\) with \(i\ne j\), \(1\leq i\leq m_N\), are units. Indeed if two vanish, both reductions of \(\zeta_N^i,\zeta_N^j\) are roots of \(X^2+6X+1\) in the residue field, so they are equal or inverse. Reduction preserves the exact order \(N\), since the \(N\) roots of \(X^N-1\) remain distinct when \(p\nmid N\). This would give \(i\equiv\pm j\bmod N\), hence \(i=j\) in the allowed range.

The valuation functional modulo \(2\) thus separates the square class of \(\delta_{N,j}\) from the span of all other classes in \(K^\times/(K^\times)^2\). The multiquadratic extension obtained by adjoining all the square roots has an automorphism fixing \(K\) and the other roots while flipping \(\sqrt{\delta_{N,j}}\). For the basic square-class implication, if an element of \(K\) acquires a square root in a tower of quadratic radical extensions, write its root at the last nontrivial stage as \(u+v\sqrt b\); squaring forces \(uv=0\), and induction yields its class in the span of the adjoined classes. Thus the indicated flip exists as the nontrivial quadratic automorphism over the field of all the other roots.

This automorphism interchanges \(\lambda_{N,j},\mu_{N,j}\) and fixes every other branch. A coincidence of two signed products in \(\mathscr R_N\) cannot use different choices at \(j\): applying the flip and dividing the two equations would give \(\lambda_{N,j}^2=\mu_{N,j}^2\), impossible as \(\lambda_{N,j}>1>|\mu_{N,j}|\). The same argument applies to any multiplicative identity among the positive \(\lambda_{N,i}\) with integer exponents: a nonzero net exponent at \(j\) would force a nonzero power of \(\lambda_{N,j}/\mu_{N,j}\) to equal one, which is impossible by absolute value. This proves exclusion mode by mode, not just exclusion at the level of a full conductor.

## 4. Transfer to a fixed finite denominator

Choose \(D_S\) as the least common multiple of all \(S\)-smooth integers \(\leq T_S\), so it is \(S\)-smooth and is even if \(2\in S\). For \(g=\gcd(N,D_S)\), the modes whose conductors divide \(D_S\) are exactly
\[
 j=(N/g)\,h,\qquad 1\leq h\leq m_g.
\]
Their branch pairs are those at \(g\), since \(j/N=h/g\). All other modes have conductor \(>T_S\), and by §3 their choices are identical in any two coincident roots. Furthermore, \(N\) and \(g\) have the same parity, so the extra free sign attached to an odd rectangle width occurs for both or neither. For each fixed set of branch choices on the \(m_N-m_g\) other modes, the distinct supported factors are a fixed nonzero number times \(\mathscr R_g\); distinct sets of those choices give disjoint such sets. Consequently \(d_N=2^{m_N-m_g}d_g\). Dividing using (2) gives (1), and the same argument with only positive factors gives the asserted transfer of unsigned identities. The ray consequence holds since \(g=\gcd(hp^j,D_S)\) is constant once \(j\) is large enough.

For pure powers of two, a short arithmetic check avoids the threshold altogether. For every mode conductor \(M=2^a\geq4\), \(L_M=2R_{2^{a-1}}\), with the latter \(R\) odd by its recurrence \(R_{n+2}=2R_{n+1}+R_n\), \(R_0=R_1=1\). For \(u\geq1\), \(R_{2u}=4P_u^2+(-1)^u\) by (4), which is not a square as it differs by one from the square \((2P_u)^2\) and lies strictly between consecutive squares. Hence \(L_M\) has an odd prime of odd valuation at every mode, not just the large ones, and §3 excludes all coincidences.

## Reviewed companion from the December campaign

# K1073 PASS as grouped companion to K1167  See K1167 audit, which covers both the uniform square-gap proof and exact dimer order. Same primitive factors and recurrence; one package avoids duplicate placement. Robinson powerful-index exclusion is not all indices. See [robinson-pell-primitive-squares-stanley-dimer-prime-power](robinson-pell-primitive-squares-stanley-dimer-prime-power.md).
