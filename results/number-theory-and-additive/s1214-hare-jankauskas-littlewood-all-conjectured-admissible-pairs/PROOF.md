# Every affirmative pair of the Hare–Jankauskas Littlewood zero-count conjecture

Research draft, 18 December 2026, independently checked internally; not externally refereed.

**Theorem.** Let \(n\ge2\) and \(1\le k\le n-1\). There exists a degree-\(n\) polynomial with every coefficient in \(\{-1,1\}\), exactly \(k\) zeros in the open unit disk (counting multiplicity), and no zero on the unit circle, except possibly if
\[
 \min(k,n-k)=2,\qquad n\ge13,\qquad n\equiv1\pmod6.
\]
This proves the entire **existence** direction of [Hare–Jankauskas, Conjecture 2.13](https://arxiv.org/pdf/1910.13994#page=9) (2019 preprint; [Math. Comp. 90 (2021), 831–870](https://doi.org/10.1090/mcom/3570)). It does not prove nonexistence for the infinite exceptional progression; the finite cases \(n=13,19,25,31\) were proved computationally in their Theorem 2.12.

Our construction gives every even \(k\ge8\) with \(k\le n/2\), in both parities of \(n\). The auxiliary word gives exactly \(k=2m+8\) for all integers \(m\ge0\) and \(l>m+2\) (degree \(n=3m+l+11\)). This replaces the earlier even-degree restriction of our shorter companion. The older [Borwein–Choi–Ferguson–Jankauskas Problem 1.1, Theorem 2.1](https://www.sfu.ca/~schoia/paper/littlewood_zeros.pdf#page=2) asked without exceptions and already has the known counterexamples and coprimality families. We credit [Hare–Jankauskas Theorem 2.10](https://arxiv.org/pdf/1910.13994#page=8) for the related periodic word \((+-+)^m+(-)^l\) and Proposition 7.3 for Boyd's entry/exit method. The new prefix and bridge, phase-independent strict modulus certificate, and junction-safe winding increments are supplied below. Targeted primary, exact problem-name, and repository searches did not identify an exact predecessor. No claim about the distinct Newman problem or statistical conjectures.

## 1. Word and modulus

Write words in increasing coefficient order. Take
\[
 u=(-,+,-,+,-),\quad v=(+,-,+),\quad w=(+,+,+,+,-,-,+),
 \qquad H_{m,l}=uv^mw(-)^l,
\]
where the same letter denotes the polynomial of a coefficient word when used in an algebraic expression. Put \(C=1+z+z^2\), \(N_0=3m+l+12\), and
\[
\begin{aligned}
 A&=(1-z^3)u+z^5v=-1+z-z^2+2z^3-2z^4+2z^5-2z^6+2z^7,\\
 D&=z^5\big((1-z^3)w-v-z^7C\big)=2z^6-2z^9-2z^{10}-2z^{14},\\
 \Phi_m&=(A+z^{3m}D)/C .
\end{aligned}
\]
Summing the periodic block and constant tail gives
\[
 (1-z^3)H_{m,l}=A+z^{3m}D+z^{N_0}C,\qquad
 (1-z)H_{m,l}=\Phi_m+z^{N_0}.
\tag{1}
\]
Here \(\Phi_m\) is an ordinary polynomial, as follows from the first identity and \(1-z^3=(1-z)C\).

For \(|z|=1\) write \(x=z+z^{-1}\). Let \(a(x)=|A(z)|^2\) and \(d(x)=|D(z)|^2\). In increasing order of powers of \(x\) their coefficient vectors are
\[
 a=(1,6,13,-12,-14,8,4,-2),\quad
 d=(8,36,64,-24,-80,4,32,0,-4).
\]
Define the ordinary polynomials
\[
 K=\frac{d-a}{1+x},\quad T=K^2-a-d,\quad Q=\frac{T^2-4ad}{2-x}.
\]
The divisions are exact. For explicit checks \(K=(7,23,28,-40,-26,22,6,-4)\), and \(T\), \(Q\) have degrees 14 and 27. Here is a short exact positivity certificate on \([-2,2]\). For \(P\) of degree \(d_P\) on the interval \([\alpha/s,\beta/s]\), expand \(s^{d_P}P((\alpha+(\beta-\alpha)y)/s)=\sum_j p_jy^j\). The entries in the final column are the minimum, over \(0\le i\le d_P\), of the integers
\[
 M_i=\sum_{j=0}^i p_j\binom{d_P-j}{i-j}.
\tag{2}
\]
Indeed \(M_i=s^{d_P}\binom{d_P}{i}\) times the \(i\)-th Bernstein coefficient. The rows use exact polynomial arithmetic from the displayed \(a,d,K,T,Q\).
\[
\begin{array}{c|l|l}
 P&(\alpha,\beta,s)&\min_i M_i\text{, respectively}\\\hline
 K&(-2,-1,1),(-1,0,1),(0,1,1),(1,2,1)&8,\ 7,\ 7,\ 5\\
 T&(-4,-3,2),(-3,-2,2),(-1,0,1),(0,1,1),(1,2,1)&930304,\ 930304,\ 40,\ 40,\ 8\\
 Q&(-2,-1,1),(-1,0,1),(0,1,1),(1,2,1)&11760,\ 784,\ 784,\ 3600.
\end{array}
\]
For example, the coefficient \(p_j\) in (2) can be computed as \((\beta-\alpha)^j\sum_{r\ge j}P_r\binom rj\alpha^{r-j}s^{d_P-r}\), where \(P_r\) is the coefficient of \(x^r\). Positivity of the table proves \(K,T,Q>0\) on the entire interval because the Bernstein basis is a nonnegative partition of unity. It follows that \(T\ge2\sqrt{ad}\), strictly for \(x<2\), and hence \(K\ge\sqrt a+\sqrt d\), strictly for \(x<2\). Neither \(A\) nor \(D\) can vanish simultaneously: \(d-a=0\) requires \(x=-1\); at a primitive cube root \(\zeta\) one has \(A(\zeta)=-2\), \(D(\zeta)=2\).

Thus when \(C(z)\ne0\), the reverse triangle inequality gives
\[
 |\Phi_m(z)|\ge \frac{||D|-|A||}{|C|}
              =\frac{K}{\sqrt a+\sqrt d}\ge1,
\tag{3}
\]
with strictness for \(z\ne1\). At the two zeros \(\zeta\) of \(C\), the derivative quotient yields
\[
 \Phi_m(\zeta)=\frac{8+6m+7\zeta}{-2-\zeta}.
\tag{4}
\]
For instance, \(\zeta A'=-14-\zeta\), \(\zeta D'=22+8\zeta\), and \(\zeta C'=-2-\zeta\) there. The squared modulus of (4) is \(\big[(8+6m)^2-7(8+6m)+49\big]/3>1\). At \(z=1\), \(\Phi_m(1)=-1\). So (3) holds everywhere, with equality only at \(1\); in particular no \(\Phi_m\) has a boundary zero.

## 2. Root count of the auxiliary polynomial

On \(-2\pi/3<\theta<2\pi/3\), \(z=e^{i\theta}\), we have \(|D|>|A|\) since \(d-a=(1+x)K>0\). The ratio \(R_m=\Phi_{m+1}/\Phi_m\) has the form
\[
 R_m=z^3\,\frac{1+A/(z^{3m+3}D)}{1+A/(z^{3m}D)}.
\]
Both terms in the fraction are in the open right half-plane, so the difference of their arguments lies in \((-\pi,\pi)\) continuously and equals the principal argument of \(R_m/z^3\). On \(2\pi/3<\theta<4\pi/3\) we have \(|D|<|A|\) and the ratio is
\[
 R_m=\frac{1+z^{3m+3}D/A}{1+z^{3m}D/A},
\]
which likewise gives a continuous principal argument. At each junction the two correction ratios approach the same \(R_m(\zeta)\), because \(\zeta^3=1\). It has positive real part by (4): writing \(b=8+6m\), the real inner product of \(b+7\zeta\) and \(b+6+7\zeta\) is \(b^2-b+28>0\). Thus there is no argument discontinuity in the corrections. Their increments add to zero around the circle, whereas the extra \(3\theta\) on the first arc increases by \(4\pi\). The winding of \(R_m\) is 2, so the argument principle gives \(N(\Phi_{m+1})-N(\Phi_m)=2\), with \(N\) the open-disk root count.

At \(m=0\), the polynomial \(\Phi_0\) has coefficient vector
\[
 (-1,2,-2,2,-2,2,0,0,0,-2,0,2,-2).
\]
Here is an exact Schur/Rouché computation of \(N(\Phi_0)\). For a nonconstant real polynomial \(P\) with constant \(c\), leading coefficient \(b\), actual degree \(r\), and no boundary roots, let \(P^*(z)=z^rP(1/z)\).
If \(|b|>|c|\), replace \(P\) by \((bP-cP^*)/z\), recording one interior zero. If \(|c|>|b|\), replace it by \(cP-bP^*\), recording zero. On the boundary \(|P|=|P^*|\), so strict Rouché proves the root-count relation at every step and preserves boundary nonvanishing. After each replacement divide coefficients by their positive integer gcd. The degree, constant, and leading entries obtained are
\[
\begin{array}{r|r|r}
12&-1&-2\\11&-2&3\\10&8&5\\9&13&42\\8&-292&319\\7&268&1269\\
6&-7408&4823\\5&24915&-13722\\4&29889&32474\\3&286526&19411\\
2&8202385&-9815566\\1&-4926&11441 .
\end{array}
\]
Thus the base count is 8. Consequently \(N(\Phi_m)=2m+8\).

## 3. Long tails and full existence scope

For real \(t>1\), \(F_t=t\Phi_m+z^{N_0}\) has \(N(\Phi_m)\) interior zeros by strict Rouché. At \(t=1\) the sole possible boundary zero is \(1\), and it occurs. Direct calculation gives \(\Phi_m'(1)=-4m-14\); thus \(F_1'(1)=N_0-4m-14=l-m-2>0\). This is a simple root, and its local real branch has \(z'(1)=1/(l-m-2)>0\) as a function of \(t\). It approaches the circle from outside as \(t\downarrow1\), so no interior root is lost. By (1) division by \(1-z\) removes this sole boundary root. Hence \(H_{m,l}\) has \(2m+8\) interior zeros and no unit-circle zeros for all \(l>m+2\).

By reciprocity it suffices to treat \(1\le k\le n/2\). For even \(k\ge8\), choose \(m=k/2-4\), \(l=n-3m-11\); \(n\ge2k\) implies \(l\ge m+5\). Odd \(k\ge3\) are covered by Hare–Jankauskas Theorem 2.9 (its two parity clauses for \(n\)); \(k=1\) by their Proposition 2.6; \(k=4,6\) by their Theorem 2.8. For \(k=2\), their Theorem 2.7 covers exactly the degrees required by the existence direction. This proves the theorem.