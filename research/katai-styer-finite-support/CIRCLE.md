# Asymptotic cancellation of shifted additive functions modulo one

Research draft. Proposed proof, pending independent review.

## 1. Statement

Let $\mathbb T=\mathbb R/\mathbb Z$, write $\|x\|$ for distance to zero there and put $e(x)=\exp(2\pi i x)$. An additive function $F:\mathbb N\to\mathbb T$ satisfies $F(ab)=F(a)+F(b)$ for coprime $a,b$; a completely additive function satisfies this without the coprimality restriction.

**Theorem.** Fix any finite set of distinct nonnegative integer shifts $a_j$. Suppose the additive functions $F_j$ satisfy
$$
 \sum_j F_j(n+a_j)\longrightarrow0\qquad(n\to\infty)                    \tag{1}
$$
in the circle. Then
$$
 \begin{gathered}
 F_j(n)=\tau_j\log n+V_j(n),\qquad
 \tau_j\in\mathbb R,\qquad \sum_j\tau_j=0,\\
 \sum_j V_j(n+a_j)=0\quad(n\ge1),
 \end{gathered}                                                        \tag{2}
$$
with periodic additive $V_j$. For completely additive inputs every $V_j$ vanishes. Conversely (2) implies (1).

[Kátai (1991), p.249](https://acta.bibl.u-szeged.hu/15311/1/math_055_fasc_003_004_249-268.pdf#page=1) proposed this asymptotic question for completely additive functions at arbitrary distinct shifts, crediting Wirsing for two terms. Circle-valued completely additive functions lift to real completely additive functions by choosing lifts at primes. [Hao–Kátai–Phong (2014), Conjecture 5.2, p.273](https://ac.inf.elte.hu/Vol_043_2014/doi/267_43.pdf#page=7) ask it for consecutive shifts and ordinary additive functions. These formulations are both covered. The earlier four-term theorem of Kátai and three-term theorem of [Styer (1991), pp.269–270](https://acta.bibl.u-szeged.hu/15312/1/math_055_fasc_003_004_269-286.pdf#page=1) concern **exact** congruences. Our hypothesis is neither exact congruence nor convergence of a real lift.

Pad the input with zeros and use positions $0,\ldots,k-1$. Write $E$ for forward shift in an integer variable, $\Delta_h=E^h-1$, $\Delta=\Delta_1$. A limit in logarithmic probability (denoted $\to_{\rm L}$) uses weights proportional to $1/n$ up to $X$ as $X\to\infty$. Convergence to zero in this sense is preserved by a fixed shift or positive integral dilation by comparison of reciprocals.

The main step is a finite linear dependence principle (§3). Its proof uses an auxiliary stationary process and primes, but the resulting identities are exact and have finite support. They turn approximate first and second difference equations into dilation equations with a contracting inverse. This permits induction on the length without assuming any higher-order Elliott conjecture.

## 2. From prime constraints to polynomial sequences

We prove a stationary lemma. Fix the number of positions $r\ge1$, and put
$$
 B=\prod_{p\le 2^{r-1}}p,\qquad Q=r!\, B.
$$
Let $(X_j(t),Z)_{0\le j<r,\ t\in\mathbb Z}$ have a law invariant under advancing the sequences by one and replacing $Z$ by $Z+1$, with circle-valued $X_j$ and $Z$ Haar distributed on the profinite integers. Thus residues of $Z$ at distinct primes are independent uniform variables, but we require no independence from the sequences. Put
$$
 R_d(t)=\sum_{j=0}^{r-1}X_j(t+jd).
$$
Suppose that for each prime $p$ some fixed $\lambda_p\in\mathbb T$ satisfies
$$
 \Pr(Z+t\equiv0\bmod p,\ R_p(t)\ne\lambda_p)\le C/p^2                 \tag{3}
$$
for all $t$, with a common $C$. Then almost surely
$$
 \Delta_Q^r X_j(t)=0\qquad(0\le j<r,\ t\in\mathbb Z).                  \tag{4}
$$

### 2.1. Discarding the congruence on a subsequence of prime blocks

This is a version of the prime-residue entropy argument of [Tao–Teräväinen, §3](https://arxiv.org/pdf/1708.02610#page=15). For $H=2^m$ let $\mathcal P_m$ be the primes in $[H,2H)$, $Z_m$ their residue vector and $Z_{<m}$ the earlier vectors. Fix $0<\eta<1/2$, round each $X_j(t)$ to a finite alphabet within $\eta/(4r)$ and take the rounded block $Y_m$ at $1\le t\le 2rH$. Use natural logarithms and set
$$
 h_m=H^{-1}\mathsf H(Y_m\mid Z_{<m}),\qquad
 I_m=I(Y_m;Z_m\mid Z_{<m}).
$$
By conditional subadditivity over the two halves of $Y_{m+1}$ and stationarity (the translation of all conditioning residues is bijective),
$$
 h_{m+1}\le h_m-H^{-1} I_m,\qquad \sum_m H^{-1} I_m<\infty.
$$

For $p\in\mathcal P_m$, mark $u=1,\ldots,H$ if the rounded sum for $R_p(u)$ has distance $>\eta/2$ from $\lambda_p$. The block reveals these marks. They specify $J_p$ distinct residues $-u\bmod p$, where $J_p$ counts marks. Under the actual law the probability that $Z\bmod p$ lies in this random set is at most $CH/p^2\le C/p$, by (3). If the residue were a fresh uniform value independent of the block, the probability would be
$$
 \mathbb E J_p/p\ \ge\ \tfrac12\,\Pr(\|R_p(0)-\lambda_p\|>\eta).
$$
Independence of the residue coordinates and conditional entropy subadditivity give $I_m\ge\sum_{p\in\mathcal P_m} I(Y_m;Z\bmod p\mid Z_{<m})$. Each summand is relative entropy against the joint law keeping $(Y_m,Z_{<m})$ but replacing the residue with an independent uniform one. By Pinsker's inequality,
$$
 I_m\ \ge\ 2\sum_{p\in\mathcal P_m}
 \left(\tfrac12\Pr(\|R_p(0)-\lambda_p\|>\eta)-C/p\right)_+^2 .
$$
Since $|\mathcal P_m|/H\asymp1/m$, the average over the block of the probabilities on the right has lower limit zero, by Cauchy–Schwarz. Taking arbitrarily small $\eta$ shows that along some $H\to\infty$
$$
 \frac1{|\mathcal P_m|}\sum_{p\in\mathcal P_m}
     \mathbb E |e(R_p(0)-\lambda_p)-1|^2\longrightarrow0.
$$
In particular, by stationarity, for
$$
 b(d)=\|e(\Delta_Q R_d(0))-1\|_{L^2},
$$
the block averages of $b(p)^2$ tend to zero on that subsequence.

### 2.2. Transfer to coprime steps

Put $W=\prod_{p<w}p$. Along the same dyadic subsequence,
$$
 \lim_{w\to\infty}\limsup_H
 \operatorname{Avg}_{H\le d<2H,\ (d,W)=1} b(d)^2=0.                    \tag{5}
$$
Indeed $b(d)^2=2-2\Re\int\prod_j f_j\circ T^{jd}$, with $T$ the invertible stationary shift and $f_j=e(\Delta_Q X_j(0))$. Use [Frantzikinakis–Host–Kra, *The polynomial multidimensional Szemerédi theorem along shifted primes*, Proposition 3.6, p.10](https://sites.math.northwestern.edu/~kra/papers/primes-poly.pdf#page=10). For each unit $a$ modulo $W$ it permits replacing
$$
 \frac{\varphi(W)}{W}\,\mathbf1_{\mathbb P}(Wn+a)\log(Wn+a)
$$
by 1 against these products at $d=Wn+a$, in averages from $1$ to $N$, with maximal $L^2$ error over $a$ tending to zero as first $N\to\infty$, then $w\to\infty$. Integrate, subtract the two initial intervals giving the dyadic range and average over unit residues. For fixed $W$ rounding endpoints has negligible effect; the resulting prime weight is $(\log p)/H$, asymptotically the uniform prime weight on this block by the prime number theorem. This proves (5).

### 2.3. A randomized cube with a fixed final step

Fix $j$. For integers $c_i$ indexed by $i\ne j$, put $h_i=(j-i)c_i$. The elementary cube cancellation gives, for any integer $d$,
$$
 \left\|e\left(\left(\prod_{i\ne j}\Delta_{h_i}\right)\Delta_Q X_j(0)\right)-1\right\|_{L^2}
 \ \le\ \sum_{S\subseteq\{i:i\ne j\}} b\left(d+\sum_{i\in S}c_i\right).     \tag{6}
$$
Indeed form the alternating sum of $\Delta_Q R_{d+\sum_{i\in S}c_i}(-\sum_{i\in S}i c_i)$. Toggling $i$ cancels its contribution; for $j$ this is the product of differences based at $jd$. Apply the triangle inequality for products of phases and stationarity.

For $w$ large enough that $B\mid W$, choose $a_i$ independently uniformly among the representatives in $[0,W)$ of multiples of $B$ mod $W$. Expand each factor in a product of $r-1$ copies of $\Delta_Q$ via
$$
 \Delta_Q=\Delta_{(j-i)a_i+Q}-E^Q\Delta_{(j-i)a_i}.
$$
Each term, apart from a sign and a translation, is as on the left of (6) before taking phases, with the extra final $\Delta_Q$ retained and with
$$
 c_i=a_i+\epsilon_i Q/(j-i),\qquad \epsilon_i\in\{0,1\}.
$$
For **each term separately** the $c_i$ are still independent uniform multiples of $B$ modulo $W$. Conditional on the $c_i$, choose $d\bmod W$ uniformly among residues for which **all** $d+\sum_{i\in S}c_i$ are units. This is possible: at primes dividing $B$ only zero is forbidden for $d$, and at larger primes at most $2^{r-1}<p$ residues are forbidden. Every corner is marginally uniform among the units modulo $W$. Indeed simultaneous multiplication of the $c_i$ and $d$ by any unit preserves this joint law, and the units act transitively on themselves.

Choose $d$ uniformly in $[H,2H)$ with its given residue. For fixed $w$, each corner step therefore averages $b$ as the uniform coprime average up to $o_{H\to\infty}(1)$: its offset is bounded in terms of $w,r$, and each residue contains $H/W+O(1)$ representatives. By (5), Cauchy–Schwarz and (6), the expected $L^2$ bound for each term goes to zero in the indicated order. Summing the bounds by the same phase triangle inequality (translations cost nothing), the left side for $\Delta_Q^r X_j(0)$ is zero, since the full expanded difference is fixed, independent of the random choices. This includes the empty product when $r=1$. Stationarity and countability give (4).

## 3. A finite linear dependence principle

Keep $r,Q$ as in §2. Introduce formal variables $x_{j,t}$ for $0\le j<r,\ t\in\mathbb Z$, and $y_d$ for positive integers $d$. Use the relations
$$
 \sum_{j=0}^{r-1} x_{j,d(m+j)}=y_d\qquad(m\in\mathbb Z,\ d\ge1).          \tag{7}
$$
If integers $c_a$ of finite support on the positive integers satisfy
$$
 \sum_a c_a a^\ell=0\qquad(0\le\ell<r),
$$
then
$$
 \sum_a c_a y_{Qa}=0                                                  \tag{8}
$$
is a **finite integer linear combination** of (7).

First prove (8) for any assignment of circle values satisfying (7). Take a uniformly sampled integer $n\in[1,N]$ and a subsequential limiting law of the arrays $x_{j,n+t}$ together with $n$ in the profinite integers. By compactness such a law exists, is stationary by the negligible boundary, and has Haar residue marginal. On $Z+t\equiv0\bmod d$ we have $R_d(t)=y_d$ almost surely for every $d$, since these closed constraints hold at the finite stage. In particular (3) holds with $C=0$. By (4) each $X_j(Qs)$ is a polynomial of degree $<r$ in integer $s$ modulo one: choose real lifts of its first $r$ Newton coefficients. Condition on $Z$ divisible by every $Qa$ in (8), an event of positive probability. On that event $y_{Qa}=\sum_j X_j(Qaj)$ for every such $a$, so (8) follows by polynomial annihilation.

Now take the free abelian group on all the variables modulo the subgroup generated by (7). If the left side of (8) were nonzero there, some homomorphism of that group to $\mathbb T$ would detect it. Indeed map its cyclic subgroup nontrivially into $\mathbb T$, and extend one generator at a time, solving any necessary multiplication equation by divisibility of $\mathbb T$. This would contradict the circle assignment result. Membership in the generated subgroup proves the asserted finite identity. No control on the size of this identity is needed.

## 4. Two pointwise dilation deductions

Let $A_0,\ldots,A_{r-1}$ be completely additive into $\mathbb T$ and write
$$
 U(n)=\sum_j A_j(n+j),\qquad G(n)=\sum_j A_j(n).
$$
We prove:
$$
 \begin{array}{ll}
 \Delta U(n)\to0 &\Longrightarrow\ G(n)=s\log n\text{ for some real }s;\\[2mm]
 \Delta^2 U(n)\to0 &\Longrightarrow\ b\Delta U(n)\to0
                   \text{ for some positive integer }b .
 \end{array}                                                         \tag{9}
$$
Both hypotheses concern **pointwise** convergence. Call a sequence slow if its first difference tends to zero; changing its argument by any fixed bounded amount costs $o(1)$.

### 4.1. Transferring the finite identities

Fix any coefficients in (8) and choose a finite representation by (7). Let $L$ be a common multiple of all $d$ occurring in it and of the $Qa$ in (8). Write $N=L\lfloor n/L\rfloor$. Only finitely many arguments are used, so for all large $n$ they are positive.

If $U$ is slow, substitute $x_{j,t}=A_j(N+t)$. The left side of (7) becomes exactly
$$
 G(d)+U(N/d+m)=G(d)+U(\lfloor n/d\rfloor)+o(1).
$$
Consequently
$$
 \sum_a c_a\big[G(a)+U(\lfloor x/a\rfloor)\big]\longrightarrow0
 \qquad (x\to\infty),                                                \tag{10}
$$
where $x=\lfloor n/Q\rfloor$ takes all large integer values and the $G(Q)$ term cancels.

If instead $v=\Delta U$ is slow, substitute $x_{j,t}=\Delta_L A_j(N+t)$. The left side of (7) is now
$$
 \Delta_{L/d} U(N/d+m)=(L/d)v(\lfloor n/d\rfloor)+o(1).
$$
This gives
$$
 \sum_a c_a\frac L{Qa}\,v(\lfloor x/a\rfloor)\longrightarrow0.         \tag{11}
$$
In both arguments the replacement errors remain $o(1)$ because the identity is finite and fixed before $n\to\infty$.

### 4.2. Real lifts and contraction

Let $S_q T(x)=T(\lfloor x/q\rfloor)$ for integer $q\ge2$, with small initial values immaterial. A slow circle sequence has a slow real lift by taking successive differences in $[-1/2,1/2)$. For such a lift $T$ any fixed integer polynomial in $S_q$ applied to $T$ is still slow. If its residue modulo one converges, the real sequence converges: the nearest integer to its difference from a fixed lift of the limit is eventually constant by slowness.

We use the elementary implication for real sequences
$$
 (S_q-\rho)u(x)\to c,\quad \rho>1
 \quad\Longrightarrow\quad u(x)\to c/(1-\rho).
$$
Indeed after subtracting the fixed point, $u(x)=\rho^{-1}u(\lfloor x/q\rfloor)+o(1)$, first giving boundedness by induction and then zero upper limit of the absolute value. Iterate this for products of factors.

In (11) take $a=2^i$ for $0\le i\le r$ with coefficients $c_{2^i}=[z^i]\prod_{\ell=0}^{r-1}(z-2^\ell)$. They satisfy the annihilation requirements of §3. With $M=L/(Q2^r)$, (11) is
$$
 M\prod_{\ell=0}^{r-1}(S_2-2^{\ell+1})v\longrightarrow0\quad\bmod 1.
$$
The same expression on a slow real lift tends to an integer. Contraction through all factors shows that the lift tends to a rational number. Clearing its denominator proves the second part of (9).

### 4.3. The root at one

For (10) take $a=q^i$ with coefficients from $P_q(z)=\prod_{\ell=0}^{r-1}(z-q^\ell)$. The term involving $G$ is fixed, so $P_q(S_q)T$ converges in $\mathbb R$ for a slow real lift $T$ of $U$. Contracting through all factors except $S_q-1$ shows that
$$
 T(qn)-T(n)\longrightarrow b_q\in\mathbb R
$$
for every $q\ge2$. The same holds for the increments by $\log q$ of $f(t)=T(\lfloor e^t\rfloor)$ as $t\to\infty$, by slowness. Let $a=\log 2$ and smooth by $g(t)=a^{-1}\int_0^a f(t+u)\,du$. Then $g(t+\log q)-g(t)\to b_q$, whereas writing this difference as
$$
 \frac1a\int_0^{\log q}\big(f(t+a+u)-f(t+u)\big)\,du
$$
gives limit $b_2\log q/a$. Thus $b_q=s\log q$ with a common real $s$.

It follows that $T(\lfloor x/d\rfloor)-T(x)\to-s\log d$ for every fixed $d$. Equation (10) now shows that the completely additive $G(d)-s\log d$ is killed by every integer relation of §3, in particular by the $r$-th forward difference at each positive integer. It is therefore given by some real polynomial $P$ of degree $<r$ reduced modulo one. For fixed $q\ge1$, $P(qt)-P(t)-P(q)$ is integer-valued at all positive integers $t$ by complete additivity, hence also at $t=0$ by finite differences. This gives $P(q)\in\mathbb Z$ for every $q$, proving the first part of (9).

## 5. Descending the number of terms

Suppose $\Delta U\to0$ for $U$ as in (9). We claim **some fixed positive integer multiple of each $A_j$ is logarithmic**. This follows by induction on $r$. For $r=1$ it is the first part of (9). In general that part gives $\sum_j A_j(n)=s\log n$. Subtract $s\log n$ from $A_0$; the hypothesis persists and the modified sum of functions is zero. Hence the modified $U$ is $\Delta W$, where $W(n)$ is a sum at the $r-1$ consecutive positions with completely additive coefficients
$$
 D_i=\sum_{j>i} A_j\qquad(0\le i<r-1).
$$
Thus $\Delta^2 W\to0$. By the second part of (9), $\Delta(bW)\to0$ for some integer $b>0$. Apply induction to $bW$. Recovering the $A_j$ by differences of the tail sums, and restoring the logarithm, proves the claim.

## 6. Ordinary additivity and removal of torsion

Return to (1). Sample $n$ with the harmonic weights through $X$ and pass to any subsequential limiting law of $F_j(n+t)$ together with the residue coordinate $n$ in the profinite integers. Negative or zero arguments can be filled arbitrarily. The law is stationary with Haar residue marginal by translation of the harmonic weights. It satisfies (3) with $r=k$, $C=k$, and $\lambda_p=\sum_j F_j(p)$. Indeed if $p\mid n+t$ but $p^2$ divides none of $n+t+jp$, then
$$
 \sum_j F_j(n+t+jp)
   =\sum_j F_j(p)+\sum_j F_j((n+t)/p+j),
$$
and the last sum tends to zero for each fixed $p,t$ by (1). The exceptional residue classes have total probability at most $k/p^2$. Thus (4) and compactness give
$$
 \Delta_Q^k F_j(n)\to_{\rm L}0 \qquad\text{for each }j,                \tag{12}
$$
with $Q$ from §2 for $r=k$.

Fix $F=F_j$. For each prime $p$, write $A(v)=F(p^{v+1})-F(p^v)$ for $v\ge0$. Since $A(v_p(n))=F(pn)-F(n)$, (12) implies $\Delta_Q^k A(v_p(n))\to_{\rm L}0$ with differences in $n$: use $\Delta_{pQ}^k$ at $pn$, a finite sum of translates of $\Delta_Q^k$. Each finite pattern of exact valuations at positive arguments occurs on an arithmetic progression of positive logarithmic density. Hence
$$
 \Delta_Q^k A(v_p(n))=0\qquad(n\ge1).
$$
For $p\nmid Q$ with $p>k$ this means $A$ is constant, since at a multiple of $p$ the next $k$ steps all have valuation zero. For any $p$, put $b=v_p(Q)$ and take $n=Qt$; the sequence $A(b+v_p(t))$ has vanishing $k$-th difference. Its translate by $p^h>k$ agrees for $t=1,\ldots,k$, hence everywhere. Thus $A(v)$ is constant for $v\ge b+h$.

Define $U_j$ to be completely additive with value at each prime the corresponding eventual increment. Then $F_j=U_j+V_j$ with $V_j$ periodic additive: only finitely many primes need corrections, and each correction is eventually constant on the powers of that prime. For completely additive inputs there is no correction. Taking $D$ divisible by $Q$ and all periods gives $\Delta_D^k U_j(n)\to_{\rm L}0$; restricting to $Dn$ and using complete additivity yields
$$
 \Delta^k U_j(n)\to_{\rm L}0.                                         \tag{13}
$$
By (1) and (13), $\sum_j V_j(n+j)$ is periodic with identically vanishing $k$-th difference. After multiplication by a fixed positive integer it is constant: for a period $L$, the gcd over $\mathbb Q[X]$ of $(X-1)^k$ and $X^L-1$ is $X-1$, so use Bézout and clear denominators. Thus the same multiple of $\sum_j U_j(n+j)$ tends pointwise to a constant, and §5 applies. We obtain $mU_j(n)=s_j\log n$ for some common positive integer $m$ and real $s_j$.

Finally $J(n)=U_j(n)-(s_j/m)\log n$ is completely additive, $mJ=0$, and $\Delta^k J\to_{\rm L}0$. With $D'=m k!$, expand $E^{D'}=(1+\Delta)^{D'}$: all $\binom{D'}{\ell}$ for $1\le\ell<k$ are divisible by $m$, and higher difference terms tend to zero in logarithmic probability. Thus $\Delta_{D'}J\to_{\rm L}0$; sampling $D'n$ gives $\Delta J\to_{\rm L}0$. By [Kátai–Phong, *Multiplicative functions with small increments* (2017), Theorem B, p.107](https://ac.inf.elte.hu/Vol_046_2017/doi/105_46.pdf#page=3) with modulus 1 applied to $e(J)$, we have $J(n)=t\log n$ for some real $t$: boundedness converts the probability limit into their harmonic absolute-mean hypothesis. Since $mJ=0$, $mt\log n$ is integer-valued, and its consecutive differences tend to zero, forcing $t=0$.

Therefore $U_j(n)=\tau_j\log n$. As a fixed multiple of $\sum_j U_j(n+j)$ converges, the corresponding multiple of $(\sum_j\tau_j)\log n$ converges modulo one. Comparing $n$ and $qn$ for each fixed positive integer $q$, and again using consecutive differences of the logarithm, proves $\sum_j\tau_j=0$ in $\mathbb R$. Now (1) gives $\sum_j V_j(n+j)\to0$; by periodicity the sum vanishes everywhere. This proves (2).
