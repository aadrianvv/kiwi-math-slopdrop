# Asymptotic cancellation modulo one: three arbitrary shifts, four in progression, and an all-length reduction

Research draft. Proposed proof, pending independent review.

## 1. Scope

Let $\mathbb T=\mathbb R/\mathbb Z$. An additive function $F:\mathbb N\to\mathbb T$ need only satisfy $F(ab)=F(a)+F(b)$ for coprime $a,b$. With distinct nonnegative integer shifts $a_j$, suppose
$$
 \sum_j F_j(n+a_j)\longrightarrow0\qquad(n\to\infty)                  \tag{1}
$$
in the circle. The desired conclusion is
$$
 F_j(n)=\tau_j\log n+V_j(n),\qquad
 \tau_j\in\mathbb R,\qquad \sum_j\tau_j=0,\qquad
 \sum_j V_j(n+a_j)=0\quad(n\ge1),                                     \tag{2}
$$
where $V_j$ are periodic additive functions. For completely additive inputs all $V_j$ will vanish. Conversely (2) implies (1).

**Theorem.** Conclusion (2) holds

* for at most three arbitrary shifts;
* for four shifts in arithmetic progression;
* for any number of shifts if the inputs are integer multiples of one additive function, even allowing separate real multiples of $\log n$ and periodic additive terms to be added.

We also give a reduction for **arbitrary** tuples, including simultaneous logarithmic-probability estimates for all the shift moments (§4). This does not establish (2) for arbitrary length.

[Kátai (1991), p.249](https://acta.bibl.u-szeged.hu/15311/1/math_055_fasc_003_004_249-268.pdf#page=1) proposed the asymptotic question for completely additive functions at arbitrary distinct shifts, crediting Wirsing for two terms. Circle-valued completely additive functions lift to real completely additive functions by choosing lifts at primes. [Hao–Kátai–Phong (2014), Conjecture 5.2, p.273](https://ac.inf.elte.hu/Vol_043_2014/doi/267_43.pdf#page=7) ask it for consecutive shifts and ordinary additive functions. In that formulation this proves the conjecture through four terms. The earlier four-term theorem of Kátai and three-term theorem of [Styer (1991), pp.269–270](https://acta.bibl.u-szeged.hu/15312/1/math_055_fasc_003_004_269-286.pdf#page=1) concern **exact** congruences. Our hypothesis is neither exact congruence nor convergence of a real lift.

We may translate the shifts so the least is zero, since this only changes the starting point in (1), and (2) for the translated problem gives the original conclusion. Put $k=1+\max a_j$ and pad with zero functions, writing $F_i$ for the input at shift $i$, $0\le i<k$. Write $E$ for forward shift in $n$, $\Delta_h=E^h-1$, $\Delta=\Delta_1$, and $e(t)=\exp(2\pi i t)$. A limit in logarithmic probability (denoted $\to_{\rm L}$) uses weights proportional to $1/n$ up to $X$, as $X\to\infty$. Such convergence to zero is preserved by any fixed shift or positive integral dilation, by comparison of reciprocals.

## 2. Polynomial phases on a fixed step

We use the following consequence of [Tao–Teräväinen, Theorem 1.2(i)–(iii)](https://arxiv.org/pdf/1708.02610#page=6). If $W_i$ are additive and $\sum_iW_i(n+i)$ tends in logarithmic probability to a constant, take a subsequence of growing cutoffs on which the logarithmic averages
$$
 C(d)=\lim_X \mathbb E_{n\le X}^{\log} e\Big(\sum_i W_i(n+id)\Big)
$$
exist for all positive integers $d$. Then for each $\epsilon>0$ there is $M$ with
$$
 |C(d)|\ge 1-2\epsilon\qquad (d\ge1,\ (d,M)=1).                       \tag{3}
$$
Indeed $|C(1)|=1$, excluding identically vanishing correlations. The theorem gives a uniform periodic $\epsilon$-approximant transforming under multiplication by units by a Dirichlet character. Take $M$ a common multiple of its period and the character modulus. A generalized limit on the given subsequence agrees with the displayed limits.

Apply this first with $W_i=F_i$. We recall the cube argument from the [finite-support problem, §5](PROOF.md). Put $Q=k!\prod_{p\le2^{k-1}}p$. Then
$$
 \Delta_Q^k F_j(n)\to_{\rm L}0\qquad(0\le j<k).                       \tag{4}
$$
Indeed put $r_i=Q/(j-i)$ for $i\ne j$. For all subsets $S$ of these other indices, make $d_S=d+\sum_{i\in S}r_i$ positive and coprime to $M$ simultaneously. This is possible by CRT: small primes divide every $r_i$ and at each larger prime at most $2^{k-1}$ residues are forbidden. The phases
$$
 e\Big(\sum_\ell F_\ell(n-\sum_{i\in S} i r_i+\ell d_S)\Big)
$$
have limiting logarithmic $L^2$ distance at most $2\sqrt\epsilon$ from suitable unit constants, since fixed translations preserve the averages. Multiply with alternating signs $(-1)^{k-1-|S|}$ in the exponent. All indices but $j$ cancel by toggling their membership in $S$; the surviving phase is $e(\Delta_Q^{k-1} F_j(n+jd))$. Comparing with its translate by $Q$ and removing the fixed translation gives limiting upper $L^2$ distance of $e(\Delta_Q^k F_j(n))$ from 1 at most $2^{k+1}\sqrt\epsilon$. This proves (4) by arbitrariness of $\epsilon$ and of the starting cutoff sequence from which we selected the subsequence.

## 3. Removing prime-power corrections

Fix $F=F_j$ and a prime $p$. Write $A(v)=F(p^{v+1})-F(p^v)$ for $v\ge0$. Then $A(v_p(n))=F(pn)-F(n)$, so (4) gives $\Delta_Q^k A(v_p(n))\to_{\rm L}0$ with the difference taken in $n$: use $\Delta_{pQ}^k$ at $pn$, a finite sum of translates of $\Delta_Q^k$. Every finite valuation pattern at positive arguments occurs on a progression of positive logarithmic density. Hence
$$
 \Delta_Q^k A(v_p(n))=0\qquad(n\ge1).                                 \tag{5}
$$
In particular for $p\nmid Q$ and $p>k$ the value at any multiple of $p$ equals $A(0)$ by the next $k$ steps. For any $p$, put $b=v_p(Q)$ and restrict (5) to $n=Qt$; the sequence $A(b+v_p(t))$ has vanishing $k$-th difference. Its translate by any $p^h>k$ agrees for $t=1,\ldots,k$ and hence everywhere. Thus $A(v)$ is constant for $v\ge b+h$.

Define $U_j$ to be completely additive with value at each prime the corresponding eventual increment. Then $F_j=U_j+V_j$ with $V_j$ periodic additive: only finitely many primes need corrections, and the correction is eventually constant on their powers. For completely additive inputs there is no correction. This construction is linear and removes any periodic additive input (if $L=p^b L'$ is a period, $p\nmid L'$, the value at $L p^w$ is constant in $w\ge0$ but equals $F(p^{b+w})+F(L')$).

Taking $D$ divisible by $Q$ and all periods gives $\Delta_D^k U_j(n)\to_{\rm L}0$; restricting to $Dn$ and using complete additivity yields
$$
 \Delta^k U_j(n)\to_{\rm L}0.                                          \tag{6}
$$
Consequently the periodic function $\sum_j V_j(n+j)$ has identically vanishing $k$-th difference by (1). After multiplication by a fixed positive integer it is constant. Indeed for a period $L$ the gcd over $\mathbb Q[X]$ of $(X-1)^k$ and $X^L-1$ is $X-1$; clear the denominators in Bézout's identity. Multiply the $U_j$ temporarily by that same integer, denoting the new completely additive functions by $W_j$. Thus $\sum W_j(n+j)$ converges **pointwise** to a constant $c\in\mathbb T$.

## 4. All lengths: the moment reduction

We show that, for some single integer $N\ge1$, the completely additive $H_j=N U_j$ satisfy
$$
 \begin{gathered}
 \sum_j H_j(n+j)\longrightarrow0\quad\text{pointwise},\\
 G_0:=\sum_j H_j=0\quad\text{identically},\qquad
 \Delta^m G_m(n)\to_{\rm L}0,\quad G_m:=\sum_j j^m H_j
       \qquad(1\le m<k).
 \end{gathered}\tag{7}
$$
In particular $G_1(n)=\sigma\log n$ for some real $\sigma$ if $k\ge2$, by the following input, also used below:
$$
 \text{completely additive }J,\quad \Delta J(n)\to_{\rm L}0
 \quad\Longrightarrow\quad J(n)=s\log n\ \ (s\in\mathbb R).             \tag{8}
$$
This is [Kátai–Phong, *Multiplicative functions with small increments* (2017), Theorem B, p.107](https://ac.inf.elte.hu/Vol_046_2017/doi/105_46.pdf#page=3) for $B=1$, applied to $e(J)$: boundedness converts the probability limit into their harmonic absolute-mean estimate. We are **not** applying a theorem about ordinary complex higher differences of $e(J)$ to circle differences of $J$.

For the proof of (7), from any cutoff sequence pass to one on which the laws of the arrays $(W_j(n+t))_{j,t\ge0}$ (with $0\le j<k$) converge, using compactness. By (6), the limiting array is almost surely $(P_j(t))$, with circle-valued polynomials of degree $<k$, meaning real polynomials reduced modulo one. Indeed a sequence with zero $k$-th difference is given by its first $k$ Newton coefficients, which we may lift to real numbers. Thus
$$
 K(t,d):=\sum_j P_j(t+jd)
$$
is also polynomial of total degree $<k$ mod one, for nonnegative integers $t,d$. By stationarity, $K(t,d)$ has the law of $K(0,d)$.

We claim that for one fixed integer $L\ge1$ depending only on $k$, $L K(0,d_0)$ is deterministic for every $d_0\ge0$. Use two parameters. Put $R=(k^2)!$, $a_i=1+i R$, $A=\prod_i a_i$, $b_\ell=R(1+\ell A)$ for $0\le i,\ell<k$. The pairs $(a_i,b_\ell)$ are primitive. Tensor-product Lagrange interpolation at $(0,0)$ from this grid, for polynomials of degree $<k$ in each variable, has fixed rational weights $c_{i\ell}/L$ with $c_{i\ell}\in\mathbb Z$.

Given (3) for the $W_j$, choose $h,g>0$ so that all $d_{i\ell}=d_0+a_i h+b_\ell g$ are coprime to $M$. Each prime $p\le k^2$ forbids just one value of $h\bmod p$, since all pairs reduce to $(1,0)$. At a larger prime at most $k^2$ affine lines in $\mathbb F_p^2$ are forbidden, by primitivity, so again there is a choice. Use CRT. Applying interpolation before reducing modulo one, to the polynomial in $x,y$ formed by substituting $d=d_0+x h+y g$, gives
$$
 L K(0,d_0)=\sum_{i,\ell} c_{i\ell} K(0,d_{i\ell})\quad\text{in }\mathbb T. \tag{9}
$$
Every $e(K(0,d_{i\ell}))$ is within $2\sqrt\epsilon$ in $L^2$ of a constant by (3). Thus the $L^2$ distance of the phase on the left of (9) from a constant is at most $2\sqrt\epsilon\sum_{i,\ell} |c_{i\ell}|$. Letting $\epsilon\downarrow0$ proves determinism.

Write $c_d$ for the deterministic values just obtained. Then $L\sum W_j(n)$ tends in logarithmic probability along this subsequence to $c_0$. Replacing $n$ by $qn$ preserves this for any fixed positive integer $q$ (the tail from $X$ to $qX$ has bounded harmonic weight). By complete additivity $L\sum W_j(q)=0$ for every $q$, hence $c_0=0$. Similarly, for $d=q>0$ use the dilation by $q$:
$$
 L\sum W_j(qn+jq)=L\sum W_j(n+j),
$$
so $c_q=c_1=Lc$. The polynomial $L K(0,d)$ has degree $<k$ modulo one, so equality at $d=1,\ldots,k$ to the same constant implies equality at $d=0$ by the $k$-th difference identity. Hence $Lc=0$ and
$$
 L K(t,d)=0\quad\text{almost surely for all nonnegative }t,d.          \tag{10}
$$

To extract (7), lift $P_j(x)$ to $\sum_{r<k}u_{jr}x^r$. By (10) the real polynomial $L\sum P_j(t+jd)$ takes integer values at the integer grid $0\le t,d<k$, so all its ordinary coefficients are rational with denominator dividing a fixed integer depending only on $k$, by grid interpolation. Its coefficient at $t^{r-m}d^m$ is $L\binom rm\sum_j j^m u_{jr}$ for $m\le r<k$. Clearing also the finitely many binomial factors, and using that $\Delta^m x^r$ vanishes for $r<m$ and has integer value at 0 otherwise, gives (7) in this limiting law after a fixed further multiplication. These multipliers are independent of the subsequence, proving (7) on the full sequence.

## 5. Removing bounded torsion and one-function recurrences

If a completely additive $U$ satisfying (6) is logarithmic after multiplication by a positive integer $m$, it was logarithmic already. Indeed if $mU=s\log n$, then $J=U-(s/m)\log n$ has $mJ=0$ and $\Delta^k J\to_{\rm L}0$. With $D=m k!$, expand $E^D=(1+\Delta)^D$: all $\binom D\ell$ for $1\le\ell<k$ are divisible by $m$, and terms with $\ell\ge k$ tend to zero in logarithmic probability. Thus $\Delta_D J\to_{\rm L}0$; sampling $Dn$ gives $\Delta J\to_{\rm L}0$. Now (8) applies, and a finite-valued logarithm is identically zero. Here and below $t\log n=0$ mod one for all $n$ forces $t=0$ by taking consecutive differences.

We will use a pointwise lemma: if $U$ is completely additive and $P(E)U(n)\to0$ in $\mathbb T$ for a nonzero $P\in\mathbb Z[X]$ with $P(1)=0$, then some positive integer multiple of $U$ is logarithmic.

First, for each $q\ge1$ let $P_q(X)$ be the resultant of $P(Y)$ and $X-Y^q$ in $Y$. Its roots are the $q$-th powers of those of $P$, counted with multiplicity; $P_q(Y^q)$ is divisible by $P(Y)$ over $\mathbb Q$, and $P_q(1)=0$. After clearing denominators this gives $m_q P_q(E^q)U\to0$, and hence $m_q P_q(E)U\to0$ by restriction to $qn$. We may remove any initial $X$-power from $P$ before this argument, as that just shifts the convergence. The common roots of the $P_q$ then consist only of 1. Indeed any common root occurs as a power of one fixed nonzero root infinitely often, hence is a root of unity; taking $q$ divisible by the orders of all root-of-unity roots leaves only 1 among such images. A finite gcd and Bézout over $\mathbb Q$ yield $m\Delta^r U\to0$ for fixed $m,r\ge1$.

Write $J=mU$. For $r=1$ use (8). Otherwise put $b=r-1$ and take a real lift $T(n)$ of $\Delta^b J(n)$ with $T(n+1)-T(n)\to0$, by choosing successive increments in $[-1/2,1/2)$. Since $J(2n)=J(n)+J(2)$,
$$
 T(n)-\sum_{i=0}^{b}\binom bi T(2n+i)
$$
is integer-valued. Its increments tend to zero, so it is eventually a constant $z$. Thus
$$
 T(x)=2^{-b} T(\lfloor x/2\rfloor)-2^{-b}z+o(1)
$$
for integers $x\to\infty$, and $T(x)\to-z/(2^b-1)$ by contraction. Hence $(2^b-1)\Delta^b J\to0$ and downward induction proves the lemma. In this and the following contractions, an identity after subtracting the fixed point of the form $u(n)=\sum c_i u(\lfloor n/d_i\rfloor)+o(1)$ with $d_i>1$ and $\sum|c_i|<1$ first gives boundedness by induction and then convergence to zero by taking the upper limit of $|u|$.

Return to (7). Modulo functions $s\log n$, we have the two relations $\sum_j H_j=\sum_j j H_j=0$ (with the second vacuous if $k=1$). For at most three nonzero positions, the $H_j$ therefore have the form
$$
 m H_j=b_j U+s_j\log n,\qquad b_j\in\mathbb Z,\quad s_j\in\mathbb R,      \tag{11}
$$
for one completely additive $U$ and fixed $m>0$: solve the two linear equations for any two positions after multiplying by their separation. This form also holds for the proportional inputs of §1 by linearity of the prime-power reduction. If some positive integer multiple of $U$ is logarithmic, so are multiples of all $H_j$. Otherwise $\sum b_j=\sum s_j=0$ by $G_0=0$. Unless all $b_j$ vanish, the first line of (7) gives $P(E)U\to0$ for $P(X)=\sum b_j X^j$, since the logarithmic terms sum to $o(1)$. The pointwise lemma applies. In all cases the torsion argument now shows every $U_j$ logarithmic.

## 6. The four-term lifting argument

If the four positions are $0,d,2d,3d$, sample the first line of (7) at $dn$ and use $G_0=0$ and complete additivity. This gives the same pointwise hypothesis on four **consecutive** shifts for the completely additive $H_{id}$. We can reapply §§2–4 with $k=4$, so relabel after a fixed further multiplication. By (7) and (8) we can add logarithms to positions 0 and 1, opposite in sign, so that both $\sum H_i$ and $\sum iH_i$ are identically zero. This preserves all the limits in (7). Thus
$$
 (H_0,H_1,H_2,H_3)=(A,-2A+B,A-2B,B)
$$
for completely additive $A,B$. Since $G_3-3G_2=6B$, (7) gives $6\Delta^3 B\to_{\rm L}0$. Multiplying by 6 once more, we have
$$
 \Delta^2 V(n)\to0\quad\text{pointwise},\qquad V(n)=A(n)+B(n+1),
 \qquad \Delta^3 B(n)\to_{\rm L}0.                                     \tag{12}
$$
Put $D(m)=B(m+1)-B(m)$ and $\theta(n)=D(2n+1)$. Compare $\Delta_2^2 V(2n)$, which tends to zero, with $\Delta^2 V(n)$. Their difference is $-\Delta^2\theta(n)$, because $A(2n)=A(n)+A(2)$ and $B(2n+1)-B(n+1)=B(2)-\theta(n)$. Hence
$$
 \Delta^2\theta(n)\longrightarrow0\quad\text{pointwise}.               \tag{13}
$$

The exact dilation identities $D(m)=\sum_{j=0}^{q-1}D(qm+j)$ give
$$
 \theta(n)=D(6n+3)+D(6n+4)+D(6n+5)=\theta(3n+1)+D(3n+2).
$$
Taking $n=2t+1,4t$ respectively gives
$$
 \begin{aligned}
 \theta(2t+1)&=\theta(6t+4)+\theta(3t+2),\\
 \theta(4t)&=\theta(12t+1)+\theta(3t)-\theta(6t+1),
 \end{aligned}                                                          \tag{14}
$$
where $D(6t+2)=D(3t+1)-D(6t+3)$ in the second line.

Take a real lift $T(n)$ of $\theta(n)$ with $\Delta^2 T(n)\to0$, by lifting initial values and recursively taking the second differences in $[-1/2,1/2)$. Write $u(n)=\Delta T(n)$. Then $u(n+1)-u(n)\to0$. The left side minus the right side of the first line of (14), evaluated with $T$, is integer-valued with second differences tending to zero, so is eventually $at+b$ with $a,b$ integers. Taking first differences gives
$$
 2u(2t)-6u(6t)-3u(3t)=a+o(1).
$$
Since bounded changes of the argument of $u$ cost $o(1)$, this implies
$$
 u(x)=\tfrac13 u(\lfloor x/3\rfloor)-\tfrac12 u(\lfloor x/2\rfloor)-a/6+o(1).
$$
The absolute coefficient sum is $5/6$, so $u(x)\to-a/7$.

Now $S(n)=7T(n)+an$ lifts $7\theta(n)$ and satisfies $S(n+1)-S(n)\to0$. Both discrepancies in (14) evaluated with $S$ are integers with increments tending to zero, hence eventually constants $c_1,c_2$. Compare the second identity at $t$ with the first at $2t$, replacing arguments differing by bounded amounts at cost $o(1)$. Subtracting gives
$$
 2 S(6t)-S(3t)=c_2-c_1+o(1).
$$
Thus $S(x)=S(\lfloor x/2\rfloor)/2+(c_2-c_1)/2+o(1)$, so $S(x)\to c_2-c_1$ and $7D(2n+1)\to0$ in the circle.

For even $m$, both $m-1$ and $m+1$ are odd. Using $\Delta^2 D(m-1)\to_{\rm L}0$ from (12), we conclude $14D(m)\to_{\rm L}0$ on all integers. By (8), $14B$ is logarithmic. Equation (12) now gives $\Delta^2(14A)\to0$ pointwise; the one-function lemma shows a multiple of $A$ logarithmic as well. Undoing the finite multiplications and logarithmic adjustments by §5 proves that all the original completely additive parts $U_j$ are logarithmic.

Finally, in each proved case write $U_j(n)=\tau_j\log n$. The identity $G_0=0$ in (7) forces $\sum_j\tau_j=0$ in $\mathbb R$. Hence $\sum_j V_j(n+j)$ tends to zero and is periodic, so vanishes everywhere. This proves (2).
