# The many-picks secretary problem: a sharp failure equivalent and uniform finite-horizon bounds

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This is a self-posed asymptotic question about a classical sequence, not a claim that the many-picks limit below was explicitly conjectured in the original literature.

## 1. Statement

There are $N\ge1$ distinct candidates in uniform random order. Observe relative ranks, make at most $m\ge1$ irrevocable picks and win if the overall best is among them. This is the multiple-chance, **one best** objective, not maximization of the sum of ranks or selection of all the top $m$. Let $P_{N,m}$ denote the optimal win probability and $R_{N,m}$ the number of initial indices rejected at the optimal threshold with $m$ picks available, taking rejection at ties. Thus the first eligible index is $R_{N,m}+1$.

Write $e=\exp(1)$. Define
$$
 g_0(x)=\mathbf1_{\{x\ge0\}},\qquad
 g_j(x)=\min\left(1,\int_{-\infty}^x g_{j-1}(y)\,dy\right)
 \quad(j\ge1),\qquad t_j=\min\{x:g_j(x)=1\}.
$$
Put
$$
 \ell_j=e^{-t_j},\qquad F_m=\sum_{j>m}\ell_j,\qquad
 p_j=\exp(j-e\,t_j),\qquad H=\sum_{j\ge1}p_j\log(1/p_j),\qquad
 C=\left(\frac{e+H}{\sqrt{2\pi}}\right)^{1/e}.
$$

**Theorem.** The entropy sum $H$ is finite and nonnegative. As $m\to\infty$,
$$
 \boxed{\quad \ell_m\sim C m^{-3/(2e)}e^{-m/e},\qquad
 F_m\sim \frac{C}{e^{1/e}-1} m^{-3/(2e)}e^{-m/e}.\quad}           \tag{1}
$$
With absolute implied constants, for **all** integers $N,m\ge1$,
$$
                  R_{N,m}=N\ell_m+O(1),\qquad
                  1-P_{N,m}=F_m+O(1/N).                          \tag{2}
$$
In particular $F_m=1-\lim_{N\to\infty}P_{N,m}$. In any joint limit with $m\to\infty$ and $N m^{-3/(2e)}e^{-m/e}\to\infty$, (1) gives **relative** asymptotics for $R_{N,m}/N$ and the finite-horizon failure probability. We do not assert relative precision at bounded or vanishing $N\ell_m$, where integrality can matter. In particular with $m\ge N$ the exact failure probability is zero.

### Context and prior results

The classical setting goes back to [Gilbert and Mosteller (1966)](https://doi.org/10.1080/01621459.1966.10502008). The fixed-number-of-picks limiting threshold fractions and value identity are known: see [Matsui and Ano, *Lower Bounds for Bruss' Odds Problem with Multiple Stoppings*, Table 1 and §4](https://arxiv.org/abs/1204.5537) and [Chan, Chen and Jiang, SODA 2015](https://doi.org/10.1137/1.9781611973730.78). In Matsui–Ano notation $t_j=\lambda_1+\cdots+\lambda_j$; the first terms are $1,3/2,47/24,2761/1152,\dots$, the ratios of [OEIS A354556](https://oeis.org/A354556) to [A354557](https://oeis.org/A354557). Those are numerators and denominators of the **negative logarithms** of limiting threshold fractions. [Grau Ribas and Sánchez Galán, November 2026](https://arxiv.org/abs/2611.19541) obtain much finer finite-$N$ corrections at **fixed** $m$. Here the regime of interest is growing $m$, and the constants in (2) do not depend on $m$.

There is also a close connection to [Brunet and Derrida, *An exactly solvable travelling wave equation in the Fisher-KPP class* (2015)](https://arxiv.org/abs/1506.06559). Their equation (3) has an extra diagonal growth term. Their exact generating relation and the $3/2$ critical logarithmic shift for step data, including their expansion analysis at (73)–(76), are important precedents. We give a common proof through the constant term for step data in both equations. The method below proves the needed coefficient equivalent by single crossing, entropy control at the critical point and an elementary monotone Tauberian argument. It does not assume that a travelling-front asymptotic expansion exists, nor does it seek their finer vanishing corrections.

## 2. Finite dynamic program

The relative ranks are independent uniforms on $\{1,\dots,i\}$ at successive indices $i$. Thus records are independent indicators with probabilities $1/i$, and the overall best is the last record. Let $V_j(i)$ be the optimal probability to win by selecting in $i+1,\dots,N$ with $j$ picks and no earlier pick counted. Take $V_0(i)=V_j(N)=0$. At a record at $i$, picking it wins if there is no later record (probability $i/N$), or if a later record is selected optimally with the remaining picks and wins, disjoint events. Nonrecords need never be taken. Consequently
$$
 V_j(i-1)=V_j(i)+\frac1i\left[\frac iN-(V_j(i)-V_{j-1}(i))\right]_+
 \quad (1\le i\le N,\ j\ge1).
$$
For $1\le i\le N$ write $G_0(i)=1$ and
$$
 G_j(i)=\min\left(1,\frac Ni (V_j(i)-V_{j-1}(i))\right).
$$
Then $G_j(N)=0$ for $j\ge1$, and the increment of $V_j$ above is $(1-G_j(i))/N$, valid also as zero for $j=0$. Subtract consecutive value recursions. If the untruncated expression in $G_j(i)$ is $f$, the next one at $i-1$ is $(i f+G_{j-1}(i)-G_j(i))/(i-1)$ for $i\ge2$. Hence once capped it stays capped, and before capping it just adds $G_{j-1}(i)/(i-1)$. We obtain
$$
 G_j(i)=\min\left(1,\sum_{k=i}^{N-1}\frac{G_{j-1}(k+1)}k\right),\qquad
 1-P_{N,j}=\frac1N\sum_{i=1}^{N}G_j(i).                          \tag{3}
$$
At a record the rejection condition, including ties, is exactly $G_j(i)=1$, so $R_{N,j}$ is the length of that initial run of ones (possibly zero). Nothing in (3) requires $j\le N$.

We analyze the continuous iteration before returning in §6 to the uniform error in (3).

## 3. A step front and a monotonicity needed for inversion

For this and the next two sections, allow parameters $a>0$, $b\ge0$ and use the more general iteration
$$
 g_j(x)=\min(1,L_j(x)),\qquad
 L_j(x)=a\int_{-\infty}^x e^{b(x-y)}g_{j-1}(y)\,dy .             \tag{4}
$$
Keep the same $g_0$ and definition of $t_j$; $t_0=0$. The secretary case is $(a,b)=(1,0)$. For $b=1$ this is the Brunet–Derrida lattice equation with its step initial data: at site $j>0$, $g_j'=a g_{j-1}+b g_j$ until saturation. Each $g_j$, $j\ge1$, is zero for $x\le0$, increases strictly from zero to one on $[0,t_j]$, and is one thereafter. All $t_j$ are finite, by induction, and $t_j\ge t_{j-1}$ since $g_j\le g_{j-1}$.

**Lemma.** The gaps $d_j=t_j-t_{j-1}$ are nonincreasing.

For each real shift $c$, the difference $g_j(x+c)-g_{j-1}(x)$ has no strictly negative value followed by a strictly positive value as $x$ increases. This is immediate at $j=1$ from the step $g_0$. To pass to the next pair, the difference **before** capping is $a e^{bx}$ times the integral up to $x$ of the preceding difference weighted by $e^{-by}$. This primitive is first nondecreasing and then nonincreasing (including the one-sign cases). It starts at zero, and capping the two functions can erase signs but cannot reverse them.

For $c=d_j$ we have in fact $g_j(x+c)\ge g_{j-1}(x)$ for all $x$. This is clear for $j=1$. For $j\ge2$ the uncapped difference $L_j(x+c)-L_{j-1}(x)$ vanishes at $x=t_{j-1}$ because both uncapped values are one. The weighted primitive in the previous paragraph cannot be negative before that point and then return to zero. Beyond that point both capped functions equal one. Integrating the comparison once more gives $L_{j+1}(x+c)\ge L_j(x)$, so $d_{j+1}\le c$, as claimed.

Define $Z\ge e$ by $aZ(\log Z-1)=b$, and put
$$
           \gamma=\log Z,\qquad S=b+aZ=\gamma aZ,\qquad
           M=\frac{aZ}{a+b}.
$$
The exponential envelope
$$
             g_j(x)\le Z^{-j}e^{Sx}
$$
holds by induction in (4), since $a/(S-b)=1/Z$. Thus $t_j\ge j\gamma/S$. By the lemma, $d_j\ge\gamma/S$ for every $j$ (a lower gap would persist and eventually violate the envelope). In particular
$$
                  p_j=Z^j e^{-S t_j}\quad(j\ge1)                 \tag{5}
$$
is positive, nonincreasing and at most one. For the secretary parameters this is $p_j$ from §1.

## 4. The critical identity and entropy bootstrap

For $s>b$, write $I_j(s)=\int_0^\infty g_j(x)e^{-sx}\,dx$. Since both $g_j$ and $g_{j-1}$ are one for $x\ge t_j$, the derivative identity from (4) gives
$$
 (s-b)I_j(s)=a I_{j-1}(s)-(a+b)e^{-s t_j}/s,\qquad I_0(s)=1/s .
$$
Thus for $z=(s-b)/a>0$,
$$
 1=\frac{a+b}{a}\sum_{j=1}^n z^{j-1}e^{-(b+az)t_j}
                   +s z^n I_n(s).
$$
For $0<z<1$ the remainder vanishes as $n\to\infty$ since $s I_n(s)\le1$. The sum identity extends to $0<z<Z$:
$$
                 \sum_{j\ge1}z^{j-1}e^{-(b+az)t_j}=\frac a{a+b}.                 \tag{6}
$$
Indeed $t_j\ge j/(aZ)$ and $\log z-(b+az)/(aZ)<0$ there by strict concavity and tangency at $Z$. This gives local geometric convergence also in a complex neighborhood of each point on the open interval, proving the continuation.

Substitute $z=Z(1-\gamma\epsilon)$ with $0<\epsilon<1/\gamma$. Set
$$
         A=-\log(1-\gamma\epsilon)-\gamma\epsilon
           \sim\gamma^2\epsilon^2/2 \qquad(\epsilon\downarrow0).
$$
The identity (6) becomes
$$
        \sum_{j\ge1}p_j^{1-\epsilon} e^{-Aj}
                      = M(1-\gamma\epsilon).                    \tag{7}
$$
Fatou gives $\sum p_j\le M$. Denote $F(A)=\sum p_j e^{-Aj}$. Hölder's inequality on the left of (7) gives
$$
  M(1-\gamma\epsilon)\le F(A)^{1-\epsilon}
                                 \left(\sum_{j\ge1}e^{-Aj}\right)^\epsilon .
$$
As the last sum is $1/(e^A-1)$, letting $\epsilon\downarrow0$ gives $\sum p_j=M$. Taking logarithms of this same lower bound on $F(A)$ gives
$$
               M-F(A)=O(\epsilon\log(1/\epsilon)).               \tag{8}
$$
The map $\epsilon\mapsto A$ is strictly increasing from zero, so (8) applies at $A=1/n$ for all large $n$. Since $1-e^{-j/n}\ge1-e^{-1}$ for $j\ge n$, we have $\sum_{j\ge n}p_j=O(n^{-1/2}\log n)$. The monotonicity (5) now implies $p_n=O(n^{-3/2}\log n)$, by summing from $\lceil n/2\rceil$ to $n$.

This initial, weaker tail estimate justifies differentiating the power of $p_j$ at the critical point. Namely,
$$
 H=\sum_{j\ge1}p_j\log(1/p_j)<\infty,\qquad
 \sum_{j\ge1} e^{-Aj}\frac{p_j^{1-\epsilon}-p_j}{\epsilon}\ \longrightarrow\ H.
$$
For example $\epsilon\le1/10$ permits the summable majorant $p_j^{9/10}\log(1/p_j)\le C_0 p_j^{4/5}$. Comparing (7) to $F(A)$ therefore gives the exact deficit
$$
              M-F(A)\sim K\sqrt A,\qquad
              K=\sqrt2\,\big(M+H/\gamma\big)>0 .                 \tag{9}
$$
Neither existence of a constant front shift nor an assumed power-law form of $p_j$ has been used.

## 5. Monotone inversion and the complete leading term

Here are details of the Tauberian step. Put $U(x)=\sum_{j>x}p_j$ for $x\ge0$. Since $M-F(A)=A\int_0^\infty e^{-Ax}U(x)\,dx$, (9) implies, for every $s>0$,
$$
       \int_0^\infty e^{-s y}\sqrt n\, U(ny)\,dy\longrightarrow K s^{-1/2}.
$$
The quantity on the right is the same integral with $\sqrt n U(ny)$ replaced by $K/\sqrt{\pi y}$. Push the finite measures $e^{-y}\sqrt n U(ny)\,dy$ to $[0,1]$ by $y\mapsto e^{-y}$. The displayed limits for $s=1,2,\ldots$ give convergence of all polynomial integrals to those of the corresponding limiting measure, including convergence of the total mass. Uniform polynomial approximation gives weak convergence. The limit has no atoms in $(0,1)$, so on any fixed compact interval inside $(0,\infty)$ the integrals of $\sqrt n U(ny)$ converge to those of $K/\sqrt{\pi y}$, removing the continuous weight there. By monotonicity of $U$, averaging on $[1-\eta,1]$ and $[1,1+\eta]$ and sending $\eta\downarrow0$ gives $U(n)\sim K/\sqrt{\pi n}$.

Lastly $p_j$ is nonincreasing. Bound $p_n$ above by the average of the terms from $\lfloor(1-\eta)n\rfloor+1$ to $n$, and below by the average from $n+1$ to $\lfloor(1+\eta)n\rfloor$. Substitution of the tail equivalent and then $\eta\downarrow0$ yield
$$
       p_n\sim \frac{M+H/\gamma}{\sqrt{2\pi}} n^{-3/2}.
$$
Equivalently the general step front satisfies
$$
 t_n=\frac{\gamma}{S}n+\frac{3}{2S}\log n
       -\frac1S\log\left(\frac{M+H/\gamma}{\sqrt{2\pi}}\right)+o(1).             \tag{10}
$$
This is an actual convergent series expression for the constant, with the recursive terms (4)–(5). For $a=1,b=0$ we have $Z=S=M=e$, $\gamma=1$, so exponentiating (10) gives the first assertion of (1). The successive ratios $\ell_{j+1}/\ell_j$ tend to $e^{-1/e}$ and are bounded by that number by §3. Summing the resulting geometric limit gives the second assertion of (1).

## 6. Uniform error for the discrete problem

Return to $a=1,b=0$. Let $h_j(v)=g_j(-\log v)$ for $0<v\le1$, and $h_j(0)=1$. These functions are nonincreasing, $h_0=1$, and
$$
                 h_j(v)=\min\left(1,\int_v^1 h_{j-1}(u)\frac{du}{u}\right).
$$
They equal one up to $v=\ell_j$ (put $\ell_0=1$). The finite identity in §4 with $s=z=1$, and (6) at $z=1$, show for every $j\ge0$ that
$$
     \int_0^1 h_j(v)\,dv=I_j(1)=1-\sum_{k=1}^j\ell_k
                                     =\sum_{k>j}\ell_k=F_j.       \tag{11}
$$
In particular $F_j\asymp\ell_j$ and $F_j/F_{j-1}\to e^{-1/e}>1/2$ by (1).

Put $\Phi_j(u)=h_j(u/N)$ for $0\le u\le N$. First
$$
                        G_j(i)\le\Phi_j(i-1)                     \tag{12}
$$
for $1\le i\le N$. Use induction in (3): $G_{j-1}(k+1)\le\Phi_{j-1}(k)$ and $k^{-1}\Phi_{j-1}(k)$ is at most the integral of $\Phi_{j-1}(u)/u$ on $[k-1,k]$ for $k\ge2$; $i=1$ is automatic. This proves $R_{N,j}\le N\ell_j+1$ and $\sum_i G_j(i)\le N F_j+1$.

For the other direction, bounding discrepancies by their unweighted sum in each step can lose a factor $j$. Use instead
$$
           E_j(i)=(\Phi_j(i)-G_j(i))_+,\qquad
           B_j=\sum_{i=1}^N i E_j(i).
$$
For $j\ge1$ let $A_j(i)=\int_i^N\Phi_{j-1}(u)\,du/u$, and let $D_j(i)$ be the sum before capping in (3). Bounding the integral on $[k,k+1]$ by its left endpoint gives
$$
  A_j(i)-D_j(i)\le
   \sum_{k=i}^{N-1}\frac{
      \Phi_{j-1}(k)-\Phi_{j-1}(k+1)+E_{j-1}(k+1)}{k}.            \tag{13}
$$
The same upper bound holds for $E_j(i)$ since capping is nondecreasing and 1-Lipschitz. Multiply by $i$ and sum, using $\sum_{i=1}^k i/k=(k+1)/2$. The sum of the variation terms is at most $\sum_{k=1}^N \Phi_{j-1}(k)\le N F_{j-1}$ by telescoping. Thus
$$
                 B_j\le\tfrac12 B_{j-1}+N F_{j-1},\qquad B_0=0 .
$$
There is an absolute $C_1$ with $B_j\le C_1 N F_j$ for every $j,N$: divide by $N F_j$ and use the eventual strict contraction from (11), absorbing the finitely many initial indices. In particular (13) gives
$$
           A_j(i)-D_j(i)\le \frac1i+\frac{C_1 N F_{j-1}}{i^2}.    \tag{14}
$$

Write $W=N\ell_j$. Since $F_{j-1}\le C_2\ell_j$ for all $j\ge1$, the right side of (14) is at most $C_3/W$ whenever $i\ge W/2$. Fix an absolute $B>C_3+1$. If $W\ge2(B+1)$, set $i_*=\lfloor W-B\rfloor\ge W/2$. At $W$ the uncapped integral is exactly one, and $\Phi_{j-1}=1$ below $W$, so
$$
       A_j(i_*)=1+\log(W/i_*)\ge1+B/W .
$$
Hence $D_j(i_*)\ge1$ and $G_j(i_*)=1$. This proves $R_{N,j}\ge W-B-1$, and the errors $E_j(i)$ vanish for $i\le i_*$. Consequently
$$
                \sum_{i=1}^N E_j(i)\le B_j/i_*\le 2C_1 F_j/\ell_j=O(1).
$$
For $W<2(B+1)$ the same $O(1)$ conclusions hold directly from $R_{N,j}\ge0$ and $\sum_i E_j(i)\le N F_j=O(1)$. Finally $\sum_i\Phi_j(i)\ge N F_j-1$ by monotonicity. Combining these estimates with (12) proves (2) at every $N,j\ge1$, including a vanishing first threshold and a budget larger than the horizon.
