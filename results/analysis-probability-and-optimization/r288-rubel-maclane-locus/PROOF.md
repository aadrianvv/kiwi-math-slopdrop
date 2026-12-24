# Prescribing the normality locus of successive derivatives at the sharp growth scale

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r288.md)

[Rubel's question, Hayman–Lingham, *Research Problems in Function Theory*, Problem 7.79](https://arxiv.org/pdf/1809.07200#page=187), asks whether the MacLane locus $M(f)$, where the successive derivatives form a normal family in a neighborhood, can be an arbitrary open set. We use normality in the spherical metric, allowing the constant limit $\infty$.

**Theorem.** Every open subset $U$ of a plane domain $G$ is $M(f|_G)$ for some entire $f$. More precisely, let $F\subset L\subset\mathbb C$ be arbitrary closed sets and let $\omega(r)\to+\infty$ be any positive function. There exists an entire function $f$ such that:

1. $M(f)=\mathbb C\setminus F$.
2. At **each** $z\in F$, the sequence $f^{(n)}(z)$ is dense in $\mathbb C$ and the spherical derivatives $(f^{(n)})^\#(z)$ are unbounded. For $z\notin F$, every finite cluster value of the sequence lies on the ray $e^{2z}[0,\infty)$.
3. The finite-plane part of the Pólya final set of $f$ is exactly $L$, i.e. $L$ is the set of limits of zeros of derivatives whose orders tend to infinity.
4. The maximum modulus satisfies
$$
 M(r,f)=o\left(\omega(r)\frac{e^r}{\sqrt r}\right).
$$
For nonempty $F$ one cannot replace this by $O(e^r/\sqrt r)$.

Taking $F=L=\mathbb C\setminus U$ and restricting proves the first assertion. In particular even on the whole plane the locus need not be connected, nor, when connected, simply connected.

The ability to prescribe the final set **alone** is classical, due to [Edrei and MacLane (1957)](https://doi.org/10.1090/S0002-9939-1957-0087741-8). [Grosse-Erdmann](https://www.math.uni-bielefeld.de/~rehmann/ECM/cdrom/3ecm/pdfs/pant2/2e/10419.pdf#page=1) established the same critical growth for global differentiation universality, which already treats the everywhere non-normal case. Here we prescribe non-normality separately and simultaneously for every nested pair, without asserting a converse nesting rule. Our result is for $f^{(n)}$, not the separate suggestion about $f^{(n)}/n!$; the latter converge locally uniformly to zero for entire functions by Cauchy's estimate. If instead “normal” is taken to require finite holomorphic limits only, the possible loci for the unnormalized family are just $G$ and $\varnothing$: boundedness of the jets at even one point yields an entire continuation with locally uniformly bounded derivatives by the exponential Taylor series. Constants and $e^{2z}$ realize the two cases under that convention.

## 1. Targets

We construct $f(z)=\sum_{n\ge0}a_n z^n/n!$. The jets will usually resemble a geometric sequence with slowly changing ratio. At isolated orders $n_j$, we arrange the profile
$$
 f^{(n_j)}(z)/C_j=z-r_j+o(1),\qquad
 f^{(n_j+1)}(z)/C_j=1+o(1)
 \tag{1}
$$
locally uniformly. There are two kinds of targets $(r_j,C_j)\in\mathbb C\times(0,\infty)$.

* **Active targets.** At each integer stage $k\ge1$ take a finite $k^{-3}$-net in $F\cap\{|z|\le k\}$, with centers $x$ in that set. For every such $x$ and each member $w$ of the first $k$ terms of a fixed countable dense list in $\mathbb C$ with $|w_\ell|\le\ell$, include
$$
 C_j=k^2,\qquad r_j=x-w/k^2 .
$$
* **Passive targets.** At the same stage take a finite $1/k$-net in $L\cap\{|z|\le k\}$ with centers there. For every such center $r_j$ include $C_j=1/(k(1+|r_j|))$.

List these finite stages successively, with index $j$ starting at 1. Empty sets require no targets. The cluster set of the $r_j$ in the finite plane is exactly $L$, and the active centers approach $F$ in distance. If $L=\varnothing$, use just the baseline $a_n=1/(n+1)$ below; the same estimates without any blocks prove the assertions.

## 2. A finite block of jets

Introduce a positive envelope $E_n$. Off our disjoint blocks set $a_n=E_n=1/(n+1)$. For target $j$ put
$$
 H_j=j(1+|r_j|)(1+C_j),\qquad
 A_j=H_j\,\frac{j^{2j}}{(2j)!},\qquad
 P_j=\prod_{\ell=1}^j(1+\ell/j).
$$

Choose a starting index $S_j$ as large as needed, past the preceding block by at least $j+2$ positions. From $E_{S_j}=1/(S_j+1)$ use the following successive ratios to determine the envelope:

* First $j$ ratios $1+1/j,1+2/j,\ldots,2$.
* Next $m_j$ ratios equal to $q_j$, where
$$
 X_j=A_j(S_j+1)/P_j,\quad m_j=\lceil\log_2 X_j\rceil,\quad q_j=X_j^{1/m_j}.
$$
Thus we reach $A_j$. Take $S_j$ large enough that $m_j\ge j+2$, so $2^{1-1/m_j}<q_j\le2$ and $q_j\to 2$.
* Next $2j$ ratios $2,(2j-1)/j,\ldots,1/j$. This reaches $H_j$ at $n_j=S_j+3j+m_j$. In particular
$$
 E_{n_j-\ell}=H_j j^\ell/\ell!\qquad(0\le\ell\le2j).
$$
* Finish the block with $E_{n_j+1}=C_j$; the next index is back on the baseline.

On the block take $a_n=E_n$ except for **one** replacement, $a_{n_j}=-r_j C_j$. Thus $|a_n|\le E_n$ even at the exceptional index. We impose
$$
 2^j/(S_j+1)\le 1/j,\qquad (S_j+1)C_j\ge j^2.
$$
All envelope ratios $s_n=E_{n+1}/E_n$ are then at most $2$, including those at the block boundaries; $s_{n_j}\le1/j$ and $s_{n_j+1}\le1/j^2$. In particular the series is entire.

The total envelope mass of a block is bounded, independently of its starting index, by
$$
 U_j=j+4A_j+e^j H_j+C_j+1.
 \tag{2}
$$
Indeed the first ramp has terms at most $1/j$, the geometric ramp sums backwards from $A_j$ with ratio $q_j^{-1}\le2^{-2/3}$, and the descending-ratio part uses the displayed factorial formula.

## 3. Local behavior at every order

Write $F_n=f^{(n)}$. At nonexceptional indices, as $n\to\infty$,
$$
 F_n(z)/E_n=e^{s_n z}+o(1)
 \tag{3}
$$
locally uniformly in $\mathbb C$. To verify this, fix $\ell\ge1$. If the ratio string $s_n,\ldots,s_{n+\ell-1}$ stays away from the exceptional transitions and the endpoint $n+\ell$ is not exceptional, then $a_{n+\ell}/E_n=s_n^\ell+o(1)$ since adjacent ratios differ by $o(1)$. This holds across the start of a block and both ends of its geometric ramp by $q_j\to2$. If $n$ lies at bounded positive distance before $n_j$, or $n=n_j+1$, then $s_n=o(1)$, and
$$
 |a_{n+\ell}|/E_n\le 2^{\ell-1}s_n=o(1).
$$
This accounts for all remaining cases, including $n+\ell=n_j$. Since $a_n=E_n$ at the indices under consideration and $|a_{n+\ell}|/E_n\le2^\ell$, summation with $z^\ell/\ell!$ proves (3).

At $n_j$ the order-zero and order-one terms in (1) are exact. For $\ell\ge2$,
$$
 |a_{n_j+\ell}|/C_j
 \le 2^{\ell-2}\frac{E_{n_j+2}}{C_j}\le 2^{\ell-2}/j^2.
$$
This proves (1), in fact with remainders $O_K(1/((S_j+1)C_j))$ on each compact $K$. In particular the **unscaled** remainder in the first formula is $O_K(1/(S_j+1))$.

By (3), all sufficiently high nonexceptional derivatives have no zeros on any given compact set: $|e^{s_n z}|\ge e^{-2|z|}$. They form a normal family on the plane. Indeed, extract a subsequence with converging $s_n$ and with $E_n$ converging in $[0,\infty]$. For a finite limit of $E_n$ use (3) directly, and for an infinite limit obtain escape to infinity locally uniformly. A finite **positive** limit of $E_n$ can occur only with $s_n\to2$: the baseline and starting ramp tend to zero, the last term $C_j$ tends to zero or infinity according to its kind, and the descending-ratio part has minimum $\min(A_j,H_j)\to\infty$ by unimodality and Stirling's formula.

For passive exceptional indices, $F_{n_j}\to0$ locally uniformly by (1) and $C_j(1+|r_j|)\to0$. Active exceptional derivatives tend to infinity uniformly on compact subsets of $\mathbb C\setminus F$, since $C_j\to\infty$ and $\operatorname{dist}(r_j,F)\to0$. These facts give normality and the claimed ray of finite cluster values outside $F$.

For $z\in F$ and a fixed listed $w$, at every sufficiently high stage we can take $|x-z|\le k^{-3}$ and the active target with this $x,w$. The unscaled estimate gives
$$
 F_{n_j}(z)=k^2(z-x)+w+o(1)\longrightarrow w,\qquad
 |F_{n_j+1}(z)|\sim k^2 .
$$
This gives density, and the spherical derivative $|F_{n_j+1}(z)|/(1+|F_{n_j}(z)|^2)$ diverges along this subsequence. Marty's criterion rules out normality in any neighborhood of $z$.

By (1) every finite limit point of zeros at the exceptional orders is a cluster point of $r_j$. Conversely, along $r_j\to a$, the scaled functions in (1) converge locally uniformly to $z-a$, so zeros approach $a$ by Rouché's theorem. With (3) this proves the final-set assertion.

## 4. Growth

Stirling's estimate and the Poisson upper tail give, for $r\ge1$,
$$
 \sup_n e^{-r}r^n/n!\le C/\sqrt r,\qquad
 e^{-r}r^n/n!\le e^{-cn}\quad (n>2r),
$$
where $c=\log 2-1/2>0$ in the second bound (use $n!\ge(n/e)^n$). Put $\omega_*(x)=\inf_{r\ge x}\omega(r)$. Since (2) is independent of the placement, choose the $S_j$ also so large that
$$
 U_j\le e^{cS_j/2},\qquad
 \omega_*(S_j/2)\ge j^2\left(1+\sum_{i\le j}U_i\right).
$$
The baseline contribution to $e^{-r} M(r,f)$ is at most $(1-e^{-r})/r$. The blocks starting at $S_j\le2r$ contribute at most $C r^{-1/2}\sum_{S_j\le2r}U_j=o(\omega(r)/\sqrt r)$ by the last constraint. The later blocks contribute at most $\sum_{S_j>2r}e^{-cS_j/2}=O(e^{-cr})$. This proves the growth assertion.

Finally $M(r,f)=O(e^r/\sqrt r)$ would imply $\sup_n|a_n|<\infty$ by Cauchy's estimate at $r=n$ and Stirling. Then the derivative family would be locally bounded by a constant times $e^{|z|}$, proving the claimed optimality.
