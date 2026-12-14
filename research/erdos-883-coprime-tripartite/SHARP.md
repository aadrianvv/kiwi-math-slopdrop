# The sharp order for complete tripartite subgraphs in dense coprime graphs

This note upgrades the two-term logarithmic estimate in the companion [*Complete tripartite subgraphs forced in dense coprime graphs*](PROOF.md). Its sections are denoted I.1–I.5. We retain the notation of that proof. For $A\subseteq\{1,\ldots,n\}$ join distinct members with gcd one, and let $t(n)$ be the largest $\ell$ for which every such $A$ of size
$$
|A|>\lfloor n/2\rfloor+\lfloor n/3\rfloor-\lfloor n/6\rfloor
$$
contains $K(1,\ell,\ell)$ as a subgraph. This is the quantitative question of Erdős quoted by [G. N. Sárközy, Discrete Math. 202 (1999), pp. 228–229](https://web.cs.wpi.edu/~gsarkozy/Cikkek/12.pdf#page=2).

**Theorem.** With natural logarithms, $L=\log\log n$ and $z_*=\Phi^{-1}(1/3)$ for the standard normal cdf $\Phi$,
$$
\boxed{\displaystyle
t(n)\asymp \frac{n}{\sqrt L}\,2^{-L-z_*\sqrt L}.}
$$
This gives the order up to absolute constant factors, not a limiting ratio. Put
$$
k=\lfloor L+z_*\sqrt L\rfloor,\qquad T=n\,2^{-k}/\sqrt L.
$$

The main issue is at the scale of a single value of $\omega$, the number of distinct prime factors. A set close to the high-$\omega$ threshold might admit small fractions of many lower layers. We charge these fractions to forced deletions in the opposite upper layers, using the extra room from matching a displacement $-r$ with $+\lceil r/2\rceil$ rather than $+r$.

## 1. Normal approximation and the upper bound

We use [A. Rényi and P. Turán, *On a theorem of Erdős–Kac*, Acta Arith. 4 (1958), 71–84, (4) and its extension to distinct prime factors on pp. 72–73](https://static.renyi.hu/renyi_cikkek/1957_on_a_theorem_of_erdos_kac.pdf#page=2):
$$
\frac1n|\{m\le n:\omega(m)\le j\}|
=\Phi((j-L)/\sqrt L)+O(L^{-1/2}). \tag{1}
$$
The estimate is uniform in $j$. For any fixed list of primes through $W$, let a type $\xi$ prescribe the exact support of $m$ on this list, and let $w_\xi$ be its natural density, the product of $1/p$ for prescribed divisors and $1-1/p$ for prescribed nondivisors. Then
$$
F_\xi(j):=\frac{|\{m\le n:\text{type }\xi,\ \omega(m)\le j\}|}{n w_\xi}
=\Phi((j-L)/\sqrt L)+O_W(L^{-1/2}). \tag{2}
$$
Indeed, for each fixed squarefree $d$ supported on the list, the count among multiples $dm$ is sandwiched by those up to $n/d$ at cutoffs $j-\omega(d)$ and $j$, since $\omega(m)\le\omega(dm)\le\omega(m)+\omega(d)$. Apply (1) and inclusion-exclusion. The $O_W$ in (2) also applies uniformly when $j$ is moved by an arbitrary fixed integer.

Choose a sufficiently large fixed $C$. By (1), $A=\{m\le n:\omega(m)\ge k-C\}$ exceeds the size threshold for large $n$. As in I.1, one of the two large parts of any $K(1,\ell,\ell)$ is supported on some prime set $\mathcal P$ with $\sum_{p\in\mathcal P}1/p\le L/2+O(1)$. Write $g(m)=2^{\omega(m)}$ for integers supported on $\mathcal P$ and zero otherwise. For any $j\ge0$,
$$
\sum_{\substack{d\le n\\\omega(d)=j}}\frac{g(d)}d
\le \frac{1}{j!}\left(\sum_{p\in\mathcal P}\frac{2}{p-1}\right)^j
\ll \frac{\log n}{\sqrt L}.
$$
The last inequality follows by maximizing $(L+O(1))^j/j!$ using Stirling. Expand $\log m=\sum_{p^a\mid m}\log p$ as in I.1. On writing $m=p^a d$, only levels $j,j-1$ of $d$ can occur when $\omega(m)=j$. By Chebyshev and $g(p^a d)\le2g(d)$ this gives
$$
\sum_{\substack{m\le n\\\omega(m)=j}}g(m)\log m\ll n\log n/\sqrt L .
$$
For $m>\sqrt n$ divide by $\tfrac12\log n$; for smaller $m$ use the reciprocal estimate directly. Thus the number of members of this part is $\ll(n/\sqrt L)\sum_{j\ge k-C}2^{-j}\ll T$.

## 2. Stability at the logarithmic scale

Suppose, to obtain a contradiction, that along a sequence $n\to\infty$ there are admissible sets $A$ for which the largest $\ell$ is $o(T)$. We claim that
$$
|A\mathbin{\triangle}\{m\le n:\omega(m)>k\}|=o(n). \tag{3}
$$

First, $A$ has at least $c_0 n$ elements coprime to $6$, for some fixed $c_0>0$. Otherwise the proof of I.3, using the fixed cutoff $z_*-1$ in place of $z_*$ and shrinking $c_0$ accordingly, gives $\ell\gg nL^{-2}2^{-L-(z_*-1)\sqrt L}$, which exceeds $T$ for large $n$.

Apply the mesh construction of I.5 with a small error parameter $\eta>0$. Precisely, choose fixed endpoints $\pm B$ bracketing $z_*$ with both normal tails below $\eta$, and a fixed mesh of step at most $\eta$ whose consecutive cdf values differ by at most $\eta$. At each type $\xi$ the first cutoff $z_\xi$ containing at least $\eta n w_\xi$ elements of $A\setminus\{1\}$ has cost $\Phi(z_\xi)$; absent types have cost $1$. As in I.5 choose the prime cutoff sufficiently large depending on $\eta$ so that every viable pair and its third type have $\gg_{\eta}n^3$ pairwise coprime qualifying triples. The average cost is at most $1/3+O(\eta)+o(1)$ with an absolute constant, and the conditional presence probability for odd types missing $3$ is at least $c_0$ when $\eta$ is small enough.

In the coupling of I.4 every viable pair must have $z_e+z_o\ge2z_*$ for all sufficiently large $n$: any fixed strictly smaller sum would contradict $\ell=o(T)$ by I.2, and the mesh is finite. Thus every viable pair has cost sum at least $2/3$, by the normal density comparison in I.5. For every fixed $u>0$ the sum even exceeds $2/3$ by a constant depending only on $u$ if either cutoff is below $z_*-u$. Indeed the other cutoff is at least its reflection about $z_*$, and $\Phi(z_*-a)+\Phi(z_*+a)$ is strictly increasing for $a>0$.

By the last estimate in I.4, with $\tau=0$ and its fixed $d(c_0)>0$, the total absence probability is $O_{c_0}(\eta)+o(1)$, as is the probability of nonviability. The same estimate, adding the last positive cost excess on the indicated viable pairs, bounds their probability by $O_{u,c_0}(\eta)+o(1)$. Consequently, except for type mass $O_{u,c_0}(\eta)+o(1)$, the portion of $A$ below the cutoff $z_*-2u$ in each type is at most $\eta n w_\xi+1$ when $\eta<u$. Letting $n\to\infty$ and then $\eta\to0$, this portion is $o(n)$ in total for every fixed $u>0$. Now let $u\downarrow0$ and use (1). We get $o(n)$ elements at $\omega\le k$, and the size assumption and (1) give (3).

## 3. Local bin estimates

In the rest of the proof we use a **new** fixed prime cutoff $W\ge 20$, independent of the meshes above. Write
$$
V_{\xi,j}=\{m\le n:\text{type }\xi,\ \omega(m)=j\},\quad
M_{\xi,j}=|V_{\xi,j}|,\quad
\lambda(m)=\varphi(m)/m,\quad
\lambda_W(m)=\prod_{\substack{p\mid m\\p>W}}(1-1/p).
$$
Set $\pi_j=e^{-L} L^j/j!$ and $R=\lceil 5\sqrt{L\log L}\rceil$. Uniformly for $|j-L|\le 2R$, the following bounds hold with **absolute** comparison constants for all sufficiently large $n$ depending on $W$:
$$
\begin{aligned}
M_{\xi,j}&\asymp n w_\xi\pi_j,\qquad
\sum_{m\in V_{\xi,j}}\lambda_W(m)^{-4}\ll M_{\xi,j},\\
|\{m\in V_{\xi,j}:(m,b)=1\}|&\gg\lambda_W(b)M_{\xi,j} . \tag{4}
\end{aligned}
$$
In the last line $b\le n^2$ is any positive integer sharing no prescribed prime divisor of $\xi$ through $W$. Also
$$
\pi_j\asymp L^{-1/2}\exp(-(j-L)^2/(2L)) \tag{5}
$$
in this range by Stirling, since $R^3/L^2=o(1)$.

For details, write $m=u d$ where $u$ is supported on exactly the prescribed small primes of $\xi$ and $d$ on primes above $W$. If the number of prescribed divisors among these primes is $s$, then $\omega(d)=j-s=:h$. Put $X=n/u$, $H_W=\sum_{p\le W}1/p$, and $P_W=\prod_{p\le W}(1-1/p)$. We have
$$
\sum_u 1/u=w_\xi/P_W,\qquad P_W\asymp e^{-H_W}
$$
with an absolute constant; the sum is over all possible small parts. We can restrict to $u\le \sqrt n$, since $\sum_{u>\sqrt n}1/u\ll_W n^{-1/4}$ by taking out $u^{-1/2}$, and $\lambda_W(d)^{-4}\ll L^4$.

For the upper bounds use $g(d)=\lambda_W(d)^{-4}$ on the allowed large-prime support, zero elsewhere. The same calculation as in Section 1 gives
$$
\sum_{\substack{d\le X\\\omega(d)=h}}g(d)
\ll \frac X{\log X}\left(\frac{S^h}{h!}+\frac{S^{h-1}}{(h-1)!}\right),
\qquad S=\sum_{W<p\le n}\frac{(1-1/p)^{-4}}{p-1}=L-H_W+O(1).
$$
In fact $g(p^a d)\le16g(d)$, the reciprocal sums are bounded by the exponential coefficients displayed, and the contribution from $d\le\sqrt X$ is bounded using just the reciprocal sum. For fixed $W$, both coefficients are $\ll e^{-H_W}L^j/j!$, with absolute constants once $n$ is sufficiently large, by $h=j-O_W(1)$ and $j/L=1+O(R/L)$. Summing over $u$ proves the upper estimates.

For the lower bound with the extra restriction $(d,b)=1$, form $d=vp$ with $v\le n^{1/8}$ the product of $h-1$ distinct primes $W<q\le n^{1/100}$ not dividing $b$, and $p$ a prime in $(X/(2v),X/v]$ not dividing $b$. There are $\gg X/(v\log n)$ such primes by the prime number theorem, since $X\ge\sqrt n$ and $\omega(b)=O(\log n)$. The large prime is unique. Put
$$
H_b'=\sum_{\substack{q\mid b\\q>W}}1/q\ll \log L,\qquad
S_b=\sum_{\substack{W<q\le n^{1/100}\\q\nmid b\\ q\ {\rm prime}}}1/q
=L-H_W-H_b'+O(1),
$$
where $q$ in $H_b'$ also ranges over primes. The bound on $H_b'$ follows by splitting at $\log n$. Sample $h-1$ primes independently from the latter sum with probabilities $1/(qS_b)$. The chance of repetition is at most $\binom{h-1}{2}S_b^{-2}\sum_{q>W} q^{-2}<1/4$ for large $n$. The expected logarithm of their product is at most $(1+o(1))(\log n)/100$ by Mertens, so its chance of exceeding $(\log n)/8$ is less than $1/4$. Thus
$$
\sum_v\frac1v\gg \frac{S_b^{h-1}}{(h-1)!}
\asymp e^{-H_W-H_b'}\frac{L^j}{j!}.
$$
For the comparison, $(H_W+H_b'+1)R/L=o(1)$ uniformly in $b$, and $(H_W+H_b'+1)^2/L=o(1)$, justifying expansion of the logarithm with absolute comparison constants. Since $e^{-H_b'}\asymp\lambda_W(b)$, summation over $u\le\sqrt n$ proves the last line of (4); taking $b=1$ gives the first lower bound.

One consequence used below is that for two types with disjoint prime supports through $W$, the proportion of noncoprime pairs in $V_{\xi,j}\times V_{\nu,l}$ is
$$
O(1/W)+o(1) \tag{6}
$$
with absolute implied constant, for $|j-L|,|l-L|\le 3R/2$. Indeed multiples of $p>W$ in the first bin number $\ll M_{\xi,j}/p$ if $p\le n^{1/4}$: on dividing by $p$ the type is unchanged and the level is $j$ or $j-1$. Use (4) at $n/p$, for which $\log\log(n/p)=L+O(1)$ and the Poisson masses are comparable. The same applies to the second bin. Sum $O(p^{-2})$; larger primes cost $O(n^{7/4})$ pairs in total, negligible by (4)–(5).

## 4. A witness and two balanced classes

Define the error parameter and cleaned set
$$
\rho=L^{-1/2}+\frac1n|\{m\le n:\omega(m)>k,\ m\notin A\}|=o(1),\qquad
A'=\{m\in A:m>1,\ \lambda(m)\ge \rho^{1/4}\}.
$$
As in I.3, the mean of $\lambda(m)^{-16}$ is bounded by the convergent product $\prod_p(1+((1-1/p)^{-16}-1)/p)$. Therefore $|A\setminus A'|\ll n\rho^4$.

For any coprime $x,y\in A'$, there are $\gg n\lambda(x)\lambda(y)$ integers $v\in A$ with $\omega(v)>k$ coprime to both. Indeed the uniform normal estimate I.1 with the exclusion $xy\le n^2$ gives $(2/3+o(1))n\lambda(x)\lambda(y)$ before requiring $v\in A$. That estimate applies unchanged up to $n^2$: $2^{\omega(xy)}=n^{o(1)}$ and the reciprocal sum of prime divisors is still $O(\log L)$. The number lost is at most $\rho n=o(n\rho^{1/2})$, and $\lambda(x)\lambda(y)\ge\rho^{1/2}$.

We record the coloring estimate in a form for individual bins. Suppose disjoint sets $X,Y\subseteq A'$ lie respectively in levels $j,l$ with $|j-L|,|l-L|\le 3R/2$. Suppose a fixed singleton $v\in A$ has at least $Q$ coprime pairs $(x,y)\in X\times Y$ with both entries coprime to $v$ and different from $v$. Then the largest possible $\ell$ is at least
$$
\frac{Q}{|X|+|Y|}
\,2^{-(j+l)/2}
\exp\left(-C_1\frac{(j-L)^2+(l-L)^2}{L}\right) . \tag{7}
$$
In the inverse-probability coloring of I.2, restrict to neighbors of $v$ and use red probability $1/2+(\log 2)(j-l)/(4L)$. The expected weighted product is at least $Q$ and the expected sum is at most $|X|+|Y|$, so some coloring has both weighted counts at least their displayed quotient. Taylor expansion of the two log probabilities proves (7) for an absolute $C_1$.

## 5. The first substantial level of each type

Fix a small absolute $\delta>0$ (further specified in Section 6), and then take $W$ sufficiently large in terms of $\delta$ for (6) to be at most $\delta^2/10$. With $a_0=|z_*|/10$, define the pivot $p_\xi$ to be the first integer $j$ in
$$
[k-R,\ k+a_0\sqrt L]
$$
for which $|A'\cap V_{\xi,j}|\ge\delta M_{\xi,j}$. For every type this exists by (2), (3) and the negligible cleaning loss, since the portion in $k<j\le k+a_0\sqrt L$ has fixed positive mass in the type and almost all of it belongs to $A'$.

Let $e,o$ be any even and odd types with disjoint prime supports. Their pivot bins $j=p_e,l=p_o$ have $\gg_\delta M_{e,j}M_{o,l}$ coprime pairs from $A'$ by (6). We may in addition insist on $\lambda_W(x),\lambda_W(y)\gg_\delta 1$ for these pairs, removing at most a small fraction by (4). Since $\lambda(m)\ge P_W\lambda_W(m)$, Section 4 supplies $\gg_{\delta,W}n$ witnesses per pair. Averaging over the singleton and applying (7) with the full $A'$ portions of the two bins gives
$$
\ell\gg_{\delta,W}\frac n{\sqrt L}\,2^{-(j+l)/2}
\exp\left(-C_2\frac{(j-L)^2+(l-L)^2}{L}\right), \tag{8}
$$
using (4)–(5). Here and below a lower bound for $\ell$ means one for the maximum guaranteed in this particular $A$.

Every type has a disjoint type of opposite parity, using no odd primes. If a pivot were below $k-2a_0\sqrt L$, using that opposite type in (8) would give a gain $2^{a_0\sqrt L/2}$ over $T$ up to a power of $L$, impossible. Thus all pivots are in $[k-2a_0\sqrt L,k+a_0\sqrt L]$. The exponential in (8) is now bounded below by a positive constant. For every fixed positive integer $K$, since $\ell=o(T)$ we must have
$$
p_e+p_o>2(k+K)
$$
for every disjoint pair and all sufficiently large $n$. Choose integer cutoffs $b_e\le p_e$, $b_o\le p_o$ with
$$
b_e=k+K+a,\qquad b_o=k+K-a,\qquad |a|\le3a_0\sqrt L. \tag{9}
$$
For example choose $b_e$ the projection of $k+K$ onto $[2(k+K)-p_o,p_e]$. These cutoffs may depend on the pair, which will cause no problem when averaging.

## 6. Charging rare lower layers

For a fixed disjoint pair as in (9) use indices $\xi,\nu$ for its two types, in either order. Define
$$
B_\xi=\frac{|\{m\in A':\text{type }\xi,\ \omega(m)\le b_\xi\}|}{n w_\xi},\qquad
D_\xi=\frac{|\{m\notin A':m\le n,\ \text{type }\xi,\ \omega(m)> b_\xi\}|}{n w_\xi}.
$$
We will prove
$$
B_\xi\le \tfrac14D_\nu+O_W(L^{-1/2}) . \tag{10}
$$
In this and subsequent bounds the constants are independent of $K$, although the threshold on $n$ may depend on it. We may always use $|b_\xi-L|,|b_\nu-L|\le 2\sqrt L$.

Fix an integer $r\ge1$ such that $j=b_\xi-r\ge k-R$, and put $l=b_\nu+\lceil r/2\rceil$. Both indices are within $3R/2$ of $L$ for large $n$. Write
$$
\alpha=\frac{|A'\cap V_{\xi,j}|}{M_{\xi,j}}<\delta,\qquad
\beta=\frac{|V_{\nu,l}\setminus A'|}{M_{\nu,l}} .
$$
The strict upper bound on $\alpha$ follows from the definition of the pivot. We claim that for a small absolute $c>0$ and $b_0=(\log 2)/20$,
$$
\alpha< e^{-b_0 r}\qquad\text{or}\qquad
\beta\ge c\alpha^{1/4}. \tag{11}
$$

To see this suppose both fail. By the moment estimate in (4), at least half the $\alpha M_{\xi,j}$ qualifying $x$ have $\lambda_W(x)\ge c_1\alpha^{1/4}$ for some absolute $c_1>0$. Each has $\gg \alpha^{1/4}M_{\nu,l}$ coprime partners in the full opposite bin by (4). Deleting the missing $\beta M_{\nu,l}$ and all partners with $\lambda_W(y)<c_2\alpha^{1/4}$ still leaves $\gg\alpha^{1/4}M_{\nu,l}$ partners, taking $c,c_2$ small absolute constants: the latter deletion costs $O(c_2^4\alpha M_{\nu,l})$ by (4). The choices of these constants use only the absolute constants in (4), not $W$.

Each of the resulting coprime pairs has $\gg_W n\alpha^{1/2}$ witnesses by Section 4. Some singleton therefore works for $\gg_W\alpha^{7/4}M_{\xi,j}M_{\nu,l}$ pairs. As in (8) we deduce
$$
\ell\gg_W T\,2^{-K}\alpha^{7/4} 2^{r/4}
\exp(-C_3(1+r^2/L)).
$$
The factor $2^{r/4}$ uses $r-\lceil r/2\rceil\ge(r-1)/2$; a bounded rounding loss is absorbed in the constant. Since $\alpha\ge e^{-b_0r}$ and $r\le R+O(\sqrt L)=o(L)$, the right side is bounded below by a positive constant times $T$ for fixed $W,K$. This contradicts the assumed sequence, uniformly in $r$, proving (11).

Now (4) and (5) give
$$
M_{\xi,j}/w_\xi\le C_4 M_{\nu,l}/w_\nu
$$
with an absolute constant: the lower level has displacement $-r+O(\sqrt L)$ from $L$ and the upper one has $r/2+O(\sqrt L)$, so $(l-L)^2-(j-L)^2\le O(L)$ with absolute constant. Choose $\delta$ small enough at the start of Section 5 that $C_4\delta^{3/4}\le c/8$. Thus in the second case of (11) the lower contribution $\alpha M_{\xi,j}/(nw_\xi)$ is at most one eighth of the opposite upper deletion $\beta M_{\nu,l}/(nw_\nu)$. Each upper level is used at most twice. In the first case the total over $r$ costs $O(L^{-1/2})$ by (4)–(5) and geometric summation. The single bin $j=b_\xi$ costs $O(L^{-1/2})$ as well, and levels below $k-R$ cost $O_W(L^{-1/2})$ by (2) and the Gaussian tail. This proves (10).

## 7. Averaging the cutoffs

Use the distribution of disjoint even and odd type pairs in I.4 (put each odd prime through $W$ independently in the first support, second support or neither with probabilities $1/p,1/p,1-2/p$). There is no longer a viability restriction, because (3) and Section 4 supply the witnesses. The marginals are the natural type weights conditional on each parity.

Write $d_\xi$ for the number of missing elements of $A'$ of type $\xi$ divided by $nw_\xi$, independent of the chosen pair. For each pair, $d_\xi=F_\xi(b_\xi)-B_\xi+D_\xi$. Adding (10) in the two directions yields
$$
d_e+d_o\ \ge\
 F_e(b_e)+F_o(b_o)+\tfrac34(D_e+D_o)-O_W(L^{-1/2}). \tag{12}
$$
The arguments of $\Phi$ in (2) for the two cutoffs lie in a fixed compact subinterval of $(-\infty,0)$ by (9) and the choice of $a_0$. On this interval $\Phi''$ has a positive minimum and $\Phi'$ is bounded below by a positive constant. Consequently
$$
F_e(b_e)+F_o(b_o)\ge
\frac23+c_3 K L^{-1/2}+c_3 a^2/L-O_W(L^{-1/2})
$$
for some absolute $c_3>0$, using $k=L+z_*\sqrt L+O(1)$. The average of $d_e+d_o$ is $2(1-|A'|/n)\le 2/3+O(\rho^4+1/n)$. Hence
$$
c_3 K L^{-1/2}+c_3\mathbb E(a^2/L)+\tfrac34\mathbb E(D_e+D_o)
\le O_W(L^{-1/2})+O(\rho^4). \tag{13}
$$

First take $K=1$. The upper-level deletion fraction defining $\rho$ is bounded by the corresponding fraction for $A'$. In each type the latter is bounded by $D_\xi$ plus the mass between $k$ and $b_\xi$, at most $O_W(L^{-1/2})+O(|a|/\sqrt L)$ by (2). Averaging and applying Cauchy–Schwarz and (13) gives
$$
\rho^2\ll_W L^{-1/2}+\rho^4.
$$
Since $\rho=o(1)$, this implies $\rho^4\ll_W 1/L$. The parameter $\rho$ does not depend on $K$. Return to (13) with an arbitrary fixed $K$. All error constants there are independent of $K$, so taking $K$ larger than a sufficiently large constant depending only on the already fixed $W$ is impossible. This contradiction proves the lower bound and completes the theorem.

