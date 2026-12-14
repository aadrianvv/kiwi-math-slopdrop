# The phase of nonsmooth greedy expansions: the power-gap law

Research draft. Proposed proof, pending independent review.

## 1. Statement and background

Let $\lambda_1>\lambda_2>\cdots>0$ be summable and interval filling:
$\lambda_j\le\sum_{i>j}\lambda_i$. For $x\in I=[0,\sum_j\lambda_j]$ the binary greedy expansion takes each weight, in order, whenever it does not overshoot the current remainder. Write its digits $\epsilon_j(x)$. The remainder is bounded by the sum of the unused weights by induction, so the expansion is exact. A function $G:I\to\mathbb C$ is greedy-additive if
$$
 G(0)=0,\qquad \sum_j|G(\lambda_j)|<\infty,\qquad
 G(x)=\sum_j\epsilon_j(x)G(\lambda_j).
$$

For smooth sequences ($\lambda_{n+T}\le\lambda_n/2$ for some fixed $T$) the positive-measure rigidity theorem of [Daróczy–Kátai (1988), Theorem 7.5, p.199](https://real-j.mtak.hu/7475/1/MTA_ActaMathHung_51.pdf#page=205) precludes nonlinear absolutely continuous examples. Compare [Kátai (2009), Conjecture 3](https://publi.math.unideb.hu/paper/1392/download/10_5486_PMD_2009_4342.pdf#page=7), concerning one-point differentiability under smoothness.

The opposite phenomenon at $\lambda_n=1/(n(n+1))$ is **not new**: see Daróczy–Kátai, [Positive additive functions with respect to interval filling sequences and some sequences of integers with gap conditions](https://doi.org/10.1007/BF00972316), as reported in [T. Z. Szabó's 1993 dissertation, §6.1, p.51](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=osu1487844105976394&disposition=inline). Positive continuous nonlinear examples there are already differentiable almost everywhere by [the 1988 paper, Theorem 5.1](https://real-j.mtak.hu/7475/1/MTA_ActaMathHung_51.pdf#page=197), which gives monotonicity. We do not claim the first nonlinear example or any everywhere-differentiable counterexample. The purpose here is to **classify the whole absolutely continuous space** under a power-gap hypothesis.

**Theorem 1.** Suppose for some $p>1$, $c,\eta>0$,
$$
 \Delta_j:=\lambda_{j-1}-\lambda_j=cp\,j^{-p-1}(1+O(j^{-\eta})).
 \tag{1}
$$
Write $d=1+1/p$. After deleting a sufficiently long greedy prefix ending in a zero, let $r_0$ be the remaining amount and $r_t$ the amount left after taking a further $t$ nonzero digits. Almost everywhere the following limit and phase exist:
$$
 V=\lim_{t\to\infty}d^{-t}\log(1/r_t)\in(0,\infty),
 \qquad \Phi(x)=\log_d V\bmod 1.
 \tag{2}
$$
This is a spatial definition: choose the first sufficiently late zero, use the limit on its Borel set of existence, and put an arbitrary value elsewhere. Deleting a further digit multiplies a positive finite limit by $d$, so its phase is independent of the choice. The image $\nu$ of Lebesgue measure on $I$ by $\Phi$ is equivalent to Lebesgue measure on $\mathbb R/\mathbb Z$. Precisely the absolutely continuous greedy-additive functions are
$$
 \boxed{G(x)=\int_0^x f(\Phi(u))\,du,\quad f\in L^1(\mathbb R/\mathbb Z,\nu).}
 \tag{3}
$$
This is an isometric bijection for total variation. For Lipschitz functions it restricts to an isometric bijection from $L^\infty$ of the ordinary circle, with the Lipschitz constant as norm. In particular $1\le f\le3$ with real nonconstant $f$ gives a nonlinear increasing bi-Lipschitz example.

## 2. Derivatives and deletion

Some observations will apply again below. We only use that $\Delta_j=o(\lambda_j)$ in this section. In a sufficiently small interval $(0,s_*)$, let $j(x)$ be the index with $\lambda_j\le x<\lambda_{j-1}$ and put $T(x)=x-\lambda_{j(x)}$. This subtracts one chosen digit and leaves a remainder $<\Delta_j<\lambda_j$. Thus the later expansion is the ordinary greedy expansion of $Tx$. We can assume $Tx\le x/2$. Terminations and eventually all-one expansions form a countable exceptional set.

For absolutely continuous $G$, put $g=G'$ using a Borel version. Greedy additivity gives
$$
 g(x)=g(Tx)\quad\text{a.e. on }(0,s_*),
 \tag{4}
$$
by differentiating the identity $G(x)=G(\lambda_j)+G(x-\lambda_j)$ on each open digit interval. More generally whenever $x$ has a given prefix of length $n$, with value $P$ and $0\le x-P<\lambda_n$, its suffix is the ordinary greedy expansion of $x-P$. The prefix cell is an interval, and hence $g(x)=g(x-P)$ almost everywhere in that subcell. This applies after every sufficiently late zero. There are only countably many cells, and all translations and iterates used here preserve null sets under inverse images.

Conversely, suppose an almost everywhere defined measurable phase on $(0,s_*)$ is unchanged by $T$. Extend it to $I$ by deleting a sufficiently long prefix ending in a zero; consistency follows because every later nonzero digit then uses $T$. A bounded invariant can be extended the same way. On any subcell as above, the extended phase agrees almost everywhere with the phase at $x-P$: delete additional equal suffix digits until reaching a sufficiently late zero in both expansions. For $g=f\circ\Phi$ integrable on $I$, set $G(x)=\int_0^x g$. If $P$ is a prefix value through digit $j-1$ and the next digit of a given expansion is $1$, then $P+t$ for $0<t<\lambda_j$ still has the same earlier prefix: no earlier digit can increase and each earlier chosen digit stays affordable. Consequently $g(P+t)=g(t)$ almost everywhere in this interval and
$$
 G(P+\lambda_j)-G(P)=G(\lambda_j).
$$
The same holds for the integral of $|g|$. Applying the latter to the all-one expansion of the right endpoint gives $\sum_j|G(\lambda_j)|\le\int_I|g|$. Telescoping at all finite prefixes and taking limits proves greedy additivity. It thus suffices to identify the bounded invariants in (4); general measurable finite invariants follow by applying a bounded injective Borel transformation with Borel inverse on its image.

## 3. Coupling whole itineraries

Here is an elementary transfer that will also accommodate a nonlinear drift. Write $y=-\log x$. Suppose on each cell $\lambda_j\le x<\lambda_{j-1}$ of sufficiently small values,
$$
 \left|\log(1/\Delta_j)-B(y)\right|+\Delta_j/\lambda_j
       \le C\exp(-a y^\gamma)
 \quad (a,\gamma>0)
 \tag{5}
$$
and $B(y)\ge y+1$ eventually. Compare the greedy itinerary started at a uniform point $r_0$ of $(0,s)$ with
$$
 Y_0=\log(1/s)+E_0,\qquad Y_{t+1}=B(Y_t)+E_{t+1}
 \tag{6}
$$
where the $E_i$ are independent standard exponentials. Take $s_*$ small enough for all local estimates and $0<s\le s_*$.

Put $j_t=j(r_t)$, $r_{t+1}=Tr_t$. Conditional on the earlier indices $j_0,\ldots,j_{t-1}$, the remainder $r_t$ is uniform on $(0,b_t)$, where $b_0=s$ and
$$
 b_{t+1}=\min(b_t,\lambda_{j_t-1})-\lambda_{j_t}.
$$
This follows by translating the selected cell, possibly clipped at the top. Also $b_t\le2^{-t}s$. Given the index sequence, independently resample $z_t$ uniformly in $[\lambda_{j_t},\min(b_t,\lambda_{j_t-1}))$. These auxiliary samples do not change the itinerary and
$$
 Z_t:=\log(1/z_t)=\log(1/r_t)+O(\exp(-a[\log(1/s)+t\log2]^\gamma)).
 \tag{7}
$$

The law of $Z_0$ equals that of $Y_0$. Conditional on $Z_0,\ldots,Z_t$ (which reveal the selected indices so far), $Z_{t+1}$ is a standard exponential shifted by $\log(1/b_{t+1})$: the resamplings up to $t$ give no further information on the later indices. Except when the selected cell at time $t$ is clipped, the shift is within the error in (5) of $B(Z_t)$. The probability of selecting the one clipped cell, conditional on the preceding indices, is at most $\Delta_j/b_t\le\Delta_j/\lambda_j$ for that cell. The total variation distance of exponentials with two different shifts is at most their shift difference in absolute value. Hence the path laws of $Z$ and $Y$ have total variation distance at most
$$
 \rho(s):=C'\sum_{t\ge0}\exp(-a[\log(1/s)+t\log2]^\gamma)=o(1)
 \quad(s\downarrow0).
 \tag{8}
$$
Indeed, on finite paths replace the transitions from last to first so that each error is averaged against the true past. The bound extends to infinite paths by approximation with cylinder sets for the sum of the two probability measures.

For clarity, a bounded real invariant $g$ in (4) can be read as a **single shift-invariant Borel observable of the path**, valid for all $s$. Extend it arbitrarily as a bounded Borel function off the local interval. On paths of sufficiently large positive logarithms set
$$
 H((y_i))=\limsup_{t\to\infty}
 g\left(\sum_{i\ge t}\lambda_{j(\exp(-y_i))}\right),
 \tag{9}
$$
using a constant on divergent paths. Only paths with all $y_i$ in the local range are needed. For the resampled path the sum is exactly $r_t$ and (4) gives $H(Z)=g(r_0)$ almost surely. No assertion of exact greedy consistency for the ideal path is required.

Two consequences of (8) will be used.

* If on the ideal paths the phase exists almost surely by a limit formula stable under (7), its law is absolutely continuous, and $H=f(\Phi)$ almost surely with a **common** Borel $f$ for all $s$, then the same assertions hold on actual greedy paths almost everywhere. The same implication holds for constant $H$ without a phase.
* Indeed, each failure (including hitting any fixed null set of phases) has probability $\le\rho(s)$ on $(0,s)$. It is unchanged by deleting a digit, up to the null set in (4), because existence and phase of the limits used here are invariant under reindexing. Starting at any fixed uniform interval $(0,s)$, the conditional law at time $t$ is uniform on $(0,b_t)$, so the failure probability is at most $\rho(2^{-t}s)$ for every $t$. This tends to zero. Extension to $I$ uses §2.

## 4. Identification for power gaps

In (1), replacing $\eta$ by $\min(\eta,1)$ if necessary, summation gives $\lambda_j=cj^{-p}(1+O(j^{-\eta}))$. Thus (5) holds with $\gamma=1$, some $a>0$, and
$$
 B(y)=dy+b,\qquad b=p^{-1}\log c-\log p .
$$
For the ideal process,
$$
 V_Y=\lim d^{-t}Y_t=Y_0+\frac{b}{d-1}+\sum_{i\ge1}d^{-i}E_i .
 \tag{10}
$$
The sum is almost surely finite by expectation and $V_Y>0$ for small enough $s_*$. The joint law of $(V_Y,(E_i)_{i\ge1})$ is absolutely continuous with respect to Lebesgue measure times the product noise law, by integrating first over the independent initial $Y_0$. This also gives absolute continuity of the phase $\log_d V_Y\bmod 1$.

We give the tail argument explicitly, to avoid assuming that the law of a limit alone identifies all invariants. For almost every noise vector $e=(e_i)_{i\ge1}$ and all sufficiently large $v$ (depending on $e$) the path with $V_Y=v$ is recovered by
$$
 y_t=d^t v-\frac{b}{d-1}-\sum_{i>t}d^{t-i}e_i .
 \tag{11}
$$
For every $v>0$ this gives an eventually local path for almost every $e$, since $\sum d^{-i}e_i<\infty$. Evaluate $H$ on its eventual tail, ignoring any nonlocal initial part; (9) makes this well defined. This version depends, for fixed $v$, only on the noise tail after any prescribed finite number of coordinates. Kolmogorov's zero-one law makes it constant almost surely in $e$, say $h(v)$, taken Borel by integration. Fubini and the joint absolute continuity just proved give $H=h(V_Y)$ for every start law (6). Shifting the path in (11) sends $(v,e)$ to $(dv,\operatorname{shift} e)$; hence $h(dv)=h(v)$, so $h(v)=f(\log_d v\bmod1)$. Real and imaginary parts may be handled separately.

This proves (2), the required invariant representation and $\nu\ll\mathrm{Leb}$ by (7)–(9). To check the reverse absolute continuity, let $D$ be any positive-measure subset of the circle. Average the small-interval starting laws with $\log(1/s)=d^{k+t}$, $0<t<1$ uniform and $k\to\infty$. In (10) the limit is $d^{k+t}+W$ for a finite random $W$ independent of $t$. For fixed $W$, the map $t\mapsto\log_d(d^{k+t}+W)-k$ tends to the identity in $C^1[0,1]$. The images of uniform measure therefore converge in total variation to uniform measure, also modulo one. Dominated convergence and (8) show that these averaged **actual** probabilities of $D$ tend to its positive measure. Hence $\nu(D)>0$. Finally (3) follows from §2, and the norm statements follow from the integral formula for variation and the essential-supremum formula for the Lipschitz constant. This proves Theorem 1.
