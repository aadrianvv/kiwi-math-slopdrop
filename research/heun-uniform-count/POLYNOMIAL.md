# A polynomial bound for the unitarizable Heun parameters

Research draft. This sharpens the size of the estimate in [the main note](PROOF.md); the question, distinctions from prior work, equation, and hypotheses are unchanged. All section and equation numbers cited below refer to that note.

**Theorem.** With
$$
 K=1+\left\lceil\sum_{j=0}^3|\alpha_j^2-1/4|\right\rceil,\qquad B=10^8 K ,
$$
the number of distinct accessory parameters $q$ with projective monodromy conjugate into $\mathrm{PSU}(2)$ is at most
$$
 10^{120} B^3(\log B)^2 .
$$
The bound is uniform in the locations of the singularities, including as they approach collision. No sharpness is claimed.

Use (1)–(4), and keep $b=1/100$, $r=10^{-5}$. Replace the auxiliary constants by
$$
 m=\lceil10^{14} B(\log B)^2\rceil,\qquad
 T_*=10^{30}m,\qquad M=e^{100 B}.
$$
There are three changes: a tilt depending on the modulus for $T\le T_*$; a one-disk argument for the leading coefficient for $T>T_*$; and a filtered derivative estimate that works with $T$ merely a large constant times the jet order.

## 1. Counting on tori with $T\le T_*$

Keep (4), obtained with the original pair of periods, but in §3 use
$$
 \omega_1=1,\qquad \omega_2=u+iT,\qquad
 u=\theta\pm2\lceil T/2\rceil
$$
with the sign of $\theta$ (either at zero). Then $T\le |u|\le 4T$, $|\omega_2|\le5T$. Keep the path through $1/4$ and denote its trace by $\chi_2$. At each row crossing the offset is still $1/4$ modulo one. The slope is at most four, so within vertical distance $1/32$ the horizontal clearance from row poles is at least $1/8$. The proof of (2) still applies, with the arc length factor less than five, hence so does (3). In the horizontal estimate (3) we may replace $10^4K$ by $10^4 K e^{-3T/2}$.

In the homotopy (5) use
$$
 R=10^{30}B.
$$
At any common zero with $L=\max(|w|,|v|)\ge R$, the smaller modulus is at least $L/100$. Indeed for the larger coordinate, one absolute imaginary projection is at least $L/10$ for the first direction or $TL/10$ for the second: if the first fails then the real part has modulus at least $0.99 L$. This applies also with conjugate periods. The corresponding interpolated trace has modulus at least half the exponential of that projection by (3). For the smaller coordinate of modulus $l$ the upper bound is $2\exp(10^4 K+|\omega_j|(1+l))$ by §2, which excludes $l<L/100$.

As in §3 write $z=\omega_j w$, $z'=\bar\omega_j v$. Then
$$
 |\cos z-\cos z'|
 \le (10^7 K/R)\exp\big(\max(|\Im z|,|\Im z'|)-\tfrac32 T\mathbf 1_{j=1}\big).
$$
By the sine product bound in §3, for each direction one of $z\pm z'$ is within $10^{-8}/T$ of $2\pi\mathbb Z$ for the first direction, within $10^{-8}$ for the second. Indeed the smaller truncated distance is at most $(50\cdot 10^7 K/R)^{1/2}$ times $e^{-3T/4}$ in the first direction and the same without the exponential in the second. Since the possible absolute determinants in (6) are $2T,2|u|\ge2T$, inverting the pair of equations gives distance less than $10^{-6}/T$ in the maximum norm to one of those four lattices.

Each lattice separately has separation at least $\pi/(5T)>1/(2T)$. Taking open balls of radius $10^{-4}/T$ about the centers, the cluster, boundary and degree argument of §3 applies verbatim. At $t=0$ the lattice indices in the ball of radius $3R$ satisfy $|n|\le 2R,\ |l|\le10TR$ by (6). Thus the number of candidates in this regime is at most
$$
 16(4R+1)(20TR+1)<10^{66} B^2 T .
$$

## 2. The long-torus estimates at the new cutoff

For $T>T_*$ revert to $\omega_2=\tau+2$. We use (7)–(17), now with the new $M$. To check this quantitatively:

* $M^{100}(1+T)^{100}<e^{T/10^6}$. In (7), instead of the unscaled bound involving $B^2$, for $1\le |w|\le 3B$ use (3) with $10^4K e^{-3T/2}$ and $|\Im w|\le3B$. For $|w|<1$ the unscaled free norm on a segment of length $s$ is at most $e^s$ and the same perturbation integral suffices.
* The row and join estimates in §4 require only the displayed slack above: in (10)–(11) the ordered exponential bounds cost at most $e^{10^7K}$ for the comparison and each free join at most $e^{4B}$. For (9) each $S_j$ costs at most $e^{10^5K}$ and the coefficient matrices $J_\pm$ have norm at most two on $|w|\le5b$. The errors and estimates (8)–(9) thus still hold. In particular $P$ has the bounds stated there.
* We will use the error estimate (12) on the **fixed complex neighborhood of radius $\eta=10^{-8}$** of each interval, rather than just radius $1/T$. The inversions and coefficient bounds are unchanged: all resolutions of the roots were made on $|x|\le 2b$ or the $4r$-neighborhood. In (13) normalization can cost $e^{\eta T}$ against the error $e^{-T/6}$. In (14) and (16), before the factors $E=e^{-2Tx}$ are inserted, each normalized trace term has error at most $e^{-T/10^4}$ as in §5. In (16) allow $|E|\le e^{2\eta T}$, a loss of at most $e^{4\eta T}$ for the two mixed factors together. All remaining constant factors and powers of $M$ in the four-factor expansion are bounded by $M^{100}$. These losses preserve the claimed error $e^{-T/10^5}$.

Consequently on each interval we have a real analytic test of the form
$$
 Q_T(x)=F_0(x)+e^{-\sigma Tx}F_1(x)+e^{-2\sigma Tx}F_2(x)+E_T(x),
 \qquad \sigma\in\{1,2\},
$$
with the coefficients bounded by $e^{2000 B}$ on the $4r$-neighborhood and $E_T$ bounded by $e^{-T/10^5}$ on the $\eta$-neighborhood. The real testing coordinates satisfy $x\ge0$.

## 3. Lower bound on a small disk

Write $\|f\|_{x,a}=\max_{|z-x|\le a}|f(z)|$. We prove at every real center $x$ of a testing interval that
$$
 \|F_0\|_{x,r}\ge e^{-m/1000}.                                     \tag{A}
$$
For this purpose first continue $P$ to the left of the imaginary axis. The interaction matrices $S_j$ in §4 are holomorphic on $|\Re w|<1$ by locally uniform convergence: on compact subsets the bound for $G(\pm t)$ is $C(1+|t|)e^{|\Re w||t|}$ and $W_j$ decays as $e^{-6|t|}$. Use
$$
 P(w)=\operatorname{tr}(J_+(w)S_1(w)J_+(w)S_0(w))
$$
on that strip, which agrees with the right-half-plane definition by §4. When $|\Re w|\le 0.05$ and $|w|\ge 0.05$, the diagonal basis of (11) gives interaction norm at most $e^{0.1|t|}|W_j(t)|/|w|$, of integral at most $1000 K/|w|$. In this basis $J_+=wP_+$, so $|P(w)|\le |w|^2 e^{2000K/|w|}$. This bound also holds in $\Re w>0$ by (10). For $|w|\le0.05$, the original interaction and $J_+$ bounds give $|P(w)|\le8 e^{2\cdot10^5 K}$. In particular on $\Re w\ge-0.01,\ |w|\le3B$,
$$
 \log^+|P(w)|\le 2\log(3B)+10^6 K/(1+|w|).
$$

Take the disk with center $z_*=B+i/4$ and radius $R_0=B+0.01$. The boundary average of this majorant is at most $100\log B$: at angular displacement $t\in[-\pi,\pi]$ from the closest boundary point to zero, $|w|\ge 2B|t|/\pi$ by the cosine law. Let $H$ be holomorphic on the disk with real part the Poisson extension of the boundary values of $\log^+|P|$. Then $f=P e^{-H}$ satisfies $|f|\le1$ there, and
$$
 |f(z_*)|\ge e^{-100\log B}
$$
since $|P(z_*)|>1$ by (10).

For $y\in[0,B+3]$ let $u=(y-z_*)/R_0$, so $|u|\le1-0.004/B$. The map
$$
 \Psi(\zeta)=z_*+R_0 (u+\zeta)/(1+\bar u\zeta)
$$
carries the unit disk onto the chosen disk, $-u$ to $z_*$, and $|\zeta|\le r/(4B)$ into $|w-y|\le r$. Apply the three-circles inequality to $f\circ\Psi$ at radii $r/(4B),1-0.003/B,1$ (take a limit at the last radius). Since $\log(4B/r)\le2\log B$ and $|f|\le|P|$, we obtain
$$
 \|P\|_{y,r}\ge\exp(-10^6 B(\log B)^2).
$$
For $\sin(2\beta z)$ the same lower bound follows already at $y+ir$.

To pass to products use the disk-average argument of §6. For each of these factors, including after $z\mapsto s_0\pm z$, the average of $\log(M^2/|f_{\rm factor}|)$ on the appropriate radius-$r$ disk is at most $4(10^6 B(\log B)^2+2\log M)$. In (13), (14) and (17) there are at most ten such factors and denominators bounded by $(2B)^8$. Summing the logarithmic bounds proves (A).

## 4. A filter with a truncated inverse

With $D=d/dx$ use the same real filter as in §7:
$$
 \mathcal L=(1+D/(\sigma T))^{2m}(1+D/(2\sigma T))^{2m}.
$$
Instead of estimating the absolute change to $F_0$, we prove quantitative nonflatness for $U=\mathcal L F_0$ itself. For any real testing center $x$, Cauchy's estimate, using $j!\le (4m)^j$ for $j\le4m$, gives
$$
 \|U\|_{x,3r}\le e^{2000 B}(1+4m/(rT))^{4m}\le e^{0.001m}.
$$
Let $P_m$ be the formal inverse of $(1+z)^{2m}(1+z/2)^{2m}$ truncated after degree $m$, evaluated at $z=D/(\sigma T)$. Its absolute coefficients before evaluation are majorized by those of $(1-z)^{-4m}$, with sum through degree $m$ at most $2^{5m}$. Hence $P_m\mathcal L-I$ has degrees $m+1$ through $5m$ only, with absolute coefficient sum at most $2^{9m+1}$. Thus
$$
 \|(P_m\mathcal L-I)F_0\|_{x,r}
 \le e^{2000 B}2^{9m+1}(5m/(rT))^{m+1}<e^{-5m}.
$$
But also
$$
 \|P_m U\|_{x,r}\le(1-m/(rT))^{-4m}\|U\|_{x,2r}
 \le e^{0.001m}\|U\|_{x,2r}.
$$
By (A), $\|U\|_{x,2r}\ge e^{-0.003m}$. The Taylor tail after degree $\lfloor m/2\rfloor$ on this disk is at most $3 e^{0.001m}(2/3)^{m/2}$. Since $\sum_{j\le m/2}2^j\le 2^{m/2+1}$, there is some $j\le m/2$ with
$$
 |U^{(j)}(x)|\,r^j/j!\ \ge e^{-m/2}.                               \tag{B}
$$

We compare derivatives in this same normalization through order $m$ at $x$. For $h=1,2$ write
$$
 \mathcal L(e^{-h\sigma T x}F_h)=e^{-h\sigma T x}V_h,
$$
where commuting through the exponential replaces one filter factor by $(D/(h\sigma T))^{2m}$; the other factor has absolute coefficient sum at most $3^{2m}$ in $D/(\sigma T)$. Therefore
$$
 \|V_h\|_{x,r}\le e^{2000B}3^{2m}(4m/(rT))^{2m}.
$$
For the product with the exponential, by $x\ge0$, the normalized derivatives through $m$ are bounded by this last expression times
$$
 \sum_{\ell=0}^m(4Tr)^\ell/\ell!\le2(4eTr/m)^m .
$$
The result is less than $e^{-3m}$. For the holomorphic error, Cauchy at radius $\eta/2$ gives
$$
 \|\mathcal L E_T\|_{x,\eta/2}
 \le e^{-T/10^5}(1+8m/(\eta T))^{4m}.
$$
Even after multiplying by $(2r/\eta)^m$ to bound all the normalized derivatives at $x$, this is less than $e^{-3m}$.

Thus with $G=\mathcal L Q_T$ we have at every such $x$,
$$
 \max_{0\le j\le m/2}|G^{(j)}(x)|\,r^j/j!\ge e^{-0.6m},\qquad
 |G^{(m)}(x)|\,r^m/m!\le e^{0.002m},
$$
by (B) and the upper estimate for $U$.

## 5. Completion

On a piece of length at most $r/100$, suppose $G$ has at least $m$ distinct zeros. At the left endpoint $x$ take an order $j\le m/2$ attaining the lower bound just obtained. By Rolle, $G^{(j)}$ has at least $m-j$ distinct zeros on the piece. Interpolating at these zeros and using the real interpolation remainder gives
$$
 |G^{(j)}(x)|\,r^j/j!
 \le \binom mj 100^{-(m-j)} e^{0.002m}<e^{-m},
$$
a contradiction. The filter costs at most $4m$ distinct real zeros on the whole interval by §7. Thus an interval of length $l$ contributes at most $4m+m(1+10^7 l)$ zeros of $Q_T$. There are fewer than $2B+5$ intervals of total length less than $3B$, and each tested real coordinate contributes at most two $w^2$. This gives fewer than $10^9 Bm$ candidates for $T>T_*$. Together with the count $10^{66}B^2 T_*$ for $T\le T_*$ it proves the theorem.
