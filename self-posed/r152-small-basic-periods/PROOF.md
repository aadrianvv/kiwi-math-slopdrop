# An asymptotic expansion for the small basic periods

Use the notation and results of the [period-set draft](../../results/enumerative-combinatorics/r106-period-sets-of-words/PROOF.md). Thus $K_n$ counts the distinct period sets of words of length $n$, $K_0=1$, and $E_n$ counts those with basic (least positive) period $p\le n/2$. This gives a refinement of the enumeration problem studied by [Guibas and Odlyzko (1981)](https://doi.org/10.1016/0097-3165(81)90038-8) and [Rivals and Rahmann (2003), §4](https://www.lirmm.fr/~rivals/PUBLI/FILES/RivalsRahmannJCTA03.pdf). For context [Rivals (2024), §6](https://arxiv.org/abs/2410.12077) discusses the empirical distribution of basic periods in this range. We do not use that paper in the proof.

For integers $j\ge2$ write $C_j(n)$ for the count with $\lfloor n/p\rfloor=j$. Define
$$
 A_k=2^{k+1}j-(j-1),\qquad a_k=A_k/2^k,
 \qquad \beta_k=\log_2(2/a_k)\quad(k\ge0),
$$
suppressing $j$. For $k\ge0$ put
$$
 T_{j,k}(n)=
 \sum_{\substack{t\ge0,\ d_0,\ldots,d_k\ge1\\
 A_k t+j\sum_{i=0}^k 2^i d_i=n}}K_t .
$$
Each term counts an explicit disjoint subclass. For fixed $j\ge2$ and $k\ge0$ we have
$$
 0\le C_j(n)-\sum_{i=0}^{k}T_{j,i}(n)
 \le K_n n^{\beta_{k+1}+o(1)}, \qquad
 T_{j,k}(n)\sim
 \frac{A_k^k K_{\lfloor H\rfloor}}{j^{k+1}2^{k(k+1)/2}}
 \left(\frac H{\log_2 H}\right)^{k+1},\quad H=n/A_k. \tag{1}
$$
In particular $T_{j,k}=K_n n^{\beta_k+o(1)}$, with $\beta_k$ strictly decreasing to $-\log_2 j$. The bound for $j=2$ also holds with $E_n$ in place of $C_2(n)$. Hence the recurrence for $K_n$ has infinitely many successively smaller corrections, of relative orders
$$
 n^{\log_2(2/3)+o(1)},\quad
 n^{\log_2(4/7)+o(1)},\quad
 n^{\log_2(8/15)+o(1)},\quad\ldots.
$$
One must subtract the **exact sums** $T_{j,i}$ to isolate later terms.

In particular, with $H=n/(j+1)$,
$$
 C_j(n)\sim \frac{H K_{\lfloor H\rfloor}}{j\log_2 H}.
$$
Conditionally on $p\le n/j$ for a uniform random period set,
$$
 \frac{j\log_2 H}{H}(p-H)\ \Longrightarrow\ \mathrm{Exp}(1).
$$
Thus almost all the mass under this upper cutoff concentrates just above the *next* reciprocal cutoff $n/(j+1)$.

## Decomposition

Let $r=n\bmod p$ and let $s$ be the largest proper border length strictly below $p$, including zero. We have $r\le s$ and $r$ is either $s$ itself or one of its proper borders. The set is specified by $p$ and the length-$s$ period set, as all border lengths at least $p$ are forced. Put $h=p+r-s$. The length $p+r$ is a border since $n=jp+r$ and $j\ge2$. Its longest proper border has length $s$ since no border length lies in $[p,p+r)$. In particular $h>r$ and if $h\le s$ then $h$ is a period of the length-$s$ border.

When $h>s$, every choice described above works. For $s>0$ take a word of length $s$ with the desired period set and concatenate two copies separated by $h-s$ copies of a fresh letter. This word of length $p+r$ has least period $h$ and period $p$ since it has border $r$. For $s=0$ use an unbordered word of length $p$. Extend with period $p$ to length $n$. A smaller least period would divide $p$ by Fine–Wilf, so would be at most $p/2<h$, impossible on the prefix of length $p+r$. Alphabet independence allows this construction.

Starting at $s$, descend to the longest proper border until reaching $r$. Call a step ordinary if the new length is strictly less than half the current length. If there are $k$ steps and all are ordinary, write the lengths as
$$
 s=s_0,\ s_1,\ldots,s_k=r=t,\qquad
 s_{i-1}=2s_i+d_i,\qquad h=s+d_0 .
$$
Every step is freely realizable by the same separated-copies construction (or an unbordered word when the inner border has length zero). Since $n=2js-(j-1)r+jd_0$, the resulting count is exactly $T_{j,k}$, without multiplicities.

## Bounds for the excluded cases

We repeatedly use $K_{\lfloor cn\rfloor}/K_n=n^{\log_2 c+o(1)}$ for fixed $c>0$, and $\max_{b\le x}K_b=O(K_{\lfloor x\rfloor})$, from the binary partition comparison. When counting a free choice of a border on a length proportional to $n$, the factor can be taken as $n^{o(1)}$ by the many-period estimate (2) of the main draft. Precisely, for each fixed $\epsilon>0$ the ordinary cost is at most $1+n^\epsilon$, while the exceptional family is negligible even after polynomially many choices. This applies also to a fixed number of border choices. In these estimates a counted length below $cn$ for sufficiently small fixed $c$ may always be handled separately by the crude polynomial factor times $O(K_{\lfloor cn\rfloor})$, choosing $c$ after fixing the desired power saving.

First suppose $h\le s$. Let $u$ be the least period of the length-$s$ border, and $w$ its greatest border length below $u$. Write $s=lu+b$, $0\le b<u$. Then $b\le w$, $w<u$, and $s>2w$ (if $l=1$, $b=w$). Since
$$
 n=js+jh-(j-1)r>js+h\ge js+u,
$$
we have $w<n/(2j+1)$. Once the period set of the length-$w$ border is chosen, $b$ is $w$ or a border of it. Each of $r$ and $s-h$ is either $w$, a proper border of $w$, or a forced border of the form $s-au$ for $1\le a\le l$. For $w\ge cn$ the integers $l,j,a$ are bounded. For these fixed choices $u$ is uniquely determined by $n=js+jh-(j-1)r$. Indeed, as affine functions of $u$, $s$ has slope $l$, $h$ has positive slope and $r$ has slope at most $l$. Thus this case costs at most
$$
 K_n n^{\log_2(2/(2j+1))+o(1)} . \tag{2}
$$
The same estimate applies to the union over all quotients $\ge j$, by the same argument with the quotient an additional bounded choice when $w\ge cn$.

If $h>s$, then $s<n/(j+1)$. A choice of $s$, its period set, $r$ and $j$ determines $p$. Summing this bound, also for all quotients $\ge j$, gives at most $K_n n^{\log_2(2/(j+1))+o(1)}$, since $s\ge cn$ implies $j$ bounded. Together with (2) this gives in particular
$$
 E_n\le K_n n^{\log_2(2/3)+o(1)}. \tag{3}
$$

Now fix the quotient $j$ and suppose $h>s$. After $i$ ordinary steps without passing $r$, put $t=s_i$. Since $r\le t$ and $s\ge2^i t$, we have $t\le n/A_i$. A chain of $k+1$ ordinary steps, possibly followed by more steps, therefore costs at most
$$
 O(n^{k+2+o(1)} K_{\lfloor n/A_{k+1}\rfloor})=K_n n^{\beta_{k+1}+o(1)} .
$$
Indeed choose $s_0,\ldots,s_{k+1}$, the last period set, and $r$ among its borders including itself. If instead the first nonordinary step occurs immediately after $i\le k$ ordinary steps, the last set at $t=s_i$ is counted by $E_t$. By (3) the corresponding bound is
$$
 K_n n^{\beta_i+\log_2(2/3)+o(1)}.
$$
For $i\ge1$ this exponent is strictly below $-\log_2 j$ since $a_i\ge(3j+1)/2$. When $i=0$ let $u\le t/2$ be the least period at $t=s$. If $u\le t/3$, the union bound above for quotients $\ge3$ replaces $\log_2(2/3)$ by $-1$, sufficient. If $u>t/3$, then $r$ is a proper border and so $r\le t-u<2t/3$. Thus $n>(4j+2)t/3$, and summing (3) up to this improved cutoff gives exponent
$$
 1+\log_2(3/(4j+2))+\log_2(2/3)=\log_2(2/(2j+1)).
$$
This proves the error bound in (1). For $E_n$ the additional quotients $\ge3$ cost at most $K_n n^{-1+o(1)}$, also sufficient.

## Evaluation of the terms

For $H=n/A_k$ put $\rho=(\log_2 H)/H$. By §4 of the main draft, $K_t/K_{\lfloor H\rfloor}$ tends uniformly to $e^{-\rho(H-t)}$ up to an additive $o(1)$ for $0\le \rho(H-t)\le C$, and is $O(e^{-\rho(H-t)})$ in the full range. The sum over the positive $d_i$ is restricted by a single congruence modulo $A_k$, with exactly a $1/A_k$ fraction of residue vectors allowed since $\gcd(j,A_k)=1$. On each residue vector apply the Riemann sum in coordinates $x_i=\rho d_i$. The exponential bound controls the tails. Thus
$$
 \frac{\rho^{k+1}T_{j,k}(n)}{K_{\lfloor H\rfloor}}
 \longrightarrow
 \frac{1}{A_k}\prod_{i=0}^k \int_0^\infty
 e^{-j2^i x/A_k}\,dx
 =\frac{A_k^k}{j^{k+1}2^{k(k+1)/2}}.
$$
This gives (1). For the conditional law, higher quotients and all other terms besides $T_{j,0}$ are negligible. In this term $n=jp+t$ and $H-t=j(p-H)$, so the one-dimensional Riemann sum gives the stated exponential limit.

The companion [check](hierarchy.py) verifies the exact chain counts by direct binary enumeration up to length 19.

## Scope

This concerns the basic-period counts in the classical enumeration problem. It does not show whether the aggregate periodic profile in the main draft is constant. Searches for period sets, basic periods and autocorrelations on both comparison repositories, arXiv, Crossref, DataCite and Zenodo did not locate the stated expansion. Crossref and DataCite dissertation searches found no direct match. An OpenAlex dissertation query was rate limited. These checks do not certify priority.
