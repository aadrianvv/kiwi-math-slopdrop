# The finite bound for arbitrary moduli

Use the notation of [the integral test](../../p15d-p15e-hybrid-discrepancy.md). Fix pairwise coprime bases $b_1,\ldots,b_s$, $s,t\ge1$, and $d=s+t$. For every sufficiently large integer $N$ coprime to the bases, a proportion $\gg_t1$ of all $g\in\{1,\ldots,N-1\}^t$ give the hybrid point set
$$
 (n/N,\phi_{b_1}(n),\ldots,\phi_{b_s}(n),\{ng/N\}),\qquad 0\le n<N,
$$
the bound
$$
 ND_N^*\ll (\log N)^d\log\log N.
$$
The final section removes coprimality with $N$. This strengthens the unrestricted-generator part of §5 to composite moduli. It makes no claim that the generator entries are units. The same order holds for discrepancy over all axis-parallel boxes, by inclusion and exclusion.

## Gcd cutoff

Choose $g$ uniformly modulo $N$ in each coordinate independently. Write $L=\lceil\log_2 N\rceil$, $X=2^L$. The event
$$
 \mathcal G=\{\gcd(g_j,N)\le L\text{ for every }j\}
$$
has probability at least a constant $c_t>0$ uniformly in $N$. To see this for one coordinate, by the Chinese remainder theorem the prime valuations of its gcd with $N$ have the joint law of $\min(V_p,v_p(N))$, with independent $\mathbf P(V_p\ge a)=p^{-a}$ for $a\ge0$. Use auxiliary variables also for primes $p\le L$ not dividing $N$. Then
$$
 \mathbf P\left(\prod_{p\le L}p^{V_p}\le L\right)
 =\prod_{p\le L}(1-1/p)\sum_{k\le L}\frac1k\gg1
$$
by Mertens' product estimate, since every integer up to $L$ has all its prime factors at most $L$. Independently, the chance that some prime $p>L$ dividing $N$ has $V_p>0$ is at most $(\log_2 N)/(L\log_2 L)=o(1)$. Intersecting the two good events bounds the gcd as claimed. Also
$$
 \sum_{e\mid N}e^{-1}\le\prod_{p\mid N}(1-1/p)^{-1}\ll\log L, \tag{6}
$$
using the same estimate for small primes and the same reciprocal sum for large primes.

## Nonzero residues and mixed resonances

Run the argument of §§1 and 5 with $\alpha=g/N$. For each modulus $B$ of a Halton interval and frequency $h\ne0$, the residue $Bh\cdot g$ is uniform on the multiples of $\gcd(N,h_1,\ldots,h_t)$ modulo $N$, since $B$ is a unit. Thus
$$
 \mathbf P(0<\|Bh\cdot g/N\|<u)\le2u.
$$
As in §5, outside probability $O(1/L)$ there is no nonzero-residue event above level $L^{d+1}$, and the expected nonzero-residue bound truncated to levels at most this is $O(L^d\log L)$.

For an exact resonance $Bh\cdot g=0\pmod N$ with $h\ne0$, recall the charge $O(1+M/P)$ per frequency for a product of scales $H_j$, $P=\prod H_j\le X$, $|h_j|\le2H_j$, with $M\le N$. For remainders only the $O(1)$ term is used. Fix the support $I$ of $h$, $r=|I|\ge2$. The expected number of resonances in these ranges is bounded by
$$
 \frac1N\sum_{e\mid N}e\prod_{j\in I}2\left\lfloor\frac{2H_j}{e}\right\rfloor
 \ll \frac PN\sum_{e\mid N}e^{1-r}\ll\frac PN\log L.
$$
Indeed, the resonance probability is $\gcd(N,h_1,\ldots,h_t)/N$ and the gcd is at most the sum of its positive divisors. By (6), the expected charge is $O(\log L)$ per product, uniformly allowing $M=N$. There are $O(L^t)$ products with multiplicities for each of $O(L^s)$ moduli, giving $O(L^d\log L)$ in total.

## Single-coordinate resonances

On $\mathcal G$ a resonance supported on coordinate $j$ requires $h_j$ divisible by $N/\gcd(g_j,N)$. Thus there are at most $4H_j L/N$ such frequencies, and none unless $H_j\ge N/(2L)$. For the $O(1)$ charge from the envelope bound (2), sum over **all** products, remainders included. For each fixed $j$,
$$
 \sum_{H_1\cdots H_t\le X} H_j
 \le 2X\prod_{i\ne j}\sum_{k\ge0}2^{-k}\ll_t N,
$$
where the $H_i$ are dyadic and at least one. Remainder multiplicities are bounded by $t$. This costs $O(L)$ per $B$.

The $M/P$ charge occurs only for a full product from the smoothed Fourier sum. Every factor with $H_i>1$ has zero mean, so a frequency supported only on $j$ occurs there only if $H_i=1$ for every $i\ne j$. Thus $P=H_j$ and there are only $O(\log L)$ dyadic possibilities from $N/(2L)$ to $X$. Each costs at most $O((M/H_j)H_j L/N)=O(L)$, hence $O(L\log L)$ per $B$. The total on $\mathcal G$ is $O(L^{s+1}\log L)$, sufficient as $t\ge1$.

All expectation bounds above were unconditional. Apply Markov's inequality to the sum of the truncated nonzero-residue and mixed-resonance bounds with a sufficiently large constant so the probability of exceeding that multiple of $L^d\log L$ is at most $c_t/4$. Discard the exceptional high levels at cost $O(1/L)$ and intersect with $\mathcal G$. This leaves probability at least $c_t/2$ for large $N$. Every generator in this intersection has nonzero entries, proving the result.

## Removing coprimality with the sample size

In fact the same conclusion holds for **every** large integer $N$, keeping only pairwise coprimality among the Halton bases. Keep the global choice of $L$, the cutoff $\mathcal G$ and the truncation of the Halton boxes. For each resulting modulus $B$ put
$$
 N_B=N/\gcd(B,N),\qquad B'=B/\gcd(B,N).
$$
Then $B g/N=B'g/N_B$, with $B'$ coprime to $N_B$. A prefix of length at most $N$ contains at most $\lceil N/B\rceil\le N_B$ terms of this residue class. Discard classes with $N_B=1$ at cost $O(1)$ each, and for all others apply §1 to the rotation at the **local** horizon $X_B$ equal to the least power of two at least $N_B$. Thus $M\le N_B$, $P\le X_B<2N_B$, with still $O(L^t)$ products and frequencies bounded by $2X$. The reduction of $g$ modulo $N_B$ is uniform unconditionally, and on $\mathcal G$ its coordinate gcds with $N_B$ are at most $L$. Consequently all nonzero-residue and resonance bounds above apply with $N_B$ in place of $N$ and the same global $L$, using $\sum_{e\mid N_B}1/e\le\sum_{e\mid N}1/e$. The intersection argument is unchanged.
