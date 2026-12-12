# The sharp leading term for small excess

For
$$
 1\le t=o(n^{1/3}/\log n)
$$
the lower construction can be improved to match the classical upper bound in the leading term,
$$
 f(\pi(n)+t,n)\sim2\pi(\sqrt n).
$$
We give details, using the same definitions as in [the main proof](../../p16a-prime-supports.md).

Use $P=c_1 n^{1/3}$, $N=\lfloor c_2 n^{1/3}/\log n\rfloor$, and $m=N+t$, with the same large and small constants respectively as in the final paragraph there. Fix $0<\varepsilon<1/10$. Form $m$ ordered quadruples of pool vertices. For each of the four positions independently place a uniform random permutation of the pool in the first $N$ rows, and fill the remaining $t$ rows by independent uniform vertices. Repetitions within and between quadruples are harmless since private primes distinguish all the resulting integers.

With probability tending to one, no $s\le(1-\varepsilon)N$ pool vertices contain the supports of $s+1$ rows. Indeed, for any fixed $s+1$ rows and fixed $s$ vertices the probability is at most $(s/N)^{4(s+1)}$ by sampling without replacement in the first part. For $s\le cN$ with small fixed $c>0$, the earlier union bound gives at most $(C(s/N)^2)^{s+1}$, summable to $o(1)$ by dominated convergence. For $cN<s\le(1-\varepsilon)N$, any selected rows include $d=N(s/N)+o(N)=s+o(N)$ permutation rows. The probability for fixed rows and vertices is at most
$$
 \left(\frac{\binom{s}{d}}{\binom N d}\right)^4
 \le \exp(-4N H(s/N)+o(N)),
$$
where $H(x)=-x\log x-(1-x)\log(1-x)$ and the probability is zero when $d>s$. Stirling's estimates are uniform here since $t=o(N)$. There are $\binom Ns\binom m{s+1}=\exp(2N H(s/N)+o(N))$ choices, proving the claim.

As in the main proof give each quadruple two private end primes in $(P/2,P]$, each multiplied by the corresponding pair from the quadruple. To join the end primes use internal path vertices drawn from the ascending list of primes in
$$
 (\varepsilon\sqrt n,(2-2\varepsilon)\sqrt n].
$$
This list has length $L=(2-3\varepsilon+o(1))\pi(\sqrt n)$. By the prime number theorem the $i$-th smallest and $i$-th largest entries have sum $(2-\varepsilon+o(1))\sqrt n$ uniformly in $i$, and adjacent gaps are $o(\sqrt n)$. Order the list by alternating smallest remaining, largest remaining, smallest remaining, and so forth, as in the alternating prime construction of Erdős and Straus (1970, pp. 139–140). Neighboring entries thus have sum at most $2\sqrt n$ and product at most $n$. Split the ordered list into $m$ consecutive paths with sizes differing by at most one. End primes have product at most $n$ with any internal vertex. Use the resulting chains and all singleton primes outside the pool and private sets.

Every positive-excess subfamily minimal by inclusion uses complete chains, hence uses more than $(1-\varepsilon)N$ chains. Its union of prime supports has size at least
$$
 (1-\varepsilon)N\lfloor L/m\rfloor
 \ge ((1-\varepsilon)(2-3\varepsilon)+o(1))\pi(\sqrt n).
$$
Let $\varepsilon$ decrease to zero to conclude.

## Errors smaller than logarithmic powers

The same construction gives, for any fixed $A>0$,
$$
 f(\pi(n)+t,n)=2\pi(\sqrt n)+o\left(\frac{\pi(\sqrt n)}{\log^A n}\right)
 \quad\text{if}\quad 1\le t=o\left(\frac{n^{1/3}}{\log^{A+1} n}\right).
$$
For $t=1$ the corresponding precision was already obtained by Erdős and Straus. We explain the uniformity in $t$, since simply keeping the fixed endpoints of the prime interval above would lose precision.

Put $S=\pi(\sqrt n)$. Choose $\eta\ge(\log n)^{-A-1}$ with $t/N=o(\eta)$ and $\eta=o((\log n)^{-A})$, for example the maximum of the lower limit and $\sqrt{(t/N)(\log n)^{-A}}$. In the row argument take $\varepsilon=\eta$. For $cN<s\le(1-\eta)N$ set $j=N-s$. Each choice of $s+1$ rows uses $d$ permutation rows with $s-d\le t$ if $d\le s$. For $d>s$ the probability is zero. Otherwise the logarithms of $\binom Ns$, $\binom m{s+1}$ and $\binom Nd$ all equal
$$
 N H(s/N)+o(N H(s/N))
$$
uniformly. Indeed the changes in the entropy terms are $O((t+1)\log(eN/j))$ by differentiating, while $\log\binom{s}{d}\le t\log(eN/t)$ for large $n$. These errors and the logarithmic Stirling errors are $o(j\log(eN/j))$ since $t=o(j)$ uniformly and $j\ge\eta N$. Here $NH(s/N)\asymp_c j\log(eN/j)$. The resulting negative exponent dominates $\log N$, so the union bound still tends to zero.

For the internal paths take primes of indices from $\lceil\eta S\rceil$ through $\lfloor(2-4\eta)S\rfloor$. They lie above the pool and end primes for large $n$, and the list has length $L=(2-O(\eta))S$. In the alternating arrangement, consecutive indices $i,j$ satisfy $(i+j)/2\le (1-\eta)S$. Write $\mathrm{li}$ for a fixed logarithmic integral with derivative $1/\log x$ on $x>2$. Uniformly for these indices the prime number theorem with the classical zero-free-region error gives
$$
        \mathrm{li}(p_i)=i+o(\eta S),\qquad \mathrm{li}(\sqrt n)=S+o(\eta S).
$$
Indeed the primes in question lie between $n^{2/5}$ and $3\sqrt n$ for large $n$, and the errors beat every fixed inverse power of $\log n$ relative to $S$. The function $\log(\mathrm{li}^{-1}(v))$ is concave for large $v$, since its derivative at $\mathrm{li}(x)$ is $(\log x)/x$. Thus $(\log p_i+\log p_j)/2\le\log\sqrt n$, which gives exactly the required product constraint. The end-prime products also fit.

At least $(1-\eta)N$ whole paths are necessary, so the support size is at least $(1-\eta)N\lfloor L/m\rfloor=2S-O(\eta S+N)$, using $m=N+t$. As $N=o(\eta S)$, the classical upper bound $2S+1$ proves the assertion.
