# The number of distinct period sets up to relative error

Research draft. Let $K_n$ be the number of distinct period sets of words of length $n$ on an alphabet of at least two letters ([OEIS A005434](https://oeis.org/A005434)). Let $B(N)$ count unordered partitions of $N$ into powers of two, including ones. We propose
$$
 K_n=B(n+1)\left(\Psi\left(\log_2\frac{n+1}{\log_2(n+1)}\right)+o(1)\right),                 \tag{1}
$$
where $\Psi$ is a bounded continuous one-periodic function bounded away from zero, specified by convergent series below. We do not decide if $\Psi$ is constant. In particular $K_n=\Theta(B(n+1))$.

The old problem and the distinction from known results are important. [Guibas and Odlyzko (1981)](https://doi.org/10.1016/0097-3165(81)90038-8) studied these counts and established alphabet independence. [Rivals and Rahmann (2003), §5 and Lemma 5.8](https://www.lirmm.fr/~rivals/PUBLI/FILES/RivalsRahmannJCTA03.pdf) gave the binary-partition lower bound $K_n\ge B(n+1)/2$. [Rivals, Sweering and Wang (2023), Theorem 15 and Corollary 19](https://arxiv.org/abs/2209.08926) settled the old conjecture that $\log K_n\sim(\log n)^2/(2\log 2)$. Their upper bound on the logarithm has error $O(\log n)$ above that main term, whereas the next term of $\log B(n+1)$ is $-(\log n)\log\log n/\log 2$. The proposed result sharpens an already solved leading-logarithm question.

## 1. Discarding words with many periods

A period $p$ means equality of the letters distance $p$ apart wherever both occur. We allow $p=n$, exclude zero and count borders by lengths $n-p$, including the empty border. We use the elementary facts that multiples of periods are periods and shorter borders of a word are exactly the proper borders of its longest proper border. More generally, if $d$ is a period of a word of length $m$, the periods strictly larger than $d$ are $d$ plus the periods of the suffix of length $m-d$, by transitivity of borders within that suffix. We also use Fine–Wilf: if $p,q$ are periods and $m\ge p+q-\gcd(p,q)$, the gcd is a period.

For any fixed $\epsilon>0$, the number of period sets with at least $n^\epsilon$ periods is at most
$$
 B(n+1)\exp(-c_\epsilon(\log n)^2)                                   \tag{2}
$$
for large $n$. We may take $0<\epsilon<1$. Use the following variant of the halving code of Rivals, Sweering and Wang (their Lemmas 16–18). The initial state is $(m,q)=(n,n)$ and always $q\le m$ is a known period. If all periods strictly below $m$ are multiples of $q$, stop. Otherwise record the first such period $d$ not a multiple of $q$, set $h=d\bmod q$, and continue on the length $m-d$ suffix with
$$
 m'=m-d,\qquad q'=\min(h,q-h,m-d).
$$
This suffices to reconstruct the set, since all periods before $d$ are known. In the suffix, $h$ is a period if it fits: the two periods $d-h$ and $d$ give period $h$ on the suffix starting at $d-h$ (also true if $d-h=0$), hence on the shorter suffix too. The next multiple of $q$ similarly gives $q-h$ if that fits. Thus $q'\le q/2$ throughout.

There are at most $2q$ choices at each step. If $d>q$ then $m'<q$, since otherwise Fine–Wilf gives a period strictly smaller than $q$ and therefore contradicts minimality of $d$. In particular **when $m'>q$ the choice of $d$ is among the proper divisors of $q$**, by applying Fine–Wilf again if $d<q$ and using that then $d$ is the least positive period. This leaves at most $2\sqrt q$ choices.

Write $L=\log_2 n$ and index states from zero, so $q_i\le 2^{L-i}$. The basic product bound using $2q_i$ at every step up to $\lfloor L\rfloor$ is $2^{L^2/2+O(L)}$, including the choice of termination time. A state accounts for at most $m_i/q_i+2$ periods. Hence if there are at least $n^\epsilon$ periods, some state $b$ has $m_b/q_b\ge 2^{\epsilon L/2}$. Let $a<b$ be the last step with $m_{a+1}\le q_a$ (the first step qualifies). Then $q_a\ge m_b\ge2^{\epsilon L/2}$ and $q_b\le q_a2^{-\epsilon L/2}$.

If $b-a\ge\epsilon L/4$, there are at least $\epsilon L/4-1$ divisor steps between them. The first $\lfloor\epsilon L/8\rfloor$ such steps have indices at most $L-\epsilon L/4$ since $q_a\ge 2^{\epsilon L/2}$ forces $a\le L-\epsilon L/2$. Each saves at least $\epsilon L/8$ bits over the basic factor $2\cdot 2^{L-i}$. Otherwise $q_b\le 2^{L-b-\epsilon L/4}$, and the same additional factor $2^{-\epsilon L/4}$ holds at all subsequent states. Since $q_b\ge1$, we have $b\le L-\epsilon L/4$. Consider just the first $\lfloor\epsilon L/8\rfloor$ slots starting at $b$. Each saves at least $\epsilon L/8$ bits even if the code stops early, since the basic factor in each slot is at least $2^{\epsilon L/8}$ and an absent step has one choice. We may fix $a,b$ and the code length in advance for these bounds, at polynomial cost in $L$. This proves (2) using $\log_2 B(n+1)=L^2/2+O(L\log L)$.

## 2. A small remainder in the binary recurrence

Set $K_0=1$. The decomposition in Rivals–Rahmann (8) gives, with equality after including the remainder,
$$
 K_n=\sum_{0\le s<n/2}K_s+E_n,\qquad E_n\ge0,                    \tag{3}
$$
where $E_n$ counts the sets of least period $p\le n/2$. Indeed for longest proper border $s<n/2$ take two copies of any word of length $s$ separated by a block of a fresh letter. There is no longer proper border: a putative period $d<n-s$ would move some letter of the first copy into the separating block, or for $s=0$ simply choose an unbordered word. Alphabet independence then gives the binary realization. Put $E_0=1$.

We prove simultaneously $K_n=O(B(n+1))$ and
$$
 E_n=O(n^{-\eta}B(n+1))                                         \tag{4}
$$
for some absolute $\eta>0$. We use the classical de Bruijn estimate, as reproduced in Rivals–Rahmann (11), in the forms
$$
 B(\lfloor cn\rfloor+1)/B(n+1)=n^{\log_2 c+o(1)}\quad(c>0\text{ fixed}),\qquad
 B(n+1)=\sum_{0\le s<n/2}B(s+1)+1.
$$
The second relation follows directly from $B(N)=\sum_{j=0}^{\lfloor N/2\rfloor}B(j)$ by separating the ones. Write $D_n=\max_{0\le s\le n}K_s/B(s+1)\ge1$.

For a set counted by $E_n$ let $s$ be the largest border length strictly below $p$, and $r=n\bmod p$. All borders of length at least $p$ are forced, since a period $d\le n-p$ must be a multiple of $p$ by Fine–Wilf. Hence the set is specified by $p,s$ and the period set of the border of length $s$. Also $r\le s$, and $r$ must equal $s$ or be one of its proper borders.

Take $c=49/100$. For $s\le n/8$ the crude count $n\sum_{s\le n/8}K_s$ gives at most $D_{\lfloor n/2\rfloor}B(n+1)n^{-1+o(1)}$. In the entire range $n/8<s\le cn$ use (2), say with $\epsilon=1/100$. For an ordinary border set there are at most $1+n^\epsilon$ choices of $r$, and at most eight choices of $p$ given $r$ since $p>s>n/8$ divides $n-r$. For exceptional sets the trivial factor $n$ is absorbed by (2). The bound in this range is therefore
$$
 D_{\lfloor n/2\rfloor}B(n+1)n^{1+\epsilon+\log_2 c+o(1)}.
$$

If $s>cn$, then $p>s$ and $n-p>s$, with both $s,n-p$ borders. Their difference $d=n-p-s<n/50$ is a positive period of the longer border, hence of the shorter border as well. A length $s$ border with least period $u\le d$ is itself specified by $u$, its largest border $v<u$, and that border's period set, by the same Fine–Wilf argument. Even giving $p,s,u,v$ each $n$ choices, the resulting bound is
$$
 n^4 D_{\lfloor n/2\rfloor} B(\lfloor n/50\rfloor+1).
$$
These bounds imply (4) with an extra factor $D_{\lfloor n/2\rfloor}$ and $\eta=1/100$. Equation (3) then gives
$$
 K_n/B(n+1)\le (1+O(n^{-\eta}))D_{\lfloor n/2\rfloor}.
$$
The $D_n$ are bounded by iterating over dyadic blocks since $\sum_{j\ge1}2^{-\eta j}<\infty$. This proves (4) and the bounded-factor assertion.

## 3. Random binary partitions and the relative asymptotic

For a uniform binary partition of $N=n+1$ denote by $Z_i$ the multiplicity of $2^i$, and put $U_j=\sum_{i\ge j}2^{i-j}Z_i$. Thus $U_0=N$. Given $U_j=u$, the upper partition after rescaling is uniform, and $U_{j+1}=v$ has probability $B(v)/B(u)$ for $0\le v\le\lfloor u/2\rfloor$. This holds even conditional on the lower multiplicities. Set $e(u)=E_{u-1}/B(u)$ for $u\ge1$, $e(0)=0$. Recursion (3) after division by $B(n+1)$ gives
$$
 K_n/B(N)=\mathbb E\sum_{j\ge0}e(U_j).
$$
Indeed the $v=0$ term of the recursive contribution is zero. Along any path, positive values of $U_j$ decrease by at least a factor two. Hence (4) bounds the total contribution from $U_j>A$ by $O(A^{-\eta})$ deterministically.

For $y>0$ define
$$
 P(y)=\prod_{i\ge0}(1-e^{-2^i y}),\qquad
 \Psi(v)=\sum_{j\in\mathbb Z} P(2^{j-v})\sum_{u\ge1}E_{u-1}e^{-2^{j-v}u}.             \tag{5}
$$
This series is the analogous expectation under independent geometric multiplicities at all integer levels $i\in\mathbb Z$, with mass $(1-\exp(-2^{i-v}))\exp(-2^{i-v}a)$ at $a\ge0$. Indeed $\Pr(U_j=u)=P(2^{j-v})B(u)\exp(-2^{j-v}u)$ and each $U_j$ is almost surely finite. The same deterministic truncation applies. For fixed $u$, the tails in $j$ converge uniformly on $0\le v\le1$ by $P(y)\le y$ for small $y$ and exponential decay for large $y$. Thus $\Psi$ is continuous, periodic by reindexing, and positive from the $u=1$ terms.

We justify passing to these geometric variables for the uniform partition. Put $L=\log_2 N$, $\rho=L/N$, $v=\log_2(1/\rho)$. Take independent geometric multiplicities on $i\ge0$ with parameters as in (5), and write $S=\sum 2^iZ_i$. Conditioning on $S=N$ gives the uniform partition. For $S_j=\sum_{0\le i<j}2^iZ_i$, we need the elementary local estimates
$$
 \Pr(S=N)\sim\frac{\rho}{\sqrt{2\pi L}},\qquad
 \Pr(S_j=N-2^ju)\sim\frac{\rho}{\sqrt{2\pi L}}                    \tag{6}
$$
uniformly for bounded integers $u\ge0$ and $|j-v|=O(1)$. Also $\sup_a\Pr(S_j=a)=O(\rho/\sqrt L)$ for $j\ge L/2$.

For either sum in (6), the mean multiplied by $\rho$ is $v+O(1)$ and the variance multiplied by $\rho^2$ is $v+O(1)$. Indeed for $x=\rho 2^i\le1$ the mean and variance of $x Z_i$ are $x/(e^x-1)=1+O(x)$ and $x^2e^x/(e^x-1)^2=1+O(x)$, and its third absolute centered moment is bounded. For $x>1$ all three quantities have summable tails of order $O(x^3e^{-x})$. Thus the centered sums scaled by $\rho/\sqrt L$ have characteristic functions converging pointwise to $\exp(-t^2/2)$ by Taylor expansion and independence. The requested lattice points are within $O(\log L)/\rho$ of the means.

Here are the Fourier bounds for lattice inversion. At frequency $w\in[-\pi,\pi]$ each factor has modulus
$$
 \left(1+\frac{4e^{-x}\sin^2(2^i w/2)}{(1-e^{-x})^2}\right)^{-1/2}.
$$
For $|w|\le\rho L$ the first $\lfloor L/2\rfloor$ factors together give at most $(1+c(w/\rho)^2)^{-\lfloor L/2\rfloor/2}$ with an absolute $c>0$, since $2^i|w|=o(1)$ there. On substituting $w=t\rho/\sqrt L$ this is dominated by $C/(1+t^2)$ by Bernoulli's inequality. For $\rho L\le|w|\le\pi/2$ just the first two factors give $O(\rho^2/w^2)$, with integral $O(\rho/L)$. For $\pi/2\le |w|\le\pi$ they give $O(\rho\min(1,\rho/(\pi-|w|)))$ with integral $O(\rho^2\log(1/\rho))$. Inversion and dominated convergence prove (6) and the uniform upper bound.

For fixed $u\ge1$ conditioning multiplies each geometric probability $\Pr(U_j=u)$ by
$$
 \frac{\Pr(S_j=N-2^j u)}{\Pr(S=N)}.
$$
This ratio tends to one uniformly for $|j-v|\le C$ for each fixed $C$, and is bounded for $j\ge L/2$. For $0\le j<L/2$ the crude bound $O(\sqrt L/\rho)$ suffices, as $P(\rho 2^j)\le 8(\rho 2^j)^3$ and $L^{1/2}\rho^2 2^{3L/2}=o(1)$. The terms with $j<0$ in (5) for fixed $u$ have total $O_u(\rho)$ as well. Hence for fixed $u$ the two sums of probabilities differ by $o(1)$, by the uniform tails in $j-v$ and then taking $C$ large. Truncate first at $u\le A$ and finally send $A$ to infinity. This proves (1).

## 4. Consequences for two words and for a uniform period set

Let $D(n)$ count all distinct correlation vectors for pairs of length-$n$ words. Then
$$
 D(n)\sim \frac{n}{\log_2 n} K_n.
$$
Indeed $D(n)=\sum_{a=0}^n K_a$ by [Rivals, Sweering and Wang, Lemma 22](https://arxiv.org/abs/2209.08926). With the same $S,N,\rho$ as above we have
$$
 \frac{B(N-d)}{B(N)}
 = e^{-\rho d}\frac{\Pr(S=N-d)}{\Pr(S=N)}.
$$
The Fourier bounds in (6) give an absolute upper bound on the probability ratio for all $0\le d\le n$, and convergence to one uniformly for $\rho d$ bounded. By continuity, periodicity and strict positivity of $\Psi$, the ratio $K_{n-d}/K_n$ is likewise $O(e^{-\rho d})$ throughout and asymptotic to $e^{-\rho d}$ for bounded $\rho d$. A Riemann sum gives the result.

The same estimate identifies the typical least period $p$ of a uniformly random period **set** of length $n$. Writing $h=\lfloor(n-1)/2\rfloor$, outside the exceptional event $p\le n/2$ of probability $O(n^{-\eta})$, the variable $n-p$ has distribution proportional to $K_s$ on $0\le s\le h$ by (3). Thus $(p-n/2)(\log_2 h)/h$ tends in law to an exponential variable of mean one.

Finally, if $W_n$ denotes the number of periods of that random set, then
$$
 W_n=\log_2 n-\log_2\log_2 n+O_{\Pr}(1).
$$
More precisely, set $v=\log_2(N/\log_2 N)$ and suppose the fractional part of $v$ tends to $w\in[0,1]$. Let $E_m(a)$ count remainder sets at size $m$ with $a$ periods, with $E_0(0)=1$. For each integer $b$ the limiting probability of $W_n-\lfloor v\rfloor=b$ equals
$$
 \frac1{\Psi(w)}\sum_{i\in\mathbb Z}\sum_{u\ge1}
 P(2^{i-w})\,e^{-2^{i-w}u}\,E_{u-1}(b-i).
$$
To verify this, mark each period by a formal variable in (3). Each ordinary recursion adds one period. Thus in the expectation in §3 the contribution at step $j$ and state $u>0$ to the coefficient for $b$ is $E_{u-1}(b+\lfloor v\rfloor-j)/B(u)$. Set $i=j-\lfloor v\rfloor$ and apply (6) with exactly the same tail bounds, since the marked counts at each coefficient are at most the unmarked ones. Summing the limiting probabilities over all $b$ gives one by (5), which also proves tightness by subsequences.

## Scope

The companion [Python check](check.py) enumerates binary words through length 18 up to complementation. It checks code injectivity, the border conditions, (3) and the uniform binary partition identity. All inputs to this argument predate 2024. The stronger estimate is a proposed refinement of a classical problem. Searches of the two comparison indexes, arXiv, Zenodo, DataCite, GitHub README metadata and OEIS A005434 through 12 December 2026 for the sequence, the number of period sets, autocorrelations and binary partitions located the cited sources and no comparable multiplicative upper bound. These checks do not establish priority. Some broader OpenAlex queries failed with rate limits.
