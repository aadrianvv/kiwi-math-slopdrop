# The sharp order of forced tripartite subgraphs in dense coprime graphs

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r271.md)

For $`A\subseteq[1,n]\cap\mathbb Z`$ join two distinct elements when they are coprime. Let $`t(n)`$ be the largest $`\ell`$ such that every $`A`$ with

```math
|A|>f(n,2)=\lfloor n/2\rfloor+\lfloor n/3\rfloor-\lfloor n/6\rfloor
```

contains $`K(1,\ell,\ell)`$ in this graph, not necessarily induced. The threshold counts the integers divisible by $`2`$ or $`3`$; those integers form a triangle-free example.

**Theorem.** With natural logarithms, $`L=\log\log n`$ and $`z_*=\Phi^{-1}(1/3)`$ for the standard normal cdf $`\Phi`$,

```math
\boxed{\displaystyle
t(n)\asymp \frac{n}{\sqrt L}\,2^{-L-z_*\sqrt L}.}
```

This gives the order up to absolute constant factors, not a limiting ratio.

## Prior work and what is new

Erdős asked for an estimate of the largest such $`\ell`$, as quoted on p. 228 of [G. N. Sárközy, *Complete tripartite subgraphs in the coprime graph of integers*, Discrete Math. 202 (1999), 227–238](https://web.cs.wpi.edu/~gsarkozy/Cikkek/12.pdf#page=2), [DOI](https://doi.org/10.1016/S0012-365X(98)00359-8). Sárközy proved the existence assertion with $`\ell\gg \log n/\log\log\log n`$ and reiterated the quantitative question on p. 229. This is the quantitative follow-up to the tripartite part of [Erdős problem 883](https://www.erdosproblems.com/883), **not** the odd-cycle question or the fixed-$`\ell`$ existence assertion.

The [2026 Lean development of the two registry questions](https://github.com/hamiltoneyeinc/erdos883-lean/blob/7309ba560c2096927bc793d872201b6924f1f811/Erdos883/Part2.lean) likewise states the second assertion for each fixed $`\ell`$, eventually in $`n`$. The result here estimates the optimal growing size. Part I supplies a two-term logarithmic law and the coupling needed for its stability. Part II uses that stability and a comparison of individual prime-factor levels to match the upper bound up to constants. Sections and equation numbers are local to each part unless specified.

## Part I. The two logarithmic terms

**Intermediate estimate.** Write $`L=\log\log n`$, let $`\Phi`$ be the standard normal distribution function, and put $`z_*=\Phi^{-1}(1/3)=-0.430727\ldots`$. Then

```math
\boxed{\displaystyle \log_2\frac{n}{t(n)}=L+z_*\sqrt L+o(\sqrt L).}
```

In particular $`t(n)=n/(\log n)^{\log 2+o(1)}`$. This specifies two terms of the logarithm, not a multiplicative asymptotic for $`t(n)`$ itself. All logs except $`\log_2`$ are natural.

The upper example removes the lowest third according to the number $`\omega(m)`$ of distinct prime factors. For the lower bound we pair small-prime divisibility types and trade their two cutoffs in $`\omega`$ against each other by biasing a random partition of the primes. The pairing must leave an available type for the singleton. A separate argument handles near-extremal sets with as few as one element prime to $`6`$.

### I.1. Counting tools

We use standard Mertens estimates for primes, the Chebyshev bound $`\sum_{p^j\le x}\log p\ll x`$, and the normal law for $`\omega`$ in the following elementary uniform form.

For any fixed finite list of primes, prescribe divisibility or nondivisibility at each. Let $`d`$ be the product of those prescribed to divide. Impose also nondivisibility by primes of any $`z\le n`$ coprime to $`d`$. In the resulting class of integers $`m\in[1,n]`$ the distribution function of $`(\omega(m)-L)/\sqrt L`$ tends to $`\Phi`$ at every fixed real argument, uniformly in $`z`$.

Indeed, with $`D`$ the squarefree product of all excluded primes, the class size is

```math
n w+O(2^{\omega(D)}),\qquad w=d^{-1}\varphi(D)/D\gg1/L .
```

Here $`D\ll n`$, $`2^{\omega(D)}=n^{o(1)}`$ uniformly, and $`\sum_{p\mid D}1/p=O(\log L)`$ by Mertens up to $`\log n`$ and the elementary bound for larger factors. The same count with additional divisibility by a squarefree $`q`$ coprime to $`dD`$ has main term $`nw/q`$ and the same error. Truncate the distinct-prime count to primes $`p\le y=n^{1/L^{1/4}}`$ not dividing $`dD`$. The discarded contribution is at most $`L^{1/4}+\omega(d)`$. For every fixed moment order $`r`$, the raw moments of this truncated count differ from those of a sum of independent Bernoulli variables of means $`1/p`$ by $`O_r(y^r n^{-1+o(1)})`$, by expansion. This error remains negligible after centering at $`L`$ and scaling. The independent sum has mean and variance $`L+O(\log L)`$; cumulants of every fixed positive order are $`O_r(L)`$ by addition of cumulants and the Bernoulli formula. Hence all centered, scaled moments tend to the standard normal ones. Moment determinacy and the truncation bound give the assertion, including uniformity by applying this proof to every sequence of admissible $`z`$.

For the upper bound we need a second estimate. If $`\mathcal P`$ is a set of primes up to $`n`$ such that $`\sum_{p\in\mathcal P}1/p\le L/2+O(1)`$, then

```math
\sum_{\substack{m\le n\\p\mid m\Rightarrow p\in\mathcal P}}2^{\omega(m)}\ll n. \qquad\text{(1)}
```

Write $`h(m)`$ for the summand with the support restriction included. The Euler product gives $`\sum_{m\le n} h(m)/m\le\prod_{p\in\mathcal P}(1+2/(p-1))\ll\log n`$. Using $`\log m=\sum_{p^j\mid m}\log p`$ and $`h(p^j d)\le2h(d)`$,

```math
\sum_{m\le n} h(m)\log m\le 2\sum_{d\le n}h(d)\sum_{p^j\le n/d}\log p\ll n\log n .
```

This takes care of $`m>\sqrt n`$, and the smaller terms contribute $`O(\sqrt n\log n)`$.

Fix $`\epsilon>0`$. Take all $`m\le n`$ with $`\omega(m)\ge L+(z_*-\epsilon)\sqrt L`$. By the normal law their number exceeds $`f(n,2)`$ for large $`n`$. The two large classes of any required tripartite graph have disjoint prime supports. By Mertens one support satisfies (1), so that

```math
t(n)\ll n\,2^{-L-(z_*-\epsilon)\sqrt L}. \qquad\text{(2)}
```

### I.2. Turning pairs into two classes

Suppose $`X,Y\subseteq\{2,\ldots,n\}`$ are disjoint, all their members coprime to a vertex $`v`$ outside $`X\cup Y`$, and

```math
\omega(x)\le L+s\sqrt L\quad(x\in X),\qquad
\omega(y)\le L+t\sqrt L\quad(y\in Y)
```

for bounded $`s,t`$. Suppose at least $`\delta n^2`$ pairs in $`X\times Y`$ are coprime. We claim the graph contains $`K(1,\ell,\ell)`$ with singleton $`v`$ and

```math
\ell\gg \delta n\, 2^{-L-(s+t)\sqrt L/2} \qquad\text{(3)}
```

up to integer rounding, with constants uniform for $`s,t`$ in a bounded interval.

Color primes independently red with probability $`\rho=1/2+(s-t)(\log 2)/(4\sqrt L)`$ and blue otherwise. For large $`n`$ both probabilities are at least $`1/3`$. Form

```math
U=\sum_{x\in X}\rho^{-\omega(x)}1_{\text{all factors red}},\qquad
V=\sum_{y\in Y}(1-\rho)^{-\omega(y)}1_{\text{all factors blue}} ,
```

where factors here mean distinct prime factors. Then $`\mathbb E(UV)`$ is exactly the number of coprime pairs. Put $`B=\max_{\rm colorings}\min(U,V)`$. Then $`UV\le B(U+V)`$ and $`\mathbb E(U+V)\le2n`$, so $`B\ge\delta n/2`$. At this coloring the two monochromatic subsets are mutually coprime and their sizes are at least $`B\rho^{L+s\sqrt L}`$ and $`B(1-\rho)^{L+t\sqrt L}`$. Both powers equal $`2^{-L-(s+t)\sqrt L/2}\exp(O(1))`$ by Taylor expansion. This proves (3).

### I.3. Few elements prime to 6

Write $`s_0=|\{a\in A:(a,6)=1\}|`$, so $`s_0\ge1`$. The number of missing integers divisible by $`2`$ or $`3`$ is less than $`s_0`$. We first treat $`s_0\le c_0 n`$ for a sufficiently small absolute constant $`c_0>0`$.

Among the $`s_0`$ exceptions choose $`v`$ maximizing $`\lambda=\varphi(v)/v`$. We have

```math
\lambda\gg 1/L,\qquad \lambda\gg (s_0/n)^{1/4}.
```

The first estimate is the Mertens bound used in Section 1. For the second,

```math
\sum_{m\le n}(m/\varphi(m))^4
\le n\prod_p\left(1+\frac{(1-1/p)^{-4}-1}{p}\right)\ll n,
```

by expanding the nonnegative factors.

Fix a large constant $`W\ge5`$. Consider two classes: integers divisible by $`2`$ but not $`3`$, and integers divisible by $`3`$ but not $`2`$. In each require coprimality to $`v`$ and exclude all primes $`5\le p\le W`$. By Section 1 and Mertens, in each class at least $`c n\lambda/\log W`$ integers have $`\omega\le L+z_*\sqrt L`$ for sufficiently large $`n`$ depending on $`W`$, with $`c>0`$ absolute. By first fixing $`W`$ and then taking $`c_0`$ small enough, fewer than half this many can be missing from $`A`$. Call the remaining sets $`X,Y`$.

Pairs not coprime must share a prime $`p>W`$ not dividing $`v`$. The number of multiples of $`p`$ up to $`n`$ coprime to $`v`$ is at most $`n\lambda/p+2^{\omega(v)}`$. Hence the number of such pairs is

```math
\ll (n\lambda)^2/W+n^{1+o(1)} .
```

Taking $`W`$ sufficiently large initially, this leaves $`\gg n^2\lambda^2`$ coprime pairs. Equation (3) gives $`\ell\gg n L^{-2}2^{-L-z_*\sqrt L}`$, as required. This argument does not assume a constant fraction of all possible pairs when the only exceptional vertex is divisible by many small primes.

### I.4. A coupling of divisibility types

Fix a finite initial list of odd primes containing $`3`$. A type consists of a parity and a subset of this list, indicating divisibility precisely at its members. Give either parity weight $`1/2`$ and include each odd prime independently with probability $`1/p`$. These are the natural densities of the types.

Mark some types absent. The others are called present. Give every type a cost $`c_\xi\in[0,1]`$, with absent types of cost $`1`$. For any fixed $`\beta>0`$ suppose

```math
\Pr(\text{present}\mid \text{odd and not divisible by }3)\ge\beta .
```

Call an even type $`e`$ and odd type $`o`$ viable if both are present, their prime supports are disjoint, and there is a present odd type whose support is disjoint from both. The third type is allowed to be the same as $`o`$ if the latter has empty support.

**Coupling lemma.** Given $`\beta>0`$ and $`\tau>0`$, there is $`\gamma>0`$, independent of the length of the list, such that if the average cost is at most $`1/3+\gamma`$, some viable pair has $`c_e+c_o\le 2/3+\tau`$.

To prove this, draw $`e,o`$ together by putting each odd prime $`p`$ independently in the first support, the second, or neither with probabilities $`1/p,1/p,1-2/p`$. Their marginals are the conditional type distributions at the respective parities. Write $`R`$ for the set of unused odd primes and $`\mu_e,\mu_o`$ for the absence probabilities under the two marginals. Let $`D`$ be the family of sets $`S`$ such that **every** subset of $`S`$ gives an absent odd type. This is downward closed. If both types drawn are present but not viable then $`R\in D`$ and the odd support is not in $`D`$.

Set $`a=\Pr(o\in D\mid 3\notin o)`$ and $`b=\Pr(o\in D\mid 3\in o)`$, identifying $`o`$ with its support. Then $`0\le b\le a\le1-\beta`$ and $`(2a+b)/3\le\mu_o`$. On primes $`p\ge5`$ the law of $`R`$ stochastically contains the union of four independent ordinary supports, since

```math
1-2/p\ge 1-(1-1/p)^4
```

(the inequality holds at $`5`$ and persists thereafter). Therefore the probabilities of membership of $`R`$ in $`D`$ conditional on $`3\notin R`$ and $`3\in R`$ are at most $`a^4,b^4`$ respectively: membership of the union in a decreasing family implies membership of all four sets. Splitting according to whether $`3`$ is in the odd support, the even support, or neither, the probability $`q`$ of drawing two present but nonviable types satisfies

```math
3q\le a^4+\min(a^4,1-a)+\min(b^4,1-a).
```

For $`0<x<1`$,

```math
x^4+\min(x^4,1-x)<x,\qquad \min(x^4,1-x)<x/2 .
```

For instance, on $`x\le3/4`$ use $`x^3<1/2`$; on $`x\ge3/4`$ use $`1-x<x/2`$ and $`x^4+1-x<x`$ for $`x<1`$, the last following by strict convexity from the two endpoints. The ratios to the right sides extend continuously at zero with value zero. By compactness on $`[0,1-\beta]`$ there is $`d=d(\beta)>0`$ with

```math
q\le (1-d)(a+b/2)/3\le (1-d)\mu_o/2 .
```

Write $`v_0`$ for the probability of viability. If all viable pairs had cost sum greater than $`2/3+\tau`$, then

```math
\begin{aligned}
\mathbb E(c_e+c_o)
&\ge\mu_e+\mu_o+(2/3+\tau)v_0\\
&\ge 2/3+\mu_e/3+d\mu_o/3+\tau v_0,
\end{aligned}
```

using $`v_0\ge1-\mu_e-\mu_o-q`$. When $`\mu_e+\mu_o<1/3`$, we have $`v_0\ge1/2`$; otherwise the two absence terms give a positive constant. The expectation is twice the average cost. Taking $`\gamma`$ small proves the lemma.

### I.5. Many elements prime to 6

Suppose now that $`s_0\ge c_0 n`$. Fix $`0<\epsilon<-z_*`$. Choose $`\tau>0`$ with $`2/3+\tau<2\Phi(z_*+\epsilon)`$ and take $`\gamma`$ from the coupling lemma with $`\beta=c_0`$. Choose a small $`\eta>0`$ and a large $`B>0`$ so that $`\eta+\Phi(-B)<\gamma/4`$, $`\eta+1-\Phi(B)<\gamma/4`$, and $`\eta+1-\Phi(B)<c_0/2`$. Choose a finite mesh from $`-B`$ to $`B`$ such that consecutive normal probabilities differ by less than $`\gamma/4`$.

Take as types the primes through a large fixed $`W`$, to be specified in terms of $`\eta`$, including $`2`$ through parity. For each type $`\xi`$ of density $`w_\xi`$, let $`z_\xi`$ be the first mesh point such that

```math
|\{m\in A\setminus\{1\}:m\text{ has type }\xi,\quad
\omega(m)\le L+z_\xi\sqrt L\}|\ge\eta n w_\xi .
```

If no point exists mark the type absent, of cost one. Otherwise mark it present of cost $`c_\xi=\Phi(z_\xi)`$.

The normal law of Section 1 applies within each fixed type. In a present type the fraction missing from $`A\setminus\{1\}`$, measured relative to $`n w_\xi`$, is at least $`c_\xi-\gamma/4-\eta-o(1)`$ if there is a preceding mesh point; at the first point use the trivial lower bound zero. For an absent type the missing fraction is at least $`\Phi(B)-\eta-o(1)`$. Since $`|A|>f(n,2)=2n/3+O(1)`$, the average cost is at most $`1/3+\gamma`$ for large $`n`$. An absent type supplies at most $`(\eta+1-\Phi(B)+o(1))n w_\xi`$ members of $`A\setminus\{1\}`$. As $`s_0\ge c_0 n`$, the present types prime to $`6`$ have total weight at least $`c_0/2`$, and the required conditional probability is at least $`c_0`$.

Obtain a viable pair $`e,o`$ with

```math
\Phi(z_e)+\Phi(z_o)\le 2/3+\tau<2\Phi(z_*+\epsilon)<1 .
```

Then $`z_e+z_o<0`$, and $`(z_e+z_o)/2\le z_*+\epsilon`$. Indeed, at fixed negative midpoint $`m`$, $`\Phi(m-u)+\Phi(m+u)`$ is nondecreasing for $`u\ge0`$, by comparing the normal densities at $`m-u`$ and $`m+u`$.

Take the two qualifying sets of integers of types $`e,o`$ and a third such set of the compatible present odd type from the lemma. Each has at least $`\eta n w_\xi`$ members. No prime through $`W`$ divides members of two different slots. For any prime $`p>W`$ the number of multiples of $`p`$ of type $`\xi`$ in $`[1,n]`$ is $`nw_\xi/p+O_W(1)`$ by inclusion-exclusion. Thus for any two slots the number of pairs sharing a prime is at most

```math
n^2 w_\xi w_{\xi'}\sum_{p>W}p^{-2}+O_W(n\log n).
```

Choose $`W`$ so large that $`3\sum_{p>W}p^{-2}<\eta^2/2`$, and then take $`n`$ sufficiently large. A fixed positive fraction of the triples are pairwise coprime. This also handles two slots having the same empty odd support, since equality of entries greater than one is ruled out by coprimality.

Consequently some $`v`$ in the third set lies in $`\gg_{\epsilon,c_0} n^2`$ such triples. Restrict the other two sets to its coprime neighbors and apply (3), obtaining

```math
\ell\gg_{\epsilon,c_0} n\,2^{-L-(z_*+\epsilon)\sqrt L}.
```

Together with Section 3, (2), and arbitrariness of $`\epsilon`$, this proves the intermediate estimate.

## Part II. Sharp order up to constants

**Theorem, restated.** With natural logarithms, $`L=\log\log n`$ and $`z_*=\Phi^{-1}(1/3)`$ for the standard normal cdf $`\Phi`$,

```math
\boxed{\displaystyle
t(n)\asymp \frac{n}{\sqrt L}\,2^{-L-z_*\sqrt L}.}
```

This gives the order up to absolute constant factors, not a limiting ratio. Put

```math
k=\lfloor L+z_*\sqrt L\rfloor,\qquad T=n\,2^{-k}/\sqrt L.
```

The main issue is at the scale of a single value of $`\omega`$, the number of distinct prime factors. A set close to the high-$`\omega`$ threshold might admit small fractions of many lower layers. We charge these fractions to forced deletions in the opposite upper layers, using the extra room from matching a displacement $`-r`$ with $`+\lceil r/2\rceil`$ rather than $`+r`$.

### II.1. Normal approximation and the upper bound

We use [A. Rényi and P. Turán, *On a theorem of Erdős–Kac*, Acta Arith. 4 (1958), 71–84, (4) and its extension to distinct prime factors on pp. 72–73](https://static.renyi.hu/renyi_cikkek/1957_on_a_theorem_of_erdos_kac.pdf#page=2):

```math
\frac1n|\{m\le n:\omega(m)\le j\}|
=\Phi((j-L)/\sqrt L)+O(L^{-1/2}). \qquad\text{(1)}
```

The estimate is uniform in $`j`$. For any fixed list of primes through $`W`$, let a type $`\xi`$ prescribe the exact support of $`m`$ on this list, and let $`w_\xi`$ be its natural density, the product of $`1/p`$ for prescribed divisors and $`1-1/p`$ for prescribed nondivisors. Then

```math
F_\xi(j):=\frac{|\{m\le n:\text{type }\xi,\ \omega(m)\le j\}|}{n w_\xi}
=\Phi((j-L)/\sqrt L)+O_W(L^{-1/2}). \qquad\text{(2)}
```

Indeed, for each fixed squarefree $`d`$ supported on the list, the count among multiples $`dm`$ is sandwiched by those up to $`n/d`$ at cutoffs $`j-\omega(d)`$ and $`j`$, since $`\omega(m)\le\omega(dm)\le\omega(m)+\omega(d)`$. Apply (1) and inclusion-exclusion. The $`O_W`$ in (2) also applies uniformly when $`j`$ is moved by an arbitrary fixed integer.

Choose a sufficiently large fixed $`C`$. By (1), $`A=\{m\le n:\omega(m)\ge k-C\}`$ exceeds the size threshold for large $`n`$. As in I.1, one of the two large parts of any $`K(1,\ell,\ell)`$ is supported on some prime set $`\mathcal P`$ with $`\sum_{p\in\mathcal P}1/p\le L/2+O(1)`$. Write $`g(m)=2^{\omega(m)}`$ for integers supported on $`\mathcal P`$ and zero otherwise. For any $`j\ge0`$,

```math
\sum_{\substack{d\le n\\\omega(d)=j}}\frac{g(d)}d
\le \frac{1}{j!}\left(\sum_{p\in\mathcal P}\frac{2}{p-1}\right)^j
\ll \frac{\log n}{\sqrt L}.
```

The last inequality follows by maximizing $`(L+O(1))^j/j!`$ using Stirling. Expand $`\log m=\sum_{p^a\mid m}\log p`$ as in I.1. On writing $`m=p^a d`$, only levels $`j,j-1`$ of $`d`$ can occur when $`\omega(m)=j`$. By Chebyshev and $`g(p^a d)\le2g(d)`$ this gives

```math
\sum_{\substack{m\le n\\\omega(m)=j}}g(m)\log m\ll n\log n/\sqrt L .
```

For $`m>\sqrt n`$ divide by $`\tfrac12\log n`$; for smaller $`m`$ use the reciprocal estimate directly. Thus the number of members of this part is $`\ll(n/\sqrt L)\sum_{j\ge k-C}2^{-j}\ll T`$.

### II.2. Stability at the logarithmic scale

Suppose, to obtain a contradiction, that along a sequence $`n\to\infty`$ there are admissible sets $`A`$ for which the largest $`\ell`$ is $`o(T)`$. We claim that

```math
|A\mathbin{\triangle}\{m\le n:\omega(m)>k\}|=o(n). \qquad\text{(3)}
```

First, $`A`$ has at least $`c_0 n`$ elements coprime to $`6`$, for some fixed $`c_0>0`$. Otherwise the proof of I.3, using the fixed cutoff $`z_*-1`$ in place of $`z_*`$ and shrinking $`c_0`$ accordingly, gives $`\ell\gg nL^{-2}2^{-L-(z_*-1)\sqrt L}`$, which exceeds $`T`$ for large $`n`$.

Apply the mesh construction of I.5 with a small error parameter $`\eta>0`$. Precisely, choose fixed endpoints $`\pm B`$ bracketing $`z_*`$ with both normal tails below $`\eta`$, and a fixed mesh of step at most $`\eta`$ whose consecutive cdf values differ by at most $`\eta`$. At each type $`\xi`$ the first cutoff $`z_\xi`$ containing at least $`\eta n w_\xi`$ elements of $`A\setminus\{1\}`$ has cost $`\Phi(z_\xi)`$; absent types have cost $`1`$. As in I.5 choose the prime cutoff sufficiently large depending on $`\eta`$ so that every viable pair and its third type have $`\gg_{\eta}n^3`$ pairwise coprime qualifying triples. The average cost is at most $`1/3+O(\eta)+o(1)`$ with an absolute constant, and the conditional presence probability for odd types missing $`3`$ is at least $`c_0`$ when $`\eta`$ is small enough.

In the coupling of I.4 every viable pair must have $`z_e+z_o\ge2z_*`$ for all sufficiently large $`n`$: any fixed strictly smaller sum would contradict $`\ell=o(T)`$ by I.2, and the mesh is finite. Thus every viable pair has cost sum at least $`2/3`$, by the normal density comparison in I.5. For every fixed $`u>0`$ the sum even exceeds $`2/3`$ by a constant depending only on $`u`$ if either cutoff is below $`z_*-u`$. Indeed the other cutoff is at least its reflection about $`z_*`$, and $`\Phi(z_*-a)+\Phi(z_*+a)`$ is strictly increasing for $`a>0`$.

By the last estimate in I.4, with $`\tau=0`$ and its fixed $`d(c_0)>0`$, the total absence probability is $`O_{c_0}(\eta)+o(1)`$, as is the probability of nonviability. The same estimate, adding the last positive cost excess on the indicated viable pairs, bounds their probability by $`O_{u,c_0}(\eta)+o(1)`$. Consequently, except for type mass $`O_{u,c_0}(\eta)+o(1)`$, the portion of $`A`$ below the cutoff $`z_*-2u`$ in each type is at most $`\eta n w_\xi+1`$ when $`\eta<u`$. Letting $`n\to\infty`$ and then $`\eta\to0`$, this portion is $`o(n)`$ in total for every fixed $`u>0`$. Now let $`u\downarrow0`$ and use (1). We get $`o(n)`$ elements at $`\omega\le k`$, and the size assumption and (1) give (3).

### II.3. Local bin estimates

In the rest of the proof we use a **new** fixed prime cutoff $`W\ge 20`$, independent of the meshes above. Write

```math
V_{\xi,j}=\{m\le n:\text{type }\xi,\ \omega(m)=j\},\quad
M_{\xi,j}=|V_{\xi,j}|,\quad
\lambda(m)=\varphi(m)/m,\quad
\lambda_W(m)=\prod_{\substack{p\mid m\\p>W}}(1-1/p).
```

Set $`\pi_j=e^{-L} L^j/j!`$ and $`R=\lceil 5\sqrt{L\log L}\rceil`$. Uniformly for $`|j-L|\le 2R`$, the following bounds hold with **absolute** comparison constants for all sufficiently large $`n`$ depending on $`W`$:

```math
\begin{aligned}
M_{\xi,j}&\asymp n w_\xi\pi_j,\qquad
\sum_{m\in V_{\xi,j}}\lambda_W(m)^{-4}\ll M_{\xi,j},\\
|\{m\in V_{\xi,j}:(m,b)=1\}|&\gg\lambda_W(b)M_{\xi,j} . \qquad\text{(4)}
\end{aligned}
```

In the last line $`b\le n^2`$ is any positive integer sharing no prescribed prime divisor of $`\xi`$ through $`W`$. Also

```math
\pi_j\asymp L^{-1/2}\exp(-(j-L)^2/(2L)) \qquad\text{(5)}
```

in this range by Stirling, since $`R^3/L^2=o(1)`$.

For details, write $`m=u d`$ where $`u`$ is supported on exactly the prescribed small primes of $`\xi`$ and $`d`$ on primes above $`W`$. If the number of prescribed divisors among these primes is $`s`$, then $`\omega(d)=j-s=:h`$. Put $`X=n/u`$, $`H_W=\sum_{p\le W}1/p`$, and $`P_W=\prod_{p\le W}(1-1/p)`$. We have

```math
\sum_u 1/u=w_\xi/P_W,\qquad P_W\asymp e^{-H_W}
```

with an absolute constant; the sum is over all possible small parts. We can restrict to $`u\le \sqrt n`$, since $`\sum_{u>\sqrt n}1/u\ll_W n^{-1/4}`$ by taking out $`u^{-1/2}`$, and $`\lambda_W(d)^{-4}\ll L^4`$.

For the upper bounds use $`g(d)=\lambda_W(d)^{-4}`$ on the allowed large-prime support, zero elsewhere. The same calculation as in Section 1 gives

```math
\sum_{\substack{d\le X\\\omega(d)=h}}g(d)
\ll \frac X{\log X}\left(\frac{S^h}{h!}+\frac{S^{h-1}}{(h-1)!}\right),
\qquad S=\sum_{W<p\le n}\frac{(1-1/p)^{-4}}{p-1}=L-H_W+O(1).
```

In fact $`g(p^a d)\le16g(d)`$, the reciprocal sums are bounded by the exponential coefficients displayed, and the contribution from $`d\le\sqrt X`$ is bounded using just the reciprocal sum. For fixed $`W`$, both coefficients are $`\ll e^{-H_W}L^j/j!`$, with absolute constants once $`n`$ is sufficiently large, by $`h=j-O_W(1)`$ and $`j/L=1+O(R/L)`$. Summing over $`u`$ proves the upper estimates.

For the lower bound with the extra restriction $`(d,b)=1`$, form $`d=vp`$ with $`v\le n^{1/8}`$ the product of $`h-1`$ distinct primes $`W<q\le n^{1/100}`$ not dividing $`b`$, and $`p`$ a prime in $`(X/(2v),X/v]`$ not dividing $`b`$. There are $`\gg X/(v\log n)`$ such primes by the prime number theorem, since $`X\ge\sqrt n`$ and $`\omega(b)=O(\log n)`$. The large prime is unique. Put

```math
H_b'=\sum_{\substack{q\mid b\\q>W}}1/q\ll \log L,\qquad
S_b=\sum_{\substack{W<q\le n^{1/100}\\q\nmid b\\ q\ {\rm prime}}}1/q
=L-H_W-H_b'+O(1),
```

where $`q`$ in $`H_b'`$ also ranges over primes. The bound on $`H_b'`$ follows by splitting at $`\log n`$. Sample $`h-1`$ primes independently from the latter sum with probabilities $`1/(qS_b)`$. The chance of repetition is at most $`\binom{h-1}{2}S_b^{-2}\sum_{q>W} q^{-2}<1/4`$ for large $`n`$. The expected logarithm of their product is at most $`(1+o(1))(\log n)/100`$ by Mertens, so its chance of exceeding $`(\log n)/8`$ is less than $`1/4`$. Thus

```math
\sum_v\frac1v\gg \frac{S_b^{h-1}}{(h-1)!}
\asymp e^{-H_W-H_b'}\frac{L^j}{j!}.
```

For the comparison, $`(H_W+H_b'+1)R/L=o(1)`$ uniformly in $`b`$, and $`(H_W+H_b'+1)^2/L=o(1)`$, justifying expansion of the logarithm with absolute comparison constants. Since $`e^{-H_b'}\asymp\lambda_W(b)`$, summation over $`u\le\sqrt n`$ proves the last line of (4); taking $`b=1`$ gives the first lower bound.

One consequence used below is that for two types with disjoint prime supports through $`W`$, the proportion of noncoprime pairs in $`V_{\xi,j}\times V_{\nu,l}`$ is

```math
O(1/W)+o(1) \qquad\text{(6)}
```

with absolute implied constant, for $`|j-L|,|l-L|\le 3R/2`$. Indeed multiples of $`p>W`$ in the first bin number $`\ll M_{\xi,j}/p`$ if $`p\le n^{1/4}`$: on dividing by $`p`$ the type is unchanged and the level is $`j`$ or $`j-1`$. Use (4) at $`n/p`$, for which $`\log\log(n/p)=L+O(1)`$ and the Poisson masses are comparable. The same applies to the second bin. Sum $`O(p^{-2})`$; larger primes cost $`O(n^{7/4})`$ pairs in total, negligible by (4)–(5).

### II.4. A witness and two balanced classes

Define the error parameter and cleaned set

```math
\rho=L^{-1/2}+\frac1n|\{m\le n:\omega(m)>k,\ m\notin A\}|=o(1),\qquad
A'=\{m\in A:m>1,\ \lambda(m)\ge \rho^{1/4}\}.
```

As in I.3, the mean of $`\lambda(m)^{-16}`$ is bounded by the convergent product $`\prod_p(1+((1-1/p)^{-16}-1)/p)`$. Therefore $`|A\setminus A'|\ll n\rho^4`$.

For any coprime $`x,y\in A'`$, there are $`\gg n\lambda(x)\lambda(y)`$ integers $`v\in A`$ with $`\omega(v)>k`$ coprime to both. Indeed the uniform normal estimate I.1 with the exclusion $`xy\le n^2`$ gives $`(2/3+o(1))n\lambda(x)\lambda(y)`$ before requiring $`v\in A`$. That estimate applies unchanged up to $`n^2`$: $`2^{\omega(xy)}=n^{o(1)}`$ and the reciprocal sum of prime divisors is still $`O(\log L)`$. The number lost is at most $`\rho n=o(n\rho^{1/2})`$, and $`\lambda(x)\lambda(y)\ge\rho^{1/2}`$.

We record the coloring estimate in a form for individual bins. Suppose disjoint sets $`X,Y\subseteq A'`$ lie respectively in levels $`j,l`$ with $`|j-L|,|l-L|\le 3R/2`$. Suppose a fixed singleton $`v\in A`$ has at least $`Q`$ coprime pairs $`(x,y)\in X\times Y`$ with both entries coprime to $`v`$ and different from $`v`$. Then the largest possible $`\ell`$ is at least

```math
\frac{Q}{|X|+|Y|}
\,2^{-(j+l)/2}
\exp\left(-C_1\frac{(j-L)^2+(l-L)^2}{L}\right) . \qquad\text{(7)}
```

In the inverse-probability coloring of I.2, restrict to neighbors of $`v`$ and use red probability $`1/2+(\log 2)(j-l)/(4L)`$. The expected weighted product is at least $`Q`$ and the expected sum is at most $`|X|+|Y|`$, so some coloring has both weighted counts at least their displayed quotient. Taylor expansion of the two log probabilities proves (7) for an absolute $`C_1`$.

### II.5. The first substantial level of each type

Fix a small absolute $`\delta>0`$ (further specified in Section 6), and then take $`W`$ sufficiently large in terms of $`\delta`$ for (6) to be at most $`\delta^2/10`$. With $`a_0=|z_*|/10`$, define the pivot $`p_\xi`$ to be the first integer $`j`$ in

```math
[k-R,\ k+a_0\sqrt L]
```

for which $`|A'\cap V_{\xi,j}|\ge\delta M_{\xi,j}`$. For every type this exists by (2), (3) and the negligible cleaning loss, since the portion in $`k<j\le k+a_0\sqrt L`$ has fixed positive mass in the type and almost all of it belongs to $`A'`$.

Let $`e,o`$ be any even and odd types with disjoint prime supports. Their pivot bins $`j=p_e,l=p_o`$ have $`\gg_\delta M_{e,j}M_{o,l}`$ coprime pairs from $`A'`$ by (6). We may in addition insist on $`\lambda_W(x),\lambda_W(y)\gg_\delta 1`$ for these pairs, removing at most a small fraction by (4). Since $`\lambda(m)\ge P_W\lambda_W(m)`$, Section 4 supplies $`\gg_{\delta,W}n`$ witnesses per pair. Averaging over the singleton and applying (7) with the full $`A'`$ portions of the two bins gives

```math
\ell\gg_{\delta,W}\frac n{\sqrt L}\,2^{-(j+l)/2}
\exp\left(-C_2\frac{(j-L)^2+(l-L)^2}{L}\right), \qquad\text{(8)}
```

using (4)–(5). Here and below a lower bound for $`\ell`$ means one for the maximum guaranteed in this particular $`A`$.

Every type has a disjoint type of opposite parity, using no odd primes. If a pivot were below $`k-2a_0\sqrt L`$, using that opposite type in (8) would give a gain $`2^{a_0\sqrt L/2}`$ over $`T`$ up to a power of $`L`$, impossible. Thus all pivots are in $`[k-2a_0\sqrt L,k+a_0\sqrt L]`$. The exponential in (8) is now bounded below by a positive constant. For every fixed positive integer $`K`$, since $`\ell=o(T)`$ we must have

```math
p_e+p_o>2(k+K)
```

for every disjoint pair and all sufficiently large $`n`$. Choose integer cutoffs $`b_e\le p_e`$, $`b_o\le p_o`$ with

```math
b_e=k+K+a,\qquad b_o=k+K-a,\qquad |a|\le3a_0\sqrt L. \qquad\text{(9)}
```

For example choose $`b_e`$ the projection of $`k+K`$ onto $`[2(k+K)-p_o,p_e]`$. These cutoffs may depend on the pair, which will cause no problem when averaging.

### II.6. Charging rare lower layers

For a fixed disjoint pair as in (9) use indices $`\xi,\nu`$ for its two types, in either order. Define

```math
B_\xi=\frac{|\{m\in A':\text{type }\xi,\ \omega(m)\le b_\xi\}|}{n w_\xi},\qquad
D_\xi=\frac{|\{m\notin A':m\le n,\ \text{type }\xi,\ \omega(m)> b_\xi\}|}{n w_\xi}.
```

We will prove

```math
B_\xi\le \tfrac14D_\nu+O_W(L^{-1/2}) . \qquad\text{(10)}
```

In this and subsequent bounds the constants are independent of $`K`$, although the threshold on $`n`$ may depend on it. We may always use $`|b_\xi-L|,|b_\nu-L|\le 2\sqrt L`$.

Fix an integer $`r\ge1`$ such that $`j=b_\xi-r\ge k-R`$, and put $`l=b_\nu+\lceil r/2\rceil`$. Both indices are within $`3R/2`$ of $`L`$ for large $`n`$. Write

```math
\alpha=\frac{|A'\cap V_{\xi,j}|}{M_{\xi,j}}<\delta,\qquad
\beta=\frac{|V_{\nu,l}\setminus A'|}{M_{\nu,l}} .
```

The strict upper bound on $`\alpha`$ follows from the definition of the pivot. We claim that for a small absolute $`c>0`$ and $`b_0=(\log 2)/20`$,

```math
\alpha< e^{-b_0 r}\qquad\text{or}\qquad
\beta\ge c\alpha^{1/4}. \qquad\text{(11)}
```

To see this suppose both fail. By the moment estimate in (4), at least half the $`\alpha M_{\xi,j}`$ qualifying $`x`$ have $`\lambda_W(x)\ge c_1\alpha^{1/4}`$ for some absolute $`c_1>0`$. Each has $`\gg \alpha^{1/4}M_{\nu,l}`$ coprime partners in the full opposite bin by (4). Deleting the missing $`\beta M_{\nu,l}`$ and all partners with $`\lambda_W(y)<c_2\alpha^{1/4}`$ still leaves $`\gg\alpha^{1/4}M_{\nu,l}`$ partners, taking $`c,c_2`$ small absolute constants: the latter deletion costs $`O(c_2^4\alpha M_{\nu,l})`$ by (4). The choices of these constants use only the absolute constants in (4), not $`W`$.

Each of the resulting coprime pairs has $`\gg_W n\alpha^{1/2}`$ witnesses by Section 4. Some singleton therefore works for $`\gg_W\alpha^{7/4}M_{\xi,j}M_{\nu,l}`$ pairs. As in (8) we deduce

```math
\ell\gg_W T\,2^{-K}\alpha^{7/4} 2^{r/4}
\exp(-C_3(1+r^2/L)).
```

The factor $`2^{r/4}`$ uses $`r-\lceil r/2\rceil\ge(r-1)/2`$; a bounded rounding loss is absorbed in the constant. Since $`\alpha\ge e^{-b_0r}`$ and $`r\le R+O(\sqrt L)=o(L)`$, the right side is bounded below by a positive constant times $`T`$ for fixed $`W,K`$. This contradicts the assumed sequence, uniformly in $`r`$, proving (11).

Now (4) and (5) give

```math
M_{\xi,j}/w_\xi\le C_4 M_{\nu,l}/w_\nu
```

with an absolute constant: the lower level has displacement $`-r+O(\sqrt L)`$ from $`L`$ and the upper one has $`r/2+O(\sqrt L)`$, so $`(l-L)^2-(j-L)^2\le O(L)`$ with absolute constant. Choose $`\delta`$ small enough at the start of Section 5 that $`C_4\delta^{3/4}\le c/8`$. Thus in the second case of (11) the lower contribution $`\alpha M_{\xi,j}/(nw_\xi)`$ is at most one eighth of the opposite upper deletion $`\beta M_{\nu,l}/(nw_\nu)`$. Each upper level is used at most twice. In the first case the total over $`r`$ costs $`O(L^{-1/2})`$ by (4)–(5) and geometric summation. The single bin $`j=b_\xi`$ costs $`O(L^{-1/2})`$ as well, and levels below $`k-R`$ cost $`O_W(L^{-1/2})`$ by (2) and the Gaussian tail. This proves (10).

### II.7. Averaging the cutoffs

Use the distribution of disjoint even and odd type pairs in I.4 (put each odd prime through $`W`$ independently in the first support, second support or neither with probabilities $`1/p,1/p,1-2/p`$). There is no longer a viability restriction, because (3) and Section 4 supply the witnesses. The marginals are the natural type weights conditional on each parity.

Write $`d_\xi`$ for the number of missing elements of $`A'`$ of type $`\xi`$ divided by $`nw_\xi`$, independent of the chosen pair. For each pair, $`d_\xi=F_\xi(b_\xi)-B_\xi+D_\xi`$. Adding (10) in the two directions yields

```math
d_e+d_o\ \ge\
 F_e(b_e)+F_o(b_o)+\tfrac34(D_e+D_o)-O_W(L^{-1/2}). \qquad\text{(12)}
```

The arguments of $`\Phi`$ in (2) for the two cutoffs lie in a fixed compact subinterval of $`(-\infty,0)`$ by (9) and the choice of $`a_0`$. On this interval $`\Phi''`$ has a positive minimum and $`\Phi'`$ is bounded below by a positive constant. Consequently

```math
F_e(b_e)+F_o(b_o)\ge
\frac23+c_3 K L^{-1/2}+c_3 a^2/L-O_W(L^{-1/2})
```

for some absolute $`c_3>0`$, using $`k=L+z_*\sqrt L+O(1)`$. The average of $`d_e+d_o`$ is $`2(1-|A'|/n)\le 2/3+O(\rho^4+1/n)`$. Hence

```math
c_3 K L^{-1/2}+c_3\mathbb E(a^2/L)+\tfrac34\mathbb E(D_e+D_o)
\le O_W(L^{-1/2})+O(\rho^4). \qquad\text{(13)}
```

First take $`K=1`$. The upper-level deletion fraction defining $`\rho`$ is bounded by the corresponding fraction for $`A'`$. In each type the latter is bounded by $`D_\xi`$ plus the mass between $`k`$ and $`b_\xi`$, at most $`O_W(L^{-1/2})+O(|a|/\sqrt L)`$ by (2). Averaging and applying Cauchy–Schwarz and (13) gives

```math
\rho^2\ll_W L^{-1/2}+\rho^4.
```

Since $`\rho=o(1)`$, this implies $`\rho^4\ll_W 1/L`$. The parameter $`\rho`$ does not depend on $`K`$. Return to (13) with an arbitrary fixed $`K`$. All error constants there are independent of $`K`$, so taking $`K`$ larger than a sufficiently large constant depending only on the already fixed $`W`$ is impossible. This contradiction proves the lower bound and completes the theorem.
