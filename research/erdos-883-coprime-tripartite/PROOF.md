# Complete tripartite subgraphs forced in dense coprime graphs

Research draft; not externally reviewed.

For $A\subseteq[1,n]\cap\mathbb Z$ join two distinct elements when they are coprime. Let $t(n)$ be the largest $\ell$ such that every $A$ with
$$
|A|>f(n,2)=\lfloor n/2\rfloor+\lfloor n/3\rfloor-\lfloor n/6\rfloor
$$
contains $K(1,\ell,\ell)$ in this graph, not necessarily induced. The threshold counts the integers divisible by $2$ or $3$; those integers form a triangle-free example.

Erdős asked for an estimate of the largest such $\ell$, as quoted on p. 228 of [G. N. Sárközy, *Complete tripartite subgraphs in the coprime graph of integers*, Discrete Math. 202 (1999), 227–238](https://web.cs.wpi.edu/~gsarkozy/Cikkek/12.pdf#page=2), [DOI](https://doi.org/10.1016/S0012-365X(98)00359-8). Sárközy proved the existence assertion with $\ell\gg \log n/\log\log\log n$ and reiterated the quantitative question on p. 229. This is the quantitative follow-up to the tripartite part of [Erdős problem 883](https://www.erdosproblems.com/883), **not** the odd-cycle question or the fixed-$\ell$ existence assertion.

**Theorem.** Write $L=\log\log n$, let $\Phi$ be the standard normal distribution function, and put $z_*=\Phi^{-1}(1/3)=-0.430727\ldots$. Then
$$
\boxed{\displaystyle \log_2\frac{n}{t(n)}=L+z_*\sqrt L+o(\sqrt L).}
$$
In particular $t(n)=n/(\log n)^{\log 2+o(1)}$. This specifies two terms of the logarithm, not a multiplicative asymptotic for $t(n)$ itself. All logs except $\log_2$ are natural.

The upper example removes the lowest third according to the number $\omega(m)$ of distinct prime factors. For the lower bound we pair small-prime divisibility types and trade their two cutoffs in $\omega$ against each other by biasing a random partition of the primes. The pairing must leave an available type for the singleton. A separate argument handles near-extremal sets with as few as one element prime to $6$.

## 1. Counting tools

We use standard Mertens estimates for primes, the Chebyshev bound $\sum_{p^j\le x}\log p\ll x$, and the normal law for $\omega$ in the following elementary uniform form.

For any fixed finite list of primes, prescribe divisibility or nondivisibility at each. Let $d$ be the product of those prescribed to divide. Impose also nondivisibility by primes of any $z\le n$ coprime to $d$. In the resulting class of integers $m\in[1,n]$ the distribution function of $(\omega(m)-L)/\sqrt L$ tends to $\Phi$ at every fixed real argument, uniformly in $z$.

Indeed, with $D$ the squarefree product of all excluded primes, the class size is
$$
n w+O(2^{\omega(D)}),\qquad w=d^{-1}\varphi(D)/D\gg1/L .
$$
Here $D\ll n$, $2^{\omega(D)}=n^{o(1)}$ uniformly, and $\sum_{p\mid D}1/p=O(\log L)$ by Mertens up to $\log n$ and the elementary bound for larger factors. The same count with additional divisibility by a squarefree $q$ coprime to $dD$ has main term $nw/q$ and the same error. Truncate the distinct-prime count to primes $p\le y=n^{1/L^{1/4}}$ not dividing $dD$. The discarded contribution is at most $L^{1/4}+\omega(d)$. For every fixed moment order $r$, the raw moments of this truncated count differ from those of a sum of independent Bernoulli variables of means $1/p$ by $O_r(y^r n^{-1+o(1)})$, by expansion. This error remains negligible after centering at $L$ and scaling. The independent sum has mean and variance $L+O(\log L)$; cumulants of every fixed positive order are $O_r(L)$ by addition of cumulants and the Bernoulli formula. Hence all centered, scaled moments tend to the standard normal ones. Moment determinacy and the truncation bound give the assertion, including uniformity by applying this proof to every sequence of admissible $z$.

For the upper bound we need a second estimate. If $\mathcal P$ is a set of primes up to $n$ such that $\sum_{p\in\mathcal P}1/p\le L/2+O(1)$, then
$$
\sum_{\substack{m\le n\\p\mid m\Rightarrow p\in\mathcal P}}2^{\omega(m)}\ll n. \tag{1}
$$
Write $h(m)$ for the summand with the support restriction included. The Euler product gives $\sum_{m\le n} h(m)/m\le\prod_{p\in\mathcal P}(1+2/(p-1))\ll\log n$. Using $\log m=\sum_{p^j\mid m}\log p$ and $h(p^j d)\le2h(d)$,
$$
\sum_{m\le n} h(m)\log m\le 2\sum_{d\le n}h(d)\sum_{p^j\le n/d}\log p\ll n\log n .
$$
This takes care of $m>\sqrt n$, and the smaller terms contribute $O(\sqrt n\log n)$.

Fix $\epsilon>0$. Take all $m\le n$ with $\omega(m)\ge L+(z_*-\epsilon)\sqrt L$. By the normal law their number exceeds $f(n,2)$ for large $n$. The two large classes of any required tripartite graph have disjoint prime supports. By Mertens one support satisfies (1), so that
$$
t(n)\ll n\,2^{-L-(z_*-\epsilon)\sqrt L}. \tag{2}
$$

## 2. Turning pairs into two classes

Suppose $X,Y\subseteq\{2,\ldots,n\}$ are disjoint, all their members coprime to a vertex $v$ outside $X\cup Y$, and
$$
\omega(x)\le L+s\sqrt L\quad(x\in X),\qquad
\omega(y)\le L+t\sqrt L\quad(y\in Y)
$$
for bounded $s,t$. Suppose at least $\delta n^2$ pairs in $X\times Y$ are coprime. We claim the graph contains $K(1,\ell,\ell)$ with singleton $v$ and
$$
\ell\gg \delta n\, 2^{-L-(s+t)\sqrt L/2} \tag{3}
$$
up to integer rounding, with constants uniform for $s,t$ in a bounded interval.

Color primes independently red with probability $\rho=1/2+(s-t)(\log 2)/(4\sqrt L)$ and blue otherwise. For large $n$ both probabilities are at least $1/3$. Form
$$
U=\sum_{x\in X}\rho^{-\omega(x)}1_{\text{all factors red}},\qquad
V=\sum_{y\in Y}(1-\rho)^{-\omega(y)}1_{\text{all factors blue}} ,
$$
where factors here mean distinct prime factors. Then $\mathbb E(UV)$ is exactly the number of coprime pairs. Put $B=\max_{\rm colorings}\min(U,V)$. Then $UV\le B(U+V)$ and $\mathbb E(U+V)\le2n$, so $B\ge\delta n/2$. At this coloring the two monochromatic subsets are mutually coprime and their sizes are at least $B\rho^{L+s\sqrt L}$ and $B(1-\rho)^{L+t\sqrt L}$. Both powers equal $2^{-L-(s+t)\sqrt L/2}\exp(O(1))$ by Taylor expansion. This proves (3).

## 3. Few elements prime to 6

Write $s_0=|\{a\in A:(a,6)=1\}|$, so $s_0\ge1$. The number of missing integers divisible by $2$ or $3$ is less than $s_0$. We first treat $s_0\le c_0 n$ for a sufficiently small absolute constant $c_0>0$.

Among the $s_0$ exceptions choose $v$ maximizing $\lambda=\varphi(v)/v$. We have
$$
\lambda\gg 1/L,\qquad \lambda\gg (s_0/n)^{1/4}.
$$
The first estimate is the Mertens bound used in Section 1. For the second,
$$
\sum_{m\le n}(m/\varphi(m))^4
\le n\prod_p\left(1+\frac{(1-1/p)^{-4}-1}{p}\right)\ll n,
$$
by expanding the nonnegative factors.

Fix a large constant $W\ge5$. Consider two classes: integers divisible by $2$ but not $3$, and integers divisible by $3$ but not $2$. In each require coprimality to $v$ and exclude all primes $5\le p\le W$. By Section 1 and Mertens, in each class at least $c n\lambda/\log W$ integers have $\omega\le L+z_*\sqrt L$ for sufficiently large $n$ depending on $W$, with $c>0$ absolute. By first fixing $W$ and then taking $c_0$ small enough, fewer than half this many can be missing from $A$. Call the remaining sets $X,Y$.

Pairs not coprime must share a prime $p>W$ not dividing $v$. The number of multiples of $p$ up to $n$ coprime to $v$ is at most $n\lambda/p+2^{\omega(v)}$. Hence the number of such pairs is
$$
\ll (n\lambda)^2/W+n^{1+o(1)} .
$$
Taking $W$ sufficiently large initially, this leaves $\gg n^2\lambda^2$ coprime pairs. Equation (3) gives $\ell\gg n L^{-2}2^{-L-z_*\sqrt L}$, as required. This argument does not assume a constant fraction of all possible pairs when the only exceptional vertex is divisible by many small primes.

## 4. A coupling of divisibility types

Fix a finite initial list of odd primes containing $3$. A type consists of a parity and a subset of this list, indicating divisibility precisely at its members. Give either parity weight $1/2$ and include each odd prime independently with probability $1/p$. These are the natural densities of the types.

Mark some types absent. The others are called present. Give every type a cost $c_\xi\in[0,1]$, with absent types of cost $1$. For any fixed $\beta>0$ suppose
$$
\Pr(\text{present}\mid \text{odd and not divisible by }3)\ge\beta .
$$
Call an even type $e$ and odd type $o$ viable if both are present, their prime supports are disjoint, and there is a present odd type whose support is disjoint from both. The third type is allowed to be the same as $o$ if the latter has empty support.

**Coupling lemma.** Given $\beta>0$ and $\tau>0$, there is $\gamma>0$, independent of the length of the list, such that if the average cost is at most $1/3+\gamma$, some viable pair has $c_e+c_o\le 2/3+\tau$.

To prove this, draw $e,o$ together by putting each odd prime $p$ independently in the first support, the second, or neither with probabilities $1/p,1/p,1-2/p$. Their marginals are the conditional type distributions at the respective parities. Write $R$ for the set of unused odd primes and $\mu_e,\mu_o$ for the absence probabilities under the two marginals. Let $D$ be the family of sets $S$ such that **every** subset of $S$ gives an absent odd type. This is downward closed. If both types drawn are present but not viable then $R\in D$ and the odd support is not in $D$.

Set $a=\Pr(o\in D\mid 3\notin o)$ and $b=\Pr(o\in D\mid 3\in o)$, identifying $o$ with its support. Then $0\le b\le a\le1-\beta$ and $(2a+b)/3\le\mu_o$. On primes $p\ge5$ the law of $R$ stochastically contains the union of four independent ordinary supports, since
$$
1-2/p\ge 1-(1-1/p)^4
$$
(the inequality holds at $5$ and persists thereafter). Therefore the probabilities of membership of $R$ in $D$ conditional on $3\notin R$ and $3\in R$ are at most $a^4,b^4$ respectively: membership of the union in a decreasing family implies membership of all four sets. Splitting according to whether $3$ is in the odd support, the even support, or neither, the probability $q$ of drawing two present but nonviable types satisfies
$$
3q\le a^4+\min(a^4,1-a)+\min(b^4,1-a).
$$
For $0<x<1$,
$$
x^4+\min(x^4,1-x)<x,\qquad \min(x^4,1-x)<x/2 .
$$
For instance, on $x\le3/4$ use $x^3<1/2$; on $x\ge3/4$ use $1-x<x/2$ and $x^4+1-x<x$ for $x<1$, the last following by strict convexity from the two endpoints. The ratios to the right sides extend continuously at zero with value zero. By compactness on $[0,1-\beta]$ there is $d=d(\beta)>0$ with
$$
q\le (1-d)(a+b/2)/3\le (1-d)\mu_o/2 .
$$

Write $v_0$ for the probability of viability. If all viable pairs had cost sum greater than $2/3+\tau$, then
$$
\begin{aligned}
\mathbb E(c_e+c_o)
&\ge\mu_e+\mu_o+(2/3+\tau)v_0\\
&\ge 2/3+\mu_e/3+d\mu_o/3+\tau v_0,
\end{aligned}
$$
using $v_0\ge1-\mu_e-\mu_o-q$. When $\mu_e+\mu_o<1/3$, we have $v_0\ge1/2$; otherwise the two absence terms give a positive constant. The expectation is twice the average cost. Taking $\gamma$ small proves the lemma.

## 5. Many elements prime to 6

Suppose now that $s_0\ge c_0 n$. Fix $0<\epsilon<-z_*$. Choose $\tau>0$ with $2/3+\tau<2\Phi(z_*+\epsilon)$ and take $\gamma$ from the coupling lemma with $\beta=c_0$. Choose a small $\eta>0$ and a large $B>0$ so that $\eta+\Phi(-B)<\gamma/4$, $\eta+1-\Phi(B)<\gamma/4$, and $\eta+1-\Phi(B)<c_0/2$. Choose a finite mesh from $-B$ to $B$ such that consecutive normal probabilities differ by less than $\gamma/4$.

Take as types the primes through a large fixed $W$, to be specified in terms of $\eta$, including $2$ through parity. For each type $\xi$ of density $w_\xi$, let $z_\xi$ be the first mesh point such that
$$
|\{m\in A\setminus\{1\}:m\text{ has type }\xi,\quad
\omega(m)\le L+z_\xi\sqrt L\}|\ge\eta n w_\xi .
$$
If no point exists mark the type absent, of cost one. Otherwise mark it present of cost $c_\xi=\Phi(z_\xi)$.

The normal law of Section 1 applies within each fixed type. In a present type the fraction missing from $A\setminus\{1\}$, measured relative to $n w_\xi$, is at least $c_\xi-\gamma/4-\eta-o(1)$ if there is a preceding mesh point; at the first point use the trivial lower bound zero. For an absent type the missing fraction is at least $\Phi(B)-\eta-o(1)$. Since $|A|>f(n,2)=2n/3+O(1)$, the average cost is at most $1/3+\gamma$ for large $n$. An absent type supplies at most $(\eta+1-\Phi(B)+o(1))n w_\xi$ members of $A\setminus\{1\}$. As $s_0\ge c_0 n$, the present types prime to $6$ have total weight at least $c_0/2$, and the required conditional probability is at least $c_0$.

Obtain a viable pair $e,o$ with
$$
\Phi(z_e)+\Phi(z_o)\le 2/3+\tau<2\Phi(z_*+\epsilon)<1 .
$$
Then $z_e+z_o<0$, and $(z_e+z_o)/2\le z_*+\epsilon$. Indeed, at fixed negative midpoint $m$, $\Phi(m-u)+\Phi(m+u)$ is nondecreasing for $u\ge0$, by comparing the normal densities at $m-u$ and $m+u$.

Take the two qualifying sets of integers of types $e,o$ and a third such set of the compatible present odd type from the lemma. Each has at least $\eta n w_\xi$ members. No prime through $W$ divides members of two different slots. For any prime $p>W$ the number of multiples of $p$ of type $\xi$ in $[1,n]$ is $nw_\xi/p+O_W(1)$ by inclusion-exclusion. Thus for any two slots the number of pairs sharing a prime is at most
$$
n^2 w_\xi w_{\xi'}\sum_{p>W}p^{-2}+O_W(n\log n).
$$
Choose $W$ so large that $3\sum_{p>W}p^{-2}<\eta^2/2$, and then take $n$ sufficiently large. A fixed positive fraction of the triples are pairwise coprime. This also handles two slots having the same empty odd support, since equality of entries greater than one is ruled out by coprimality.

Consequently some $v$ in the third set lies in $\gg_{\epsilon,c_0} n^2$ such triples. Restrict the other two sets to its coprime neighbors and apply (3), obtaining
$$
\ell\gg_{\epsilon,c_0} n\,2^{-L-(z_*+\epsilon)\sqrt L}.
$$
Together with Section 3, (2), and arbitrariness of $\epsilon$, this proves the theorem.

