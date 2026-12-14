# Exactly which compact sets support the classical Müntz criterion?

> **Review status:** Proposed proof; literature and mathematical assessment in [R196](../../../review/reports/r196.md). Not formally verified.

## Result

Let $A\subset[0,\infty)$ be compact. Consider the property that for **every** strictly increasing sequence $0=\lambda_0<\lambda_1<\cdots$ of real exponents,
$$
\overline{\operatorname{span}}\{1,x^{\lambda_1},x^{\lambda_2},\ldots\}
=C(A)
\quad\Longleftrightarrow\quad
\sum_{j\ge1}\frac1{\lambda_j}=\infty ,
$$
where the closure is uniform and the scalars may be real. Then **the property holds exactly when $A$ has positive Lebesgue measure.**

Earlier special null-set examples, in particular the observations discussed by Borwein–Erdélyi and credited to Totik in the approximation literature, choose a particular set; the new assertion here concerns every prescribed null compact set. See the linked review for the precise comparison.

The positive-measure case is the theorem of P. Borwein and T. Erdélyi, [Generalizations of Müntz's theorem via a Remez-type inequality for Müntz spaces](https://doi.org/10.1090/S0894-0347-97-00225-7), J. Amer. Math. Soc. 10 (1997), 327–349. The divergence direction for arbitrary $A$ also follows by restriction from a full interval containing $A$.

For the converse we prove the following stronger statement. If $A$ is null, then for **every** $\eta>0$ and lower cutoff $L$ there exists an infinite set $\Lambda\subset\mathbb N$ of positive integers greater than $L$, depending on $A,\eta,L$, such that
$$
\sum_{n\in\Lambda}\frac1n<\eta
$$
and even after removing any finite subset of $\Lambda$, the remaining powers together with the constant have dense span in $C(A)$. If $0\notin A$, the constant can be omitted.

This gives the classification in T. Erdélyi, [George Lorentz and inequalities in approximation](https://people.tamu.edu/~terdelyi/papers-online/SP.pdf#page=16), §5, Problem 5.5, and negative answers to Problems 5.6, 5.7 and 5.8 (Algebra i Analiz 21:3 (2009), 1–57; [English version](https://doi.org/10.1090/S1061-0022-10-01099-X), 2010). We use the classical increasing-sequence convention in the opening of §5 and Theorem 5.1. The problem text refers to (5.2), the $L_p$ series there; for increasing positive exponents, its divergence for any fixed finite $p>0$ is equivalent to (5.1), since either the sequence is bounded or the terms are asymptotic to $1/\lambda_j$.

## A block which corrects one interval

Fix $0\le d<t<a\le b$. Set $c=b/t-1>0$ and
$$
U_N(x)= (x/b)^N
  \sum_{k=0}^{\lfloor cN\rfloor}
  \binom{N+k-1}{k}(1-x/b)^k .
$$
Then
$$
U_N\longrightarrow0\text{ uniformly on }[0,d],
\qquad
U_N\longrightarrow1\text{ uniformly on }[a,b]. \tag{1}
$$
Indeed, for $0\le x\le b$, this is the probability of at least $N$ successes in $N+\lfloor cN\rfloor$ independent Bernoulli trials of success probability $x/b$: classify by the time of the $N$th success. The threshold proportion tends to $t/b$, strictly between $d/b$ and $a/b$. Monotonicity in the success probability and the weak law at the two endpoints prove (1).

For any fixed polynomial $Q$ of degree at most $D$, the powers in $Q U_N$ belong to
$$
[N,N+\lfloor cN\rfloor+D]\cap\mathbb N ,
$$
and the sum of reciprocals over this whole block tends to $\log(1+c)=\log(b/t)$. The behavior for $x>b$ is immaterial.

## One finite approximation

Given a real polynomial $P$, tolerance $\varepsilon>0$, reciprocal budget $\xi>0$ and lower cutoff, we approximate $P$ on $A$ within $\varepsilon$ using only a constant and a finite union of blocks above the cutoff of total reciprocal sum less than $\xi$.

Start with $S=P(0)$ if $0\in A$ and $S=0$ otherwise. Choose $d_0>0$ outside $A$ so small that $|S-P|<\varepsilon/2$ on $A\cap[0,d_0]$; if $0\notin A$, take this portion empty. This is possible by continuity and nullity. On the compact remaining part of $A$, bounded away from zero, $\log$ is Lipschitz, so its image is compact and null. Cover that image by finitely many intervals of total length less than $\xi/3$, lying strictly above $\log d_0$. Closing and merging touching intervals and exponentiating gives disjoint intervals
$$
d_0<a_1\le b_1<a_2\le b_2<\cdots<a_m\le b_m,\qquad
\sum_{i=1}^m\log(b_i/a_i)<\xi/3 .
$$
If there are none we are done. With $b_0=d_0$, choose $t_i\in(b_{i-1},a_i)$ so close to $a_i$ that $\sum_i\log(b_i/t_i)<2\xi/3$.

Proceed from left to right. At step $i$ let $Q=P-S$ for the current polynomial $S$. Apply (1) with $d=b_{i-1}$, $t=t_i$, $a=a_i$, $b=b_i$, and replace
$$
S\longleftarrow S+Q U_N .
$$
The degree of $Q$ and every bound on $Q$ on the current compact intervals are fixed **before** choosing $N$. Thus choose $N$ above all previous blocks and the cutoff so that the new approximation error on $[a_i,b_i]$ and the change in $S$ on $[0,b_{i-1}]$ are each less than $\varepsilon/(2m)$, and the new reciprocal cost is less than $\log(b_i/t_i)+\xi/(3m)$. Possible growth on intervals to the right merely changes the fixed polynomial at a later step. The total error on the initial part of $A$ stays below $\varepsilon$, and each covered interval has error at most $\varepsilon/2$ at the end. The total cost is less than $\xi$.

## A single system and the Cantor case

Apply the finite construction afresh at stages $j=1,2,\ldots$ to a sequence of rational-coefficient polynomials in which each occurs infinitely often. Use tolerance $2^{-j}$, budget $\eta\,2^{-j-1}$ and cutoff above $L$, $j$ and all exponents previously chosen. At each stage one may add an unused larger positive exponent costing less than $\eta\,2^{-j-1}$ to ensure infinitely many distinct exponents. Take the union of the positive exponents. It costs less than $\eta$ and retains all the finite approximations, since later stages add available powers rather than changing any earlier approximant. The same holds for all sufficiently late stages after any finite deletion. Polynomial density proves the claim. The constant used throughout was zero if $0\notin A$.

Finally, the middle-thirds Cantor set has measure zero but positive logarithmic capacity. For example, let $X,Y$ be independent uniform Cantor random variables. If their first differing ternary digit is the $k$th, then $|X-Y|\ge3^{-k}$, and this event has probability $2^{-k}$. Thus $\mathbb E\log(1/|X-Y|)\le(\log3)\sum_{k\ge1}k2^{-k}<\infty$, proving positive capacity. This gives the specific obstruction asked for in both Problems 5.6 and 5.7.
