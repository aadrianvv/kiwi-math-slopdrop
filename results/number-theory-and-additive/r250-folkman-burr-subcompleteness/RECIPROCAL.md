# Reciprocal perturbation need not preserve strong completeness

> Unranked companion to [the polynomial perturbation theorem](PROOF.md). This is a short application of prior results, not a separate ranked claim.

[R. L. Graham, *On sums of integers taken from a fixed sequence*, Proceedings of the Washington State University Conference on Number Theory (1971), pp. 22–40, Question 7 on p. 35](https://mathweb.ucsd.edu/~ronspubs/71_08_integer_sums.pdf#page=14), asks in its last clause:

> What about $`s_n=f(n)+1/n`$ where $`f(n)`$ forms a strongly complete sequence?

We use [Graham’s definitions on p. 24](https://mathweb.ucsd.edu/~ronspubs/71_08_integer_sums.pdf#page=3): completeness means that all sufficiently large integers occur as finite sums of distinct terms, and strong completeness means that this remains true after every finite deletion. This note treats the literal unrestricted last clause. It does **not** concern the different, affirmative polynomial version [Erdős Problem 351](https://www.erdosproblems.com/351), or the special case of squares in the first part of Question 7.

**The answer in this generality is no.** In fact the integers represented by the perturbed sequence can have natural density zero.

Let $`f(1)<f(2)<\cdots`$ enumerate

```math
\{2^i:i\ge0\}\ \cup\ \{2^{2^j}+1:j\ge0\}.
```

Strong completeness here is an instance of [S. A. Burr and P. Erdős, *Completeness properties of perturbed sequences*, J. Number Theory 13 (1981), Theorem 3.8, p. 454](https://users.renyi.hu/~p_erdos/1981-02.pdf#page=9), which allows arbitrary infinitely many odd terms alongside all sufficiently large powers of two. For this choice the proof is immediate. After any finite deletion, some full tail of powers $`2^i`$ with $`i\ge b\ge1`$ survives. Choose $`2^b-1`$ surviving terms of the second kind with $`2^j\ge b`$. Each is $`1\bmod 2^b`$, so their subset sums supply a fixed nonnegative representative of every residue. Every integer above the largest of the representatives is the sum of its representative and a nonnegative multiple of $`2^b`$, supplied independently by binary expansion. Thus $`f`$ is strongly complete.

Now put $`s_n=f(n)+1/n`$, also strictly increasing. A sum of distinct $`s_n`$ giving an integer at most $`x`$ uses only indices up to

```math
m=\#\{n:f(n)\le x\}=\log_2 x+O(\log\log x),
```

and its reciprocal part must be an integer. It cannot use an index that is a prime $`p\in(m/2,m]`$, since no other denominator up to $`m`$ is divisible by $`p`$. Hence the number of represented positive integers up to $`x`$ is at most

```math
2^{m-\pi(m)+\pi(m/2)}=o(x)
```

by the prime number theorem. In particular the perturbation is not even complete before deletion.

**A quantitative bound from the Egyptian-fraction obstruction.** [Greg Martin, *Denser Egyptian fractions*, Lemmas 9 and 10](https://arxiv.org/pdf/math/9811112#page=7), already gives the large-prime exclusion up to a constant and the associated counting estimate. Here the denominator of the reciprocal sum in lowest terms is one, so Martin’s Lemma 9 applies with no restriction on the size of that integer. We include the argument with the prime number theorem in place of the Chebyshev estimate. All multiples up to $`m`$ of primes $`p>m/(c\log m)`$ are forbidden, for any fixed $`0<c<1`$ and all large $`m`$. Indeed, if a nonempty collection of such multiples $`pa`$ were used, then the sum of their reciprocals would be $`p^{-1}\sum_a 1/a`$. Clearing the latter sum by $`D=\mathrm{lcm}(1,\ldots,\lfloor c\log m\rfloor)`$ gives a positive integer at most $`D(1+\log(c\log m))=m^{c+o(1)}<p`$, using $`\log\mathrm{lcm}(1,\ldots,y)\sim y`$. All other used denominators are prime to $`p`$, a contradiction. These forbidden sets for different primes are disjoint, since the primes exceed $`\sqrt m`$. Their total size is

```math
\sum_{a\le c\log m}\left(\pi(m/a)-\pi(m/(c\log m))\right)
=(1+o(1))\frac{m\log\log m}{\log m}.
```

Here the prime number theorem is uniform on the displayed range and the subtracted terms total $`O(m/\log m)`$. Thus the number of represented positive integers at most $`x`$ is at most

```math
x\exp\left(-(1+o(1))\frac{\log x\,\log\log\log x}{\log\log x}\right).
```

The same upper bound holds for every increasing positive integer sequence with counting function $`\log_2 x+o(\log x\,\log\log\log x/\log\log x)`$, whether or not the original sequence is strongly complete.
