> **ID:** `Wave 55.1` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2025
> **Target / Source:** [arXiv:2504.20739](https://arxiv.org/abs/2504.20739)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Black’s count; retained scope is monotone-path EGF and strict log-concavity (coherent-path enumeration and OGF real-rootedness unclaimed).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# 55.01 | Monotone path lengths on any product of simplices are log-concave

**Theorem.** On a product of simplices of positive dimensions
$`d_1,\ldots,d_r`$, for any generic linear direction, let $`N_m`$
count source-to-sink monotone paths of length $`m`$, and set
$`D=\sum_i d_i`$. The sequence $`N_m/(D!/(D-m)!)`$ is
log-concave on $`[r,D]`$, and $`N_m`$ is strictly log-concave
at every internal index.
In particular $`N_m`$ is log-concave. This answers
[Juhnke–Poullot, Problem 3.13 (2025 preprint / 2026 journal)](https://arxiv.org/html/2504.20739v2#S3).
Point factors can simply be omitted. This is about monotone, not
coherent, paths.

A product edge changes exactly one simplex coordinate, since
faces of a Cartesian product are products of its faces.
Inside factor $`i`$, orient its complete graph by the linear
functional's strictly increasing total order. A path projected
to that factor visits $`j`$ edges by choosing $`j-1`$ of the
$`d_i-1`$ intermediate vertices, in the unique increasing order.
Its edges can be interleaved freely with those of the other
coordinates because an edge changes only one coordinate.
Thus the exponential generating polynomial by path length is

```math
P(z)=\sum_m \frac{N_m}{m!}z^m
=\prod_i \sum_{j=1}^{d_i}\binom{d_i-1}{j-1}\frac{z^j}{j!}
=\prod_i \frac{z}{d_i}L_{d_i-1}^{(1)}(-z).
```

Here the generalized Laguerre coefficient identity is
$`L_s^{(1)}(x)=\sum_{j=0}^s\binom{s+1}{j+1}(-x)^j/j!`$.
Its $`s`$ zeros lie in $`(0,\infty)`$: Rodrigues' formula

```math
L_s^{(1)}(x)=\frac{e^x}{s!\,x}\frac{d^s}{dx^s}(e^{-x}x^{s+1})
```

gives the coefficient identity and orthogonality to every
polynomial of degree below $`s`$ against $`xe^{-x}dx`$
on the positive ray, by integrating by parts $`s`$ times.
The boundary terms vanish (derivatives of order at most
$`s-1`$ retain a positive power of $`x`$ at zero and vanish
exponentially at infinity). A polynomial with fewer than $`s`$
sign changes on the ray contradicts this orthogonality after
multiplication by the product of its sign-change linear factors:
the result has a fixed nonzero sign against the positive weight.

Therefore $`P(z)`$ has only nonpositive roots.
With $`a_m=[z^m]P(z)`$, Newton's inequalities show that
$`a_m/\binom Dm`$ is log-concave. The identity

```math
N_m=\left(a_m/\binom Dm\right)\frac{D!}{(D-m)!}
```

gives both stated claims: the second factor has positive and
strictly decreasing successive ratios $`D-m`$.
The zero terms outside $`[r,D]`$ cause no internal gaps.
In contrast, the *ordinary* generating polynomial need not
be real-rooted: for the product of two 2-simplices it is
$`2z^2+6z^3+6z^4`$, whose nonzero roots are nonreal.

**Prior boundary.** The source gives the two-factor count and
points to a general product coefficient formula; no novelty
is claimed for interleaving. The real-rooted exponential
polynomial and its falling-factorial Newton inequality give
the answer. Search by the exact source ID, problem number and
Laguerre/product-of-simplices phrasing found no previous equivalent
answer in the sources checked.
