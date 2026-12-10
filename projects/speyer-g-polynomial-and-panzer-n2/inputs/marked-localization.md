# A one-element deletion–contraction formula for every Speyer coefficient

This identity is the input to the degree-two proof. By itself it is a mixed intersection formula, not a coefficientwise inequality.

Let M be a connected matroid of rank r on E∪{e}, with e neither a loop nor a coloop. Write D=M−e and K=M/e on E. Then for 1≤i≤r,

```math
g_i(M)
= \deg\bigl[e_{i-1}(y^K_2,y^K_3,\ldots)\,
c_{r-i}(\mathcal S_K^*)\cap\mathrm{Berg}(D)\bigr]. \qquad (1)
```

Here the Chern functions use the *contraction*, while the Bergman fan uses the *deletion*. For disconnected loopless/coloopless M the right hand side is multiplied by `(−1)^(c(M)−1)`. The formula works even when D disconnects or acquires coloops. In particular it uses one fewer ground element without fixing a prefix whose total can have the wrong sign.

## Proof by summing where the marked coordinate is inserted

Use the positive-root convention in [Fink–Shaw–Speyer v2](https://arxiv.org/html/2411.19521v2), §3.2 and Theorem 3.8. For a fixed old order on E write its equivariant coordinate values as `a₁,…,aₙ` in **negative z convention**, and let w be the marked coordinate in the same convention. Fixed-point degree on a permutahedral fan of dimension n−1 is the sum of its maximal-cone numerators divided by the product of adjacent differences `∏(a_{k+1}−a_k)`: the adjacent coordinate differences are the smooth tangent weights, with this sign in negative z convention. For toric localization see [Katz–Payne](https://arxiv.org/abs/math/0703672). In the larger fan, group the n+1 orders obtained by insertion of w into this old order.

There is one pivotal position j: the first prefix of the old order that spans e in M. Put t=aⱼ. If the mark is inserted before that position, the greedy basis of M contains e and its remaining basis is that of K. If it is inserted at or after j, the greedy basis is that of D and does not contain e. To see the first assertion, compare ranks of old prefixes with and without e: the difference is 1 strictly before j and 0 from j onward. Thus the basis of K consists of the greedy basis of D with the pivot at j removed.

Write C for the multiset of old quotient roots for D, P=∏C, and let A=e_{r-i}(x^K), B=e_{r-i-1}(x^K). The quotient roots for K are C+t, and the basis root contributed by e or the old pivot to M is respectively −w or −t. Let q=aₙ, the old globally last coordinate, so q is the first quotient root of K because K has no coloops. Put

```math
H(v)=e_{i-1}\big((C\cup\{v\})\setminus\{q\}\big)
\quad(j<n).
```

Here q∈C for j<n: otherwise the last old coordinate would be a basis element of K as well as of D. The polynomial H(v) is affine in v. Temporarily assume j<n.

The ratio of the enlarged localization denominator to the old one, expressed as a multiplicative inverse factor, is `−1/(w−a₁)` for the first insertion, `1/(w−a_k)−1/(w−a_{k+1})` between k and k+1, and `1/(w−aₙ)` at the last insertion. Summing insertions before j, after j but not last, and last produces the following grouped numerator over the old denominator:

```math
P\left[
-\frac{t(A-wB)H(t)}{w-t}
+w(A-tB)H(w)\left(\frac1{w-t}-\frac1{w-q}\right)
+\frac{w(A-tB)H(q)}{w-q}
\right].
```

The three terms correspond to the first quotient root of M being q, q, and w respectively. Write H(v)=h+v b. The displayed expression simplifies identically to `P A H(t)`. Explicitly, the first term together with the $`1/(w-t)`$ part of the second has numerator

```math
-t(A-wB)(h+bt)+w(A-tB)(h+bw)=(w-t)\bigl(Ah+Ab(w+t)-Bbtw\bigr),
```

while the $`1/(w-q)`$ part of the second term together with the third is

```math
\frac{w(A-tB)\bigl(H(q)-H(w)\bigr)}{w-q}=-bw(A-tB).
```

Their sum is $`Ah+Abt=A\,H(t)`$. (This was also confirmed symbolically in the verification campaign.) For j=n the middle range is empty, the first numerator uses quotient roots C after omitting the pivot q=t, and the last uses the same C after omitting w. The cancellation is then just
`[−t(A−w B)+w(A−t B)]/(w−t)=A`.
In both cases the grouped result is the numerator in (1). Sum over the old orders and apply the FSS global sign. No limit of the displacement is involved.
