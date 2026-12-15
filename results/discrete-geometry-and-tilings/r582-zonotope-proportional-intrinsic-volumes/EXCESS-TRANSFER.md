# Benchmarks and padding at fixed generator excess

These benchmark adjustments extend [the proportional-index variational proof](PROOF.md) to fixed excess. The quantitative result is proved in [the inverse-dimension theorem](INVERSE.md). The case $r=1$ concerns Joós–Lángi Problem 2; $r>1$ extends the same estimate beyond that question. No classification of exact maximizers is asserted.

## 1. Statement and fixed-size transfer

Fix an integer $r\ge1$. For $N>r$, $1\le k\le N-r$, let $M^{(r)}_{N,k}$ be (1) of the variational note with ambient dimension $N-r$ and still at most $N$ generators. Equivalently maximize $A_k(G)$ over positive semidefinite Gram matrices of size $N$ with $B(G)=N$ and nullity at least $r$. In the notation (2)–(3) of that note, define
$$
 \Lambda_D^{(r)}(a)=\max_{r\le m\le D}\quad
      \max_{\substack{G\succeq0,\ G\in\mathbb R^{m\times m}\\
                       \dim\ker G\ge r}}
        e^{a(m-B(G))/2}\,\mathbb E_{J\sim{\rm Bern}(a)}\sqrt{\det G_{JJ}},
 \qquad
 \Lambda^{(r)}(a)=\sup_{D\ge r}\Lambda_D^{(r)}(a).
$$
All scales are allowed, including the zero matrix; the empty determinant is one. For each compact proportion interval $K\subset(0,1)$ the following estimates are uniform in $a\in K$. The limiting function is locally Lipschitz, with constants allowed to depend on the fixed excess.

For the qualitative variational theorem and the sandwich (5) of the variational note, all steps in §§2–4 there apply with the following changes. A lower benchmark in the limiting variational problems is $e^{ar/2}(1-a)^r$, given by the zero matrix of size $r$. At fixed size, $\operatorname{diag}(I_{N-r},0_r)$ satisfies $B=N-r$ before rescaling, and gives
$$
       A_k=\binom{N-r}k/\binom Nk
         =\prod_{i=0}^{r-1}\frac{N-k-i}{N-i},
$$
bounded below on $k/N\in K$ for sufficiently large $N$. These are the only benchmark changes. The determinant, cut, projection and scale estimates in that proof use no nullity hypothesis, and padding by axes preserves the required nullity. This gives (5) and local Lipschitz continuity with constants depending on $K,r$. In particular (6) of that proof implies
$$
                   F_a(G)\le1,\qquad \|G-I\|_{\rm F}\le C_{K,r}
 \tag{R2}
$$
on any fixed positive superlevel containing all near-maximizers. It remains to bound the dimension needed to attain the variational supremum to a given accuracy.
