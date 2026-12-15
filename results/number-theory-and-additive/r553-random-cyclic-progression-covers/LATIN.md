# Unrestricted covers in a fixed Latin square

*This extension uses the [cyclic proof](UNRESTRICTED.md) and its [finite-group operator argument](FINITE-GROUPS.md).*

Let $D:X\times Y\to Z$ be a fixed Latin square of order $n$: the row, column and symbol sets each have size $n$, and every row and column contains each symbol exactly once. Sample $S\subset X$ uniformly among the $k$-sets, $1\le k<n$, and put
$$
 \kappa_D(S)=\frac{k}{n}\min\{|T|:T\subseteq Y,\ D(S,T)=Z\}.
$$
Write $H=k^2/n$, $p=k/n$ and $\ell=-\log(1-p)$. If $H\to\infty$, then with probability tending to one,
$$
           \kappa_D(S)\ge\frac p\ell(\log H-3\log\log H-A)
$$
for an absolute constant $A$. The probability bound is uniform in the **fixed** square: it is not a simultaneous assertion for squares chosen after observing $S$. Equivalently, sample $k$ colors from a fixed proper $n$-edge-coloring of $K_{n,n}$ into perfect matchings; any set of vertices on one side whose selected-color neighbors exhaust the other side has size at least $(\log H-3\log\log H-A)/\ell$ with high probability. The colors correspond to the rows, the two sides to the columns and symbols.

## 1. The replacement for group energy

For each column $a\in Y$ let $P_a:L^2(Z)\to L^2(X)$ be the permutation operator $P_a f(x)=f(D(x,a))$. All spaces use uniform measure. Define
$$
     w(a,b,c,d)=\frac1n\operatorname{tr}(P_aP_b^*P_cP_d^*),\qquad
     E(V)=\sum_{a,b,c,d\in V}w(a,b,c,d).
$$
Each weight is in $[0,1]$ since it is the fraction of fixed points of a permutation. Most importantly, for **any three fixed indices**, the sum of the weights over the fourth index in $Y$ is one. Indeed $\sum_{a\in Y} P_a$ is the all-ones matrix by the Latin condition on rows. Replacing any one factor by this matrix or its transpose gives the all-ones matrix after multiplication by the other permutations, and its trace is $n$. In a multiplication table $w$ specializes to $1_{\{ab^{-1}c=d\}}$.

Consequently $E$ is monotone under inclusion and
$$
     \operatorname{tr}((M_VM_V^*)^2)=nE(V)/|V|^4,\qquad
             M_V=\frac1{|V|}\sum_{a\in V}P_a .
$$
This is the energy formula required for the finite-group spectral argument.

## 2. The weighted dictionary

We justify the only change needed in the entropy argument. At a step with $E(V)>\rho t^3$ and $|V|\le t$, at least $\rho t/2$ popular columns $d\in V$ satisfy
$$
              \sum_{a,b,c\in V}w(a,b,c,d)\ge\rho t^2/2,
$$
since the displayed sum is at most $|V|^2$. Sample $s=\lceil32\sqrt{t/\rho}\rceil$ independent uniform pairs $(a_i,b_i)$ in $V^2$ and independently $s$ uniform $c_j$ in $V$. For each $d\in Y$ form
$$
           Z_d=\sum_{i,j=1}^s w(a_i,b_i,c_j,d),\qquad
           \mathcal L=\{d\in Y:Z_d\ge1\}.
$$
The dictionary $\mathcal L$ is specified by just $3s$ columns, and $|\mathcal L|\le s^2$ because $\sum_d Z_d=s^2$.

For a popular $d$, let $P$ be the expectation of a single summand. It satisfies $P\ge\rho t^2/(2|V|^3)$. Conditional on either the pair or the single column, its expected value is at most $1/|V|$, by the one-index sum identity. Since each weight lies in $[0,1]$, the same disjoint-pair variance calculation gives
$$
                 \mathbb E Z_d=s^2P,\qquad
                 \operatorname{Var}(Z_d)\le s^2P+2s^3P/|V|.
$$
Thus $\mathbb E Z_d\ge512$ and the variance divided by the squared mean is at most $2t/(s^2\rho)+4/(s\rho)=2/32^2+o(1)$ or less, uniformly since $\rho t\to\infty$. Chebyshev implies $\Pr(Z_d<1)<1/2$ eventually. Some dictionary therefore removes at least $\rho t/4$ columns of $V$. The cumulative list count and support bound of Section 3 of the base proof now hold without change. There is **no** charge of $s^2$ arbitrary column choices in the description: the square is fixed and the thresholded dictionary is deterministic given the lists.

## 3. Remaining steps

For a fixed prefix $U$ each symbol's noncoverage test reads exactly $|U|$ rows, all distinct, and each row is read $|U|$ times. Thus the read-degree estimate of the base proof applies. The signed trace approximation in the finite-group amendment uses only isometries between two fixed spaces of equal dimension and applies to the $P_a$ above. Use left singular functions on the row space and input functions on the symbol space. Uniform measure is preserved under each permutation, including in the mean calculation.

For a coloring of $S$ into red and blue sets with blue set $B$, define
$$
       F_U(z)=(-1)^{|\{(b,u)\in B\times U:D(b,u)=z\}|}.
$$
A candidate witness for $z$ determines a distinct row for each $u$, and at most one such column occurs per row. For $z=D(s,r)$ with $r$ in a new disjoint piece $R$, row $s$ is not a witness from $U$, because row injectivity would force $u=r$. The parity identity, all empirical estimates, and the loss-of-holes argument now apply verbatim with $D(s,r)$ in place of $sr$. This proves the result.

## Comparison

The arbitrary finite-group context in [Bollobás–Janson–Riordan, Section 4](https://arxiv.org/pdf/0910.3815#page=8) covers multiplication tables, not arbitrary Latin operations. The signed trace device in the finite-group amendment is standard spectral sampling. A separate line of [random Cayley and Latin rectangle discrepancy estimates](https://itsdavis.com/solved-conjectures/results/random-cayley-independence/) bounds edge counts in rectangles and independent sets, not this lower bound for the number of columns needed to cover every symbol. Random Latin squares as input are also a different question. The bounded source screen found no exact match; this extension is part of the same threshold argument, not another counted threshold.


## Finite replay

Run `node check-latin-tensor.js` to check the tensor marginals and coloring identities in the order-six nonabelian group and an order-six Latin square with genuinely fractional tensor weights. These finite checks are not used in the proof.
