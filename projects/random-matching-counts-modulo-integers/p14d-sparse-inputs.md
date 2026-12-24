# A sparser residue law from disjoint independent sets of columns

Research draft, 12 December 2026. AI-assisted, unrefereed. This strengthens the fixed-ring result of [the sparse supplement](p14e-growing-moduli.md). The [main proof](p14a-matching-residues.md) gives the underlying square-zero algebra and credits the earlier field and matrix results.

**Theorem.** Fix the profile $b$ with $r=\sum_j b_j\ge3$ and the finite nonzero commutative ring $R$ with identity. On parts of sizes $nb_j$, give every edge of profile $b$ an independent weight $X_e\in R$. Suppose every nontrivial additive character has bias at most $1-\epsilon$ on each weight, where
$$
\epsilon n^{r-2}\longrightarrow\infty.
$$
Then the sum over unordered perfect matchings of the products of their edge weights tends in total variation to uniform on $R$.

In particular the number of perfect matchings for independent edge probabilities $p_e$ tends to uniform modulo every fixed integer $M\ge2$ if
$$
n^{r-2}\min_e\min(p_e,1-p_e)\longrightarrow\infty.
$$
This follows by the Bernoulli character identity in the sparse supplement. For triples this allows $p\gg 1/n$, and for quadruples $p\gg 1/n^2$, where $\gg$ here denotes a ratio tending to infinity and $p\le1/2$. This still leaves a gap to the perfect matching threshold.

The proof increases the numbers of unused vertices in several parts in rotation. This yields a large final rank even with sparse weights. Earlier in the recurrence, a dense set of nonzero columns supplies many disjoint independent families by exchanging a single used vertex with an unused one. These families give an exponential bound in the number of surplus vertices. For a bounded surplus, we use the same disjoint-family estimate to isolate a subspace with nearly uniform sums after discarding $o(n^{r-2})$ columns. This loss is small enough to preserve a two-coordinate symmetry argument.

## 1. Models and two comparisons

Work over a fixed residue field $K$ of size $q$. The edge laws after projection satisfy the same character bound. Fix $n$ and use this bound in every smaller model. Choose any part $d$ and write $g=b-e_d$, where $e_d$ is the corresponding unit vector. List the $r-1$ part indices with multiplicities $g_j$, repeat this list periodically, and let $k(a)$ count occurrences in its first $a$ positions.

For part sizes $mb+k(a)$ let $F_m$ be the sum over all size-$m$ matchings of their weights times the squarefree monomial of their covered vertices, in the algebra with $x_i^2=0$. Let $\gamma(m,a)$ be the supremum of $\Pr(F_m=0)$ over the allowed independent laws. We need $\gamma(n-1,1)=o(1)$. Throughout the recurrence let $n/2\le m\le n$ and $1\le a\le n$. All parts have order $\Theta_b(n)$.

Fix a vertex $v$ of part $d$. Let $G=F_{m-1}$ on the remaining vertices, whose surplus is $k(a)+g$. Expose the weights away from $v$. Define
$$
u_L=x_LG,\qquad
P=\Pr\left(\sum_{L} X_{L\cup\{v\}}u_L=0\mid G\right),
$$
with $L$ of profile $g$ outside $v$. Write $N=\Theta_b(n^{r-1})$ for the number of these columns, and $x$ for their nonzero fraction. Vanishing of $F_m$ requires this sum to vanish. Index output coordinates by the omitted set $I$ of profile $k(a)$. Thus $[I]u_L$ is zero for $L\cap I\ne\varnothing$, and otherwise is the coefficient of $G$ omitting $I\cup L$.

Let $h$ be the next index in the periodic list. Choose a uniform set $S'$ of profile $g-e_h$ outside $v$, and let $D'$ be the conditional probability given $G$ that all $u_{S'\cup\{j\}}$ vanish as $j$ ranges over remaining vertices of part $h$. This means exactly that deleting $S'$ from $G$ gives zero. Indeed any surviving monomial of $G$ omits at least one further vertex of part $h$. Hence
$$
\mathbb E D'\le\gamma(m-1,a+1),\qquad 1-D'\le C_b n x. \tag{1}
$$
The second bound counts nonzero columns, since choosing $S'$ then $j$ gives a uniform column.

For a second comparison let $t$ be a part maximizing $k(a)_t$, and choose $f$ so $g-e_t-e_f\ge0$. This permits $f=t$. Choose uniformly a set $S$ of this last profile outside $v$, then a uniform ordered pair $l,l'$ of distinct remaining vertices of part $f$. On the vertices $i$ of part $t$ outside $v,S,l,l'$ write
$$
A_l(i)=x_S x_l x_i G,\qquad B(i)=A_l(i)-A_{l'}(i).
$$
Let $D$ be the probability given $G$ of $B(i)=B(j)$, averaging over these choices and two independent uniform available indices $i,j$. Then
$$
\mathbb E D\le\gamma(m-1,a)+O_b(1/n),\qquad D\ge 1-4x. \tag{2}
$$
Indeed when $i\ne j$, the collision says that after deleting $S$ and fusing both pairs $l,l'$ and $i,j$ the polynomial vanishes, by (2) of the main proof. The pairs are disjoint even when the parts coincide. The reductions preserve independence and the character bound, and remove profile $g$. For the second estimate, each of the four individual columns in the collision has uniform marginal by symmetry within parts.

## 2. When few columns are nonzero

Put $H=\epsilon N$, so $H/n\to\infty$. Each scalar functional on the column span composed with a fixed nontrivial field character gives an additive character, and this parametrizes all characters. For a uniform functional the expected number $Y$ of nonzero evaluations is $(1-1/q)Nx$. Fourier inversion gives $P\le\mathbb E e^{-\epsilon Y}$. Since $0\le Y\le Nx$, the chord bound for the exponential gives
$$
1-P\ge(1-1/q)(1-e^{-Hx})\ge c\min(Hx,1)
$$
for an absolute $c>0$. This also holds for $x=0$. Fix a sufficiently small constant $x_0>0$. From (1) and (2), for all $0<\beta\le\beta_0$ with a sufficiently small absolute $\beta_0>0$, whenever $x\le x_0$ we have
$$
P\le (1-\beta) D+\beta D'. \tag{3}
$$
Indeed the deficit of the right side from one is at most $4x+\beta\min(1,C_b n x)$. For $Hx\ge1$ choose $4x_0+\beta_0\le c$, and otherwise use $H/n\to\infty$.

## 3. Dense columns and disjoint independent sets

Assume $x>x_0$. If there are $J$ disjoint sets of column indices each giving $s$ independent columns, then
$$
P\le\left(q^{-1}+(1-q^{-1})e^{-\epsilon J}\right)^s. \tag{4}
$$
In the Fourier estimate keep just these columns, and apply Hölder with all exponents $J$ to the product over the sets. Within one set the evaluations of a uniform functional are independent uniform field elements.

There are at least $c_b n^{r-2}$ disjoint such sets of size $\lceil s/4\rceil$ for $s=k(a)_t+1$ (constants may depend on $x_0$). To see this, fix $S'$ as in (1) but with $h$ replaced by $t$. At least an $x_0$ fraction of these slices contain some nonzero column. In such a slice choose that column and a nonzero coordinate $I$. Its witness in $G$ omits $I$ and the column indices. Holding $S'$ fixed, the free index can be replaced by any of the $s$ omitted vertices of part $t$ outside $S'$ in this witness. The resulting columns are independent by testing against the corresponding omitted sets, since the off-diagonal entries are zero. Any column belongs to at most $g_t$ slices. If selected sets overlap, a greedy packing could lose a factor $s$. We avoid this by first coloring each vertex of part $t$ independently red or blue with equal probabilities. Require $S'$ to use red vertices in that part, and retain only blue free indices. For each predetermined witness the expected number retained conditional on the red requirement is $s/2$, so with probability at least $1/3$ at least $s/4$ are retained. The red requirement has probability $2^{1-g_t}$. Thus one coloring gives $\Omega_b(n^{r-2})$ slices with at least $s/4$ independent columns each. These retained sets are disjoint because each column has a unique blue vertex in part $t$.

Apply (4) with $\lceil s/4\rceil$ columns per set. This suffices since $s\ge a/(r-1)$ and $\epsilon n^{r-2}\to\infty$. We obtain uniformly in $a$
$$
P\le e^{-c_b' a}\qquad (x>x_0). \tag{5}
$$

## 4. A strict comparison for low rank

Still suppose $x>x_0$. We prove the uniform comparison
$$
D\ge P+c_1 P^2-o(1) \tag{6}
$$
for some $c_1>0$. It is enough to work on $P\ge\delta$ for each fixed $\delta>0$, with $c_1$ independent of $\delta$, since below this range the positive part of $P+c_1P^2-D$ is at most $\delta+c_1\delta^2$.

Choose $s_0$ so $2^{-s_0}<\delta/2$, and let $J=\lceil(n^{r-2}/\epsilon)^{1/2}\rceil$. Then $J=o(n^{r-2})$ and $\epsilon J\to\infty$. By (4) there cannot be $J$ disjoint independent sets of size $s_0$ for large $n$. Remove such sets greedily until none remain. Fewer than $Js_0$ columns were removed, and the remaining span has dimension below $s_0$. While some hyperplane in the current span misses fewer than $J$ remaining columns, remove these missed columns and shrink the span. In all we removed $o(n^{r-2})$ columns. Call the final span $W$, with $w=\dim W$. Since $x>x_0$, it is nonzero. Each nontrivial character on $W$ has bias at most $e^{-\epsilon J}$ on the retained sum. Thus with $u=q^{-w}$ we have
$$
P\le u+o(1).
$$

Fix an omitted coordinate $I$ nonzero on $W$ and $i_0\in I$ of part $t$. For random $S,l,l'$ as in (2), we can evaluate $A_l(i_0)$ and $A_{l'}(i_0)$ except with probability $O_b(1/n)$ due to coincidences. Each column so evaluated is marginally uniform over columns containing $i_0$, conditional on no coincidences, by symmetry. There are $\Theta_b(n^{r-2})$ such columns, so each belongs to $W$ with probability $1-o(1)$. For clarity, first choose $l,l'$ independently with replacement outside $S,v$ and excluding $i_0$, on the event $i_0\notin S$. Given $S$, the probability they give equal labels $A_l(i_0)=A_{l'}(i_0)$ in $W$ is at least $u$ times the squared fraction of labels in $W$. Averaging, restoring distinctness and the original sampling at cost $O_b(1/n)$ gives equality with probability at least $u-o(1)$.

On this equality event every $B(i)$ lies in $\ker[I]$. Indeed for $i\notin I$,
$$
[I]A_l(i)=[(I\setminus\{i_0\})\cup\{i\}]A_l(i_0),
$$
by extracting the same coefficient of $G$ or two zeros from overlap, and for $i\in I$ the left side vanishes. The same holds for $l'$. Let $\theta$ be the fraction of $i$ with both columns in $W$. Its expectation is $1-o(1)$ by uniform marginals. The collision probability given $S,l,l'$ is at least $u\theta^2$ by Cauchy–Schwarz, and at least $qu\theta^2$ on the equality event since $W\cap\ker[I]$ is a proper hyperplane of $W$. Therefore
$$
D\ge u+(q-1)u^2-o(1),
$$
proving (6), for instance with $c_1=1/2$.

## 5. Iteration and completion

Fix a large constant $A$, and choose $0<\beta\le\min(\beta_0,1/2)$. Put $\beta_a=\beta$ for $a\le A$ and $\beta_a=\beta_0$ for $a>A$. Equations (1)–(6) imply
$$
\gamma(m,a)\le(1-\beta_a)\gamma(m-1,a)+\beta_a\gamma(m-1,a+1)
+O_b(1/n)+
\begin{cases}
C\beta^2+o(1)&a\le A,\\
e^{-c_b'a}&a>A.
\end{cases} \tag{7}
$$
For small $a$ and dense columns use $(1-\beta)(P+c_1P^2)\ge P-C\beta^2$ by completing the square. For large $a$ and dense columns the additive term alone bounds $P$. For few nonzero columns use (3).

For a terminal bound, any nonzero witness monomial of $G$ gives at least
$$
\prod_j\binom{k(a)_j+g_j}{g_j}\ge c_b''a^{r-1}
$$
independent columns by taking every possible $L$ inside its omitted set and testing the corresponding complementary coordinates. The inequality follows from the periodic list. Each atom of an input is at most $1-\epsilon/2$ by Fourier inversion. If $G=0$, deleting any fixed set of profile $g$ also gives zero. Consequently for every $m\ge1$ pivoting and deletion give
$$
\gamma(m,a)\le\gamma(m-1,a)+\exp(-c_b''\epsilon a^{r-1}/2).
$$
The rank and deletion argument needs no lower bound on $m$. Since $F_0=1$, the terminal bound is $n\exp(-c_b''\epsilon a^{r-1}/2)$ for $m\le n$.

Start (7) at $(n-1,1)$, stopping when $a$ reaches
$$
L=\left\lceil(8\log n/(c_b''\epsilon))^{1/(r-1)}\right\rceil=o(n),
$$
or after $\lfloor n/3\rfloor$ steps. The weights in (7) describe a process increasing $a$ by one with probability $\beta_a$ at each step. The expected number of visits to each $a<L$ is at most $1/\beta_a$. Thus with $A,\beta$ fixed, the expected time to reach $L$ is $o(n)$ and the probability of timing out is $o(1)$ by Markov's inequality. The terminal contribution and accumulated $O_b(1/n)$ errors vanish. We get
$$
\limsup_n\gamma(n-1,1)\le CA\beta+\beta_0^{-1}\sum_{a>A} e^{-c_b'a}.
$$
First send $\beta$ to zero and then $A$ to infinity.

Finally take a nontrivial additive character $\chi$ of $R$ and choose a maximal ideal containing $\{z:\chi(zy)=1\text{ for every }y\in R\}$. Use its residue field above. Expose all weights except at one vertex $v$ of part $d$. Expansion at $v$ is a linear form in the remaining weights. For each fixed set of profile $g-e_t$ outside $v$, where $t$ is the first index of the periodic list, the coefficients extending this set by one vertex are exactly the coordinates of $F_{n-1}$ after deleting this set and $v$. Their reductions all vanish with probability at most $\gamma(n-1,1)=o(1)$. By averaging and Markov's inequality, with probability $1-o(1)$ at least half the sets yield a nonzero reduced coefficient. Each coefficient accounts for at most $g_t$ sets, giving $\Omega_b(n^{r-2})$ coefficients outside the maximal ideal. Each induces a nontrivial character on its weight. The conditional bias is therefore at most $\exp(-\Omega_b(\epsilon n^{r-2}))=o(1)$. Fourier inversion on the fixed ring completes the proof.

## Scope of the literature check

The field-matrix antecedents are [Sun, Yang and Zeng](https://arxiv.org/abs/2608.06391) and [Hunter, Kwan and Sauermann](https://arxiv.org/abs/2603.15856), as discussed in the main proof. An arXiv search for random tensor permanents also returned [arXiv:2505.07000](https://arxiv.org/abs/2505.07000), whose abstract concerns approximation for complex random tensors. Searches for parity and modular counts of perfect matchings in random hypergraphs on arXiv and the web and checks of the Kiwi and solved-conjectures listings did not identify this sparse theorem. These checks do not establish priority.
