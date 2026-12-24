# Cross-product inequalities for posets with pendant blocks on a marked chain

## 1. Statement and scope

For a finite poset $P$, a linear extension is an order-preserving bijection $L:P\longrightarrow[|P|]$. For three distinct marked elements $x,y,z$, let $F(k,\ell)$ count the extensions with $L(y)-L(x)=k$ and $L(z)-L(y)=\ell$. [Brightwell–Felsner–Trotter, Order 12 (1995), 327–349, Conjecture 3.1, p. 335](https://trotter.math.gatech.edu/papers/97.pdf#page=9) ask for
$
 F(k,\ell)F(k+1,\ell+1)\le F(k,\ell+1)F(k+1,\ell)
$
for every finite poset and $k,\ell\ge1$. Their Theorem 3.2 treats $k=\ell=1$. [Chan–Pak–Panova, Trans. AMS 375 (2022), 5923–5961](https://arxiv.org/pdf/2104.09009#page=2), Theorem 1.6 in the linked arXiv version (published Theorem 3.3), prove the full rectangular inequality $F(k,\ell)F(k',\ell')\le F(k,\ell')F(k',\ell)$ for $k<k'$, $\ell<\ell'$ for all width-two posets (their generalized Conjecture 1.5). The result here permits unbounded width, but restricts the relative position of the marks and the manner in which other vertices attach to their chain. It makes no claim for arbitrary triples in a forest.

**Theorem.** Start with an arbitrary finite poset $P_0$ containing a designated element $v_0$. Append a chain $v_0<v_1<\cdots<v_D$ with $D\ge2$. Let $U_0,\ldots,U_D$ be arbitrary, possibly empty finite posets on disjoint new ground sets. Impose $v_j<u$ for every $u\in U_j$, and impose no further orders except the internal orders of $P_0,U_j$ and the transitive consequences of the stated relations. For marks $x=v_0,\ y=v_d,\ z=v_D$ with $0<d<D$, all ordered $2\times2$ minors of the matrix $(F(k,\ell))_{k,\ell\ge1}$ are nonpositive. The same holds for the reversed comparable marks in the dual poset.

In particular, this proves the generalized cross-product inequality for all increasing comparable triples in any forest ordered by ancestry, and by duality all increasing comparable triples in a forest ordered with roots maximal. In the ancestry case choose the full cover path $x=v_0<\cdots<v_d=y<\cdots<v_D=z$; $U_j$ consists of all side children and their descendants off the path (all strict descendants for $j=D$); $P_0$ is what remains, including $x$. The arbitrary pendant blocks and seed of the theorem need not themselves have forest cover graphs: for example $U_D$ can be an arbitrarily wide diamond or arbitrary finite poset, even if the seed has complicated comparabilities involving $x$.

The proof uses [Stanley, JCTA 31 (1981), 56–65, Theorem 3.1](https://math.mit.edu/~rstan/pubs/pubfiles/48.pdf#page=7) for the single-position rank log-concavity in the arbitrary seed. Targeted literature searches and direct default-branch searches of 1337isnot1337/solved-conjectures and aadrianvv/kiwi-math-slopdrop did not identify the pendant-block/comparable-forest theorem. For the original question, the width-two proof and the $k=\ell=1$ results are antecedents, not consequences claimed here as new. The [Chan–Pak order-preserving-map analogue](https://www.math.ucla.edu/~pak/papers/AlphaBet12.pdf#page=18), Pacific J. Math. 323 (2023), 223–252, Theorem 10.1 and Remark 10.2, has adjacent-gap inequalities for $P$-partitions, not for bijective linear extensions. [Chan–Pak–Panova, Canadian J. Math.](https://doi.org/10.4153/S0008414X24000087), Theorems 1.2 and 1.6 and Section 7.2, give a weaker quantitative bound for the original CPC and refute the *signed-gap* generalized statement in width three. Their refutation has a negative first gap after permuting the marks; the present theorem is a positive-gap statement on the stated comparable class.

## 2. Fixed spine labels

Set $n=|P|$, $u_j=|U_j|$, and $R_j=(D-j)+\sum_{i>j}u_i$. Use the convention $\binom{a}{b}=0$ for $a<b$ or $a<0$, with $b$ a nonnegative integer. Define
$
 q_j(t)=\binom{t-R_j}{u_j},\qquad
 E(i)=\#\{L_0\in\mathcal L(P_0):L_0(v_0)=i\},\qquad
 C=\prod_{j=0}^D e(U_j).
$
Here $e(U_j)$ is the number of its linear extensions, including 1 when empty; $E$ is extended by zero outside its rank range.

For fixed $1\le t_0<\cdots<t_D\le n$, the number of extensions of $P$ with $L(v_j)=t_j$ is
$
 C\,E(t_0)\prod_{j=0}^D q_j(n-t_j). \tag{1}
$
Indeed, choose slots for the blocks $U_D,U_{D-1},\ldots,U_0$, in that order. All $R_j$ later spine slots and already assigned later block slots are strictly after $t_j$, so exactly $n-t_j-R_j$ positions after $t_j$ remain eligible for $U_j$. There are no other cross-block restrictions to impose. Having chosen the slots, choose each internal extension independently. All vertices not in $P_0$ occur after $v_0$, so in filling the slots of $P_0$ the rank of $v_0$ internally is its actual rank $t_0$. This proves the exact product, including impossible cases.

Each sequence $q_j$ is log-concave with interval support: on its positive range its forward successive ratio is $(t+1-R_j)/(t+1-R_j-u_j)$, nonincreasing in $t$; the case $u_j=0$ is constant on its support. The same log-concavity for $E$ is Stanley's theorem. It has interval support: the graph of linear extensions is connected by adjacent swaps of incomparable elements (move the desired next position to the front, one safe swap at a time), and a marked rank changes by at most one along each swap.

## 3. Opposite signs of the two gap kernels

Call a nonnegative matrix $+$ if its ordered $2\times2$ minors are nonnegative, and $-$ if they are nonpositive. Pointwise products of matrices of the same sign have that sign (multiply the minor inequalities). Matrix multiplication multiplies these signs by the two-row Cauchy–Binet formula. For any interval-supported log-concave nonnegative sequence $f$, the kernel $f(a-b)$ is $+$ and $f(a+b)$ is $-$, in increasing orders of $a,b$. This follows by comparing successive ratios on the positive support and extending by zero: the two intermediate arguments in the minor have product at least that at the two outer arguments, and the latter cannot both be positive when an intermediate value is zero. The incidence kernel $J(t,h)=\mathbf1_{\{t<h\}}$ is $+$: for any increasing pair of rows its ones in the second row start no earlier than those in the first, and all row supports are suffix intervals.

Put $M=n-t_d$. For $k=t_d-t_0$ and $\ell=t_D-t_d$, define
$
 \begin{aligned}
 A(k,M)&=E(n-M-k)q_0(M+k)
     \sum_{1\le a_1<\cdots<a_{d-1}<k}
          \prod_{j=1}^{d-1}q_{d-j}(M+a_j),\\
 B(M,\ell)&=q_d(M) q_D(M-\ell)
     \sum_{1\le b_1<\cdots<b_{D-d-1}<\ell}
          \prod_{j=1}^{D-d-1}q_{d+j}(M-b_j).
 \end{aligned} \tag{2}
$
An empty sum of ordered variables is the contribution 1. The $a_j$ are the left interior labels measured backwards from $t_d$, and the $b_j$ the right interior labels measured forwards. Range $0\le M\le n$ suffices. Equation (1) gives
$
 F(k,\ell)= C\sum_{M=0}^n A(k,M)B(M,\ell). \tag{3}
$
There is no extraneous term: a nonzero summand forces $t_0=n-M-k\ge1$ by $E$, and $t_D=n-M+\ell\le n$ by $q_D$, and the ordered offset constraints force all intermediate labels strictly between these endpoints.

For clarity, an ordered prefix sum of $p$ factors $f_j(M,h_j)$ with $1\le h_1<\cdots<h_p<h$ is obtained from the constant-one matrix $S_0(M,h)=1$ by $S_j=(S_{j-1}\cdot f_j)J$, where the dot denotes pointwise multiplication and the last product is matrix multiplication; indices are the positive offsets, truncated at $n$. Thus if all $f_j$ are $+$, every $S_j$ is $+$; if all are $-$, every $S_j$ is $-$. This includes $p=0$, since the constant-one matrix has zero minors.

In the left sum in (2) use $f_j(M,a)=q_{d-j}(M+a)$, all of sign $-$, and then transpose to row order $k$, column order $M$. The outside factor $E(n-(M+k))q_0(M+k)$ is the sum-argument kernel of a log-concave interval-supported product sequence and is also $-$. Hence $A$ is $-$. In the right sum use $f_j(M,b)=q_{d+j}(M-b)$, all $+$; the factors $q_D(M-\ell)$ and the nonnegative row scaling $q_d(M)$ keep that sign. Hence $B$ is $+$. Equation (3) now has sign $-$, proving the theorem. Reversing all extension ranks, and swapping the first and third marks, simply transposes the gap matrix and preserves the conclusion.

## 4. Independent integer diagnostic

`cpc-rooted-forest-verify.js` exhausts every naturally parent-labeled rooted forest on at most 7 vertices: at vertex $i$, an earlier vertex or no parent is allowed. Every unlabeled rooted forest has some such labeling. It directly enumerates extensions, checks the pruned-chain formula (1) summed on every comparable marked triple against those counts, and checks all ordered gap minors. The $n=7$ run includes 5,040 arrays, 14,876 marked triples, and 6,560,316 checked minors. This is a finite diagnostic, not an ingredient in the proof.
