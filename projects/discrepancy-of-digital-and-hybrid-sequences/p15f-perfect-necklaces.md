# Sharp discrepancy for every binary nested perfect construction

Write $x_i=\{p^i\alpha\}$ and
$$
 ND_N^*=\sup_{0\le y\le1}|\#\{0\le i<N:x_i<y\}-Ny|.
$$

**Theorem.** Suppose the binary digits of $\alpha$ are formed by concatenating arbitrary $(m,m)$-nested perfect necklaces for $m=1,2,4,8,\ldots$. Then for $p=2$
$$
 0<c_p\le\limsup_{N\to\infty}\frac{ND_N^*}{(\log N)^2}\le C_p<\infty .
$$
For each prime $p$, the same result holds in base $p$ with $m=1,p,p^2,\ldots$ provided the nested perfect necklaces satisfy the difference condition below. This includes all affine necklaces.

Consequently [Becher and Carton's 2018 bound, Theorem 1](https://arxiv.org/abs/1805.03713), generalizing [Levin (1999)](https://doi.org/10.4064/aa-88-2-99-111), is sharp for every member of their binary family. [Hofer and Larcher, Theorem 5](https://epub.jku.at/obvulioa/content/titleinfo/10338080/full.pdf) obtained the lower bound for Levin's special prime-base choice. We resolve their Remark 5 conjecture in base two and for the entire affine family in prime bases. The general case of arbitrary nested perfect necklaces in higher bases and the unrestricted best-discrepancy question remain open here.

## 1. Words and differences

A block consists of $p^m$ consecutive words $X(n)$ of length $m$, numbered $0\le n<p^m$. At each $1\le h\le m$, every aligned group of $p^h$ consecutive words (starting at a multiple of $p^h$) is perfect. That is, for each fixed offset $0\le i<m$, the $h$ digits starting at offset $i$ in the words of the group run through all $p^h$ possibilities once, reading the group cyclically. This is the definition of nested perfection. In the actual digit stream only the last start may differ at each of the fewer than $h$ offsets crossing a word boundary. We work with expansions not ending in all digits $p-1$, automatic for this concatenation.

It follows that each aligned group contributes absolute counting error at most $2m$ for any threshold, by allowing one prefix equality and one cyclic correction per offset. Singletons satisfy the same bound. Earlier complete blocks give total error $O_p(m)$. An initial segment of the current block splits by base-$p$ expansion into at most $(p-1)m+1$ aligned groups and fewer than $m$ leftover positions. Since the preceding block has $(m/p)p^{m/p}$ digits for $m>1$, this proves the upper bound.

Let $D$ be forward difference over $\mathbb F_p$, shortening a string by one. Our **difference condition** is that $D^h X(n)$ is constant as $n$ varies within each aligned group of $p^h$ words. This trivially holds at $h=0$. If it holds at $h-1$, then at each position $i\le m-h$ the coordinate $(D^{h-1} X(n))_i$ takes distinct values on the $p$ child groups of each group of $p^h$ words. Indeed it is a nonzero linear functional of $h$ successive digits, hence perfectly balanced over the group, and constant on each child. When $p=2$ these two strings must therefore differ by the string of all ones. Taking another difference proves the condition at $h$ by induction.

For general prime $p$ assume the condition. The preceding argument implies that the digits $b_j=(D^j X(n))_0$, $0\le j<m$, are in triangular correspondence with the ordinary base-$p$ digits $n_j$ of $n=\sum_j n_jp^j$. Given $n_{m-1},\ldots,n_{j+1}$, choosing $n_j$ determines $b_j$ bijectively and independently of the lower digits. Also
$$
 X_i(n)=\sum_{j=0}^i\binom ij b_j\pmod p,
$$
by expanding the forward shift as $1+D$.

## 2. Choosing an endpoint

Fix an integer $l$ with $(p-1)p^{-l}\le1/(16p)$, then a fixed power $R$ of $p$ with $R>32p(l+1)$. Choose $H=m/p^c$ with $c$ a sufficiently large fixed integer. For large $m$ we have $R\mid H$, $2H<m$. Consider all multiples $h$ of $R$ in $[H+l,2H)$. Choose the digits of $n$ from high to low. Prescribe
$$
 n_{h-1}=\cdots=n_{h-l}=
 \begin{cases}
 0& n_h>0,\\
 p-1& n_h=0
 \end{cases}
$$
at the $l$ steps below each such $h$. At every other step prescribe $b_j=0$. Triangularity permits this choice, with disjoint groups of prescriptions.

Every nonzero $b_j$ has $j\bmod R\ge R-l$. Hence $X_i(n)=0$ whenever $i\bmod R<R-l$, since $(1+x)^i=(1+x)^{i\bmod R}(1+x^R)^{\lfloor i/R\rfloor}$ modulo $p$. As $D^R$ is the shift by $R$ minus the identity, we have
$$
 (D^h X(n))_i=0
 \quad\text{for every candidate }h,\quad i+h<m,\quad i\bmod R<R-l . \tag{1}
$$

Choose the larger of the two sets of candidate indices with $n_h>0$ and $n_h=0$, breaking ties arbitrarily. Denote the selected set by $\mathcal H$, so $|\mathcal H|\ge H/(4R)$. Choose a threshold $y$ with fractional digits $Y_0,Y_1,\ldots$ equal to $p-1$ precisely at $h$ and $h-H$ for $h\in\mathcal H$, and zero elsewhere. The initial two copies give
$$
 (D^h Y)_0=0\qquad(H\le h<2H), \tag{2}
$$
since $D^H$ is the shift by $H$ minus the identity.

## 3. Counting

In the aligned group of $p^{2H}$ words containing $n$, take all words strictly before the aligned subgroup of $p^H$ containing $n$ if the selected candidates satisfy $n_h>0$, and all words strictly after that subgroup otherwise. Either way we have a contiguous interval. Its base-$p$ decomposition uses, for each $H\le h<2H$, exactly $a_h=n_h$ groups of $p^h$ words in the first case, or $a_h=p-1-n_h$ in the second. They consist of the words $X(n')$ with $n'$ agreeing with $n$ above digit $h$, digit $h$ strictly smaller or strictly larger respectively, and the lower digits free. In particular $a_h\ge1$ at selected indices, and $a_{h-1}=\cdots=a_{h-l}=0$ just below them.

At each offset $i$ in such a group all $h$-digit prefixes strictly below the first $h$ digits of $y$ give hits. Consequently the excess of hits over $p^h y$ is at least $-y_h$ where $y_h=\{p^h y\}$, with a possible further loss of one for $i+h>m$.

For $h\in\mathcal H$ and $i$ as in (1), the unique word $X(n')$ matching the first $h$ digits of $y$ at $i$ gives an additional hit. Indeed the distinctness on child groups proved in §1 gives
$$
 (D^h X(n'))_i\ne(D^h X(n))_i=0.
$$
Since $(D^hY)_0=0$ and all earlier digits agree, the next digit differs from $Y_h=p-1$. It must therefore be smaller.

There are at least $m(1-l/R)-2H$ such offsets per selected group, and $y_h\le(p-1)/p+p^{-R}$ there. At the other levels
$$
 \sum_{\substack{H\le h<2H\\h\notin\mathcal H}}a_h y_h\le |\mathcal H|(p-1)p^{-l}.
$$
Indeed each $Y_j=p-1$ with $j\ge H$ contributes only for $h\le j-l-1$ because of the forced zeros and exclusion of $j$, and summing $(p-1)^2 p^{-(j-h+1)}$ gives the bound.

Since $a_h\ge1$ for selected levels and each selected group's gain before boundary losses is positive, the total excess on this interval of starting positions is at least
$$
 |\mathcal H|m\left(1/p-l/R-2H/m-p^{-R}-(p-1)p^{-l}\right)
 - 2(p-1)H^2 .
$$
Choose $c$ so large that $2H/m\le1/(16p)$ and $2(p-1)H^2\le |\mathcal H|m/(8p)$ using $|\mathcal H|\ge H/(4R)$. This yields $\gg_p m^2$.

At least one prefix ending at the two interval boundaries has absolute discrepancy $\gg_p m^2$. Both lengths tend to infinity and are $O_p(mp^m)$ in the infinite concatenation, proving the theorem.

## 4. Verification for the affine family

Write $m=p^a$. The necklace consists of $p^m$ consecutive words $X(n)$ of length $m$, in order $0\le n<p^m$. With the usual base-$p$ digits $n=\sum_{j=0}^{m-1}n_j p^j$, put
$$
 X_i(n)=z_i+\sum_{j=0}^{m-1}u_j n_j C_j(i),\qquad
 C_j(i)=\binom{i+j-\eta_j}{j}\pmod p,\qquad 0\le i<m.
$$
Here $z$ is arbitrary, $u_j\in\mathbb F_p^\times$, $\eta_0=0$ and $\eta_{j+1}-\eta_j\in\{0,1\}$. All digit operations in such identities are in $\mathbb F_p$, with representatives $0,\ldots,p-1$ for comparisons.

Extend $C_j$ periodically to integer arguments. This agrees with generalized binomial coefficients for negative arguments, by taking coefficients of $(1+x)^{i+j-\eta_j}$ and using $(1+x)^m=1+x^m$ in characteristic $p$. Let $T$ denote forward shift and $D=T-1$. Pascal's identity gives
$$
 D^h C_j=0\quad(j<h),\qquad D^h C_h=1 . \tag{3}
$$
In particular on any $h$ consecutive rows, the first $h$ columns are independent by taking differences of orders $0,\ldots,h-1$ at the first row.

The columns vanish on the nested integer intervals
$$
 B_j=[\eta_j-j,\eta_j)\cap\mathbb Z,\qquad C_j|_{B_j}=0.
$$
Extend $\eta_m=\eta_{m-1}$. These intervals add one endpoint at a time until $B_m$ represents all residues modulo $m$. Let $e_h$ be the new endpoint in $B_{h+1}\setminus B_h$. Given an output word $X=X(n)$ we can recover $n_h$ successively from $X_{e_h}$ (indices reduced modulo $m$). Indeed $C_j(e_h)=0$ for $j>h$ and $C_h(e_h)$ is $1$ or $(-1)^h$. Thus at stage $h$ we may prescribe **either** the output digit at $e_h$ **or** the input digit $n_h$, regardless of all earlier choices.

We give the nested perfect property and its proof for completeness. In any aligned group of $p^h$ consecutive words (starting at a multiple of $p^h$), the $h$ digits at any fixed offset $0\le i<m$ run over all $p^h$ words once, when read cyclically within this group. If read in the full digit stream, at most one starting position per offset changes. At offsets with $i+h\le m$ there is no change, and the assertion there follows directly from (3), since the top $m-h$ input digits are fixed.

At a crossing offset put $r=m-i<h$. View the readout as rows $[-r,h-r)$, negative indices from the current word and nonnegative ones from its successor, with the successor taken cyclically inside the group. The successor has the same high digits and its lower $h$ digits encode the current lower part plus one modulo $p^h$. For $j=0,1,\ldots,h-1$ while $e_j$ lies in this readout, recover the current input digit $n_j$ from row $e_j$. Only digits through $j$ enter that row, with nonzero coefficient at $j$, and the carry to digit $j$ in the successor is known.

If $e_j$ first falls outside the readout, the rows $B_j$ already include the entire negative or the entire nonnegative side, since $e_j$ extends that interval by one. All remaining rows therefore come from a single word. On columns $j,\ldots,h-1$ these remaining rows form an invertible square matrix, since the full readout matrix on the first $h$ columns is invertible by (3) and the removed rows vanish on those columns. Solve for the missing digits of that word, subtracting one modulo $p^h$ from its lower part if it is the successor. Thus the readout uniquely determines the current word, proving the property.

Finally, on any aligned group of $p^h$ words, only input digits with $j<h$ vary. Thus (3) of this section gives the difference condition immediately.

See the [earlier results and source comparison](supporting/necklaces/sources.md).
