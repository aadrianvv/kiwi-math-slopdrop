# Further high bits of the ordinary matching count

Use the notation of the [hafnian proof](../../p14b-graph-matchings.md). Fix an even nullity $d\ge4$ and a value of the four-form $T$ in a uniform ordered kernel basis. The following limits hold after conditioning on these data.

* For $d=4s$, if $F_{s-1}(T)\ne0$, then $P/2^s$ is asymptotically uniform within its prescribed parity $F_s(T)$ modulo every fixed power of two.
* For $d=4s+2$, if $F_{s-1}(T)\ne0$, then $P/2^{s+1}$ is asymptotically uniform modulo every fixed power of two.

In particular the uniformity at nullity six in the table persists for all fixed higher powers, including on the exceptional event $T=0$. These conclusions make no claim for higher digits when $F_{s-1}(T)=0$.

## Nullity $4s$

Use the final-vertex model of §4, permuting labels before imposing the last-label requirement so that $F_{s-1}(T^0)\ne0$. All integer cofactors $w_i$ are divisible by $2^s$ by the nullity bound after deletion. Put $z_i=w_i/2^s\bmod2$. Expanding $F_s(T)$ at the last index and applying (4) gives
$$
 Bz=\sum_{|I|=3} (F_{s-1}(T^0))_{[d-1]\setminus I}Z_I(B)
$$
by equality of linear functions of $x$ for every $x$. This is a nonempty sum of triple labels. Thus the proof of dense support for $z$ in the nullity-four case applies unchanged by §3. Mixing with the indicator of the prescribed $T$ gives the result.

## Nullity $4s+2$

The case $F_s(T)\ne0$ was proved in §4. Assume $F_s(T)=0$ and again relabel so $F_{s-1}(T^0)\ne0$. Then every $w_i$ is divisible by $2^{s+1}$ by (5). We prove that $z_i=w_i/2^{s+1}\bmod2$ has positive support density with probability tending to one on the prescribed event. Mixing with the indicator of $T$ will give all higher characters. The parity character is already controlled by §3.

Below $B$ has radical basis $u_1,\ldots,u_{d-1}$. On its ambient space fix a projection $\pi$ onto $W_B=\operatorname{im}B$ along a complement chosen from that radical alone. For any triple $I$ in $[d-1]$ put $Z_I=Z_I(B)$ and let $g_I$ be the vector representing the functional
$$
 w\longmapsto B'_B(Z_I,w)=B_B(\pi Z_I,\pi w)
$$
where $B_B$ is the inverse pairing on $W_B$. Equivalently $Bg_I=\pi Z_I$ and $g_I$ vanishes by dot product on the kernel of $\pi$.

In (3) for $A$, choose its extended pairing to evaluate the first $N-1$ coordinates by $B'_B$ and ignore the last coordinate. Indeed $\operatorname{im}A$ consists of vectors $(w,x\cdot w)$ with $w\in W_B$, and its inverse pairing agrees under this identification with $B_B$. The first $N-1$ coordinates of an ordinary triple label of $A$ are $Z_I$. For a label involving the last index, say $\{i,j,d\}$, these coordinates are
$$
 x\odot Y_{ij}+u_i\odot B(u_j\odot x)+u_j\odot B(u_i\odot x),
 \qquad Y_{ij}=B(u_i\odot u_j).
$$
Hence on the affine set of $x$ corresponding to the prescribed $T$, equation (3) says that
$x\cdot Bz$ is constant plus $x\cdot L$, where
$$
 L=\sum_{I,i<j} c_{Iij}\big(
 Y_{ij}\odot g_I+u_j\odot B(u_i\odot g_I)+u_i\odot B(u_j\odot g_I)\big).
$$
Here $I$ runs over triples disjoint from $i,j$, and $c_{Iij}$ is the entry of $F_{s-1}(T^0)$ on the complement of $I\cup\{i,j\}$ in $[d-1]$. At least one coefficient is nonzero. Since the affine conditions are (4), whenever the set is nonempty we obtain
$$
 Bz+L\in\operatorname{span}\{Z_I\}.                                \tag{6}
$$

We show that with high probability no low-weight $z$ satisfies (6). First expose the columns $Y_{ij}$. By §3, the $\pi Z_I$ are independent modulo their span $H=\operatorname{span}\{Y_{ij}\}$, with probability tending to one. Given typical exposed data, the tuple $(g_I)_I$ has a distribution bounded by a constant times the law of independent uniform ambient vectors. To see this, the inverse pairing is uniform alternating with the rows on $H$ prescribed and with nonsingularity imposed. In a basis extending a basis of $H$ by the $\pi Z_I$ and then arbitrarily, the latter rows are free binary entries except for a bounded number of constraints from alternation and the prescribed rows. Passing to representatives annihilating the kernel of $\pi$ imposes only bounded codimension. Nonsingularity conditioning costs at most a constant by §3.

Consequently, with high probability the vectors $u_i\odot g_I$ for all $i,I$ are independent modulo the span of all $g_I$, all $u_i$ and all $u_i\odot u_j$. Indeed, a dependence gives some $g_I$ a nonconstant affine multiplier in the column labels of the $u_i$. Its support has size at least $(N-1)/3$ for typical kernel labels. The probability bound for independent ambient vectors is exponentially small, and only boundedly many relations must be tested.

Now expose the $g_I$ themselves. This prescribes exactly the extra linear column constraints $Bg_I=\pi Z_I$, because the representatives are uniquely determined by these equalities and the fixed complement. Conditional on the exposed data, $B$ on its quotient is uniform nonsingular alternating with only a bounded number of prescribed rows. Its columns at the classes of $u_i\odot g_I$ therefore have law bounded by a constant times independent uniform ambient vectors, by the same basis argument.

For a fixed candidate vector $z$, include $Bz$ as an extra column if the class of $z$ is independent modulo the already listed columns' arguments. Otherwise $Bz$ is a fixed vector plus a binary linear combination of the random columns just described. Either way in $Bz+L$ the coefficient of a column $B(u_i\odot g_I)$ with some $c_{Iij}\ne0$ is a nonconstant affine function of the kernel labels, since the coefficient of $u_j$ is one (extend the coefficients symmetrically in $i,j$). Thus the chance of (6) is $O_d(2^{-(N-1)/3})$, by testing the boundedly many possible right sides. This argument conditions only on the previously exposed column data of $B$, and not on $x$ or on the final four-form entries. A union bound over vectors of weight below a small fixed fraction of $N$ proves the assertion. This completes the high-bit argument.
