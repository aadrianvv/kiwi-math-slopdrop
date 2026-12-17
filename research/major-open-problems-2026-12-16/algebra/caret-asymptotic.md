# Asymptotic resolution of the caret tensor-square conjecture

**Theorem.** For every integer $k\ge10^{18}$, the ordinary complex tensor square of the caret
$$
 \gamma_k=(3k-1,3k-3,\ldots,k+1,k,k-1,k-1,\ldots,1,1)
$$
contains every irreducible representation of $S_{3k^2}$.

This proves [Pak–Panova–Vallejo, Conjecture 3.2](https://arxiv.org/pdf/1304.0738#page=6) for all sufficiently large orders, not yet for every order. The threshold is chosen for elementary estimates and is not intended for direct finite verification. The companion [A linear Durfee range for the caret tensor-square conjecture](caret-linear.md) is part of the proof: use its §§1–3 for $k\ge6r+10$, where $r$ is the target Durfee size; use its §1 for notation, semigroup and cyclic cutting throughout. No rectangular-range result is needed. The input on the cyclic staircase is [OpenAI, Theorem 3.1](https://mathcommunity.github.io/oai-math-revised/papers/A-Cyclic-Polytabloid-Proof-of-Saxls-Conjecture-September-24-2026/paper.pdf#page=7), equivalently [Slonim, Lemma 1.2](https://arxiv.org/pdf/2612.02906#page=2).

## 1. A narrow constituent by a quadratic Casimir estimate

For a diagram $D=(\ell_1,\ldots,\ell_a)$ of size $n$ and height $a$, set $\Delta=\ell_1-\ell_a$. Its reflected cyclic module $W(D)$ contains some $S^\nu$ with
$$
 \ell(\nu)\le a^2,\qquad
 \nu_1\le n/a^2+2a\Delta+\sqrt{(a^2+2a)n}. \tag{1}
$$

To prove this, use the standard tensor realization of a polytabloid: in $(\mathbb C^a)^{\otimes n}$ a tabloid is the word whose letter at a position is its row, and column alternation gives independent alternating tensors in each column, on the initial basis letters of that column's height. Normalize both polytabloids to unit length. Their product, paired position by position, is a unit vector $v$ in $E^{\otimes n}$ for $E=\mathbb C^a\otimes\mathbb C^a$, of dimension $D_0=a^2$. The argument in fact allows any two fillings.

For the matrix units of $E$ put $J_{ij}=\sum_{t=1}^n(e_{ij})^{(t)}$, where the superscript means acting only in that tensor position. Then
$$
 K=\sum_{i,j}J_{ij}J_{ji}=D_0 n I+\sum_{t\ne u}\operatorname{Swap}_{tu}.
$$
The second sum is over ordered pairs and is central in the position-permutation algebra, so $K$ acts by a scalar on each isotypic component. By Schur–Weyl, only $\ell(\nu)\le D_0$ occur, and on a highest weight vector of type $\nu$ the diagonal terms give $\sum_i\nu_i^2$ since the weight is $\nu$. All other terms are positive semidefinite because $J_{ij}^*=J_{ji}$. Thus the scalar is at least $\sum_i\nu_i^2$.

Let $R_t$ be the one-position reduced density matrix of $v$: it is characterized by $\operatorname{tr}(R_t A)=\langle v,A^{(t)}v\rangle$ for all matrices $A$. In each layer the normalized alternating tensor in a column of height $b$ has one-position density equal to $1/b$ times the projection onto the first $b$ basis letters, directly by the permutation expansion. The two layers are independent. In particular $R_t=I/D_0$ unless one of the two columns is short. There are at most $2a\Delta$ such positions. Since $R_t$ is positive of trace one, $\|R_t-I/D_0\|_{\rm HS}^2=\operatorname{tr}(R_t^2)-1/D_0\le1$. Therefore
$$
 \operatorname{tr}\left((\sum_t R_t)^2\right)\le n^2/D_0+(2a\Delta)^2
$$
by expanding around $nI/D_0$ and using the Hilbert–Schmidt triangle inequality.

If $t,u$ lie in different columns in each layer, their joint density is $R_t\otimes R_u$ by independence across columns. The swap expectation is then $\operatorname{tr}(R_tR_u)$ by the matrix-unit formula. At most $2(a-1)n$ ordered distinct pairs fail this condition. Their swap expectations are at most one; all $\operatorname{tr}(R_tR_u)$ are nonnegative. It follows that
$$
 \langle v,Kv\rangle\le n^2/D_0+(2a\Delta)^2+(D_0+2a)n.
$$
Some isotypic component in which $v$ has nonzero projection thus has $\sum_i(\nu_i-n/D_0)^2\le(2a\Delta)^2+(D_0+2a)n$, padding to $D_0$ entries. This yields (1) for a constituent of its cyclic span.

## 2. A staircase with narrow groups of additional rows

Set $q=512$, $u=\lfloor k/128\rfloor$. Suppose $D$ consists of $\rho_b$ at the bottom, and above it one or more bands of rows, separated from one another and the staircase by strict drops. Assume:

* each band has at least $q$ rows and length spread at most $50\sqrt k$; all rows have length at most $3k$;
* each length within a band occurs at most three times;
* the total number of rows above the staircase is at most $50\sqrt k$.

Then $D$ supplies **every** target of its size containing a $u\times u$ square. Indeed cut off each band, and within each band group consecutive equal-length runs greedily until at least $q$ rows have been gathered. Repeat and attach a final leftover of fewer than $q$ rows to the preceding group. This cuts only at strict drops and gives groups of heights $q\le a\le2q+1=1025$. Each group has a cyclic constituent as in (1). Its width is at most
$$ 3k/512+200000\sqrt k\le u, $$
since $n\le3ka$, $a\le1025$, $\Delta\le50\sqrt k$ and $k\ge10^{18}$. In fact $2\cdot1025\cdot50+\sqrt{(1025^2+2050)\cdot3075}<160000$. Stacking the chosen constituents vertically gives a diagram $\eta$ supplied by their induction: the row union has positive Littlewood–Richardson coefficient, by conjugating the highest weight sum rule. Its height is at most $\sum a^2\le1025\cdot50\sqrt k\le u$. Thus $\eta$ fits inside the given target. Its complement of size $N_b$ has some nonzero skew constituent, and every such constituent is supplied by the cyclic staircase theorem. The strict-cut quotient from §1 of the companion and induction now prove the claim.

## 3. Reserving three squares

Assume henceforth $k<6r+10$, so $r\ge k/7$. Call columns of height greater than $32k$ giant, and similarly for rows. The number of each is at most $3k/32$. The sum of the two giant masses is at most $3k^2+(3k/32)^2$ by bounding the doubly counted intersection. Since $\gamma_k$ is self-conjugate, we may transpose the target to ensure that its nongiant columns have total mass at least $1.49k^2$. Among the first $r$ columns at least $r-3k/32\ge3u$ are nongiant and have height at least $u$. Reserve disjoint sets of $u$ such columns for each of three packets $X,Y,Z$. Each reservation weighs at most $32ku\le k^2/4$, and each assures a $u\times u$ square. Further columns will be assigned only from the unreserved nongiant columns until the last step.

## 4. The first tunable packet

As in the companion write $U=\{v_i=k+2i-1:1\le i\le k\}$, so $\gamma_k=\rho_{k-1}\sqcup\rho_k\sqcup U$. Choose $(b,c)$ a permutation of $(k-1,k)$ and $s\in\{\lceil6\sqrt k\rceil,\lceil6\sqrt k\rceil+1\}$ so that
$$
 B_0=N_b+\sum_{j=1}^s v_{2j}
$$
has the parity of the reservation for $X$. This is possible: when $k$ is odd change $b$, and when $k$ is even change $s$. In particular $s\le7\sqrt k$ and $s^2\ge36k$.

We may realize any even increment between $0$ and $2s^2$ over $B_0$ by choosing indices
$$
 i_j=2j+a_j,\qquad 0\le a_1\le\cdots\le a_s\le s,
$$
and taking $B=\rho_b\sqcup\{v_{i_j}:1\le j\le s\}$. Indeed the nondecreasing list $a_j$ can have any integral sum from $0$ through $s^2$ by balancing. These indices are nonadjacent, at least two and at most $3s<k$.

To choose the weight, pair odd-height unreserved nongiant columns, temporarily setting aside an unpaired odd one if necessary. Use even columns singly. From this list of pieces of even weight at most $64k$, add to the reservation of $X$ until reaching or passing $B_0$. This gives an attainable weight because $2s^2\ge72k$. There is enough room: $B_0$ exceeds the reservation, $|B|\le N_k+3ks\le0.51k^2$, and the available total including that reservation is at least $1.49k^2-2(k^2/4)-32k$. Fix the corresponding indices. The packet $X$ has size $|B|$ and is supplied by $B$ by §2: the $s$ additional lengths are within $6s$ of $k$, distinct and all above $b$.

## 5. The second tunable packet and the residual

Put $h=k-s$, $M=h+c$ and $T=\rho_c\sqcup(U\setminus\{v_{i_j}\})$. Then
$$
 T'=\rho_M\sqcup L,\qquad
 L=\rho_{h-1}\sqcup(h)^{k-c}\sqcup\bigsqcup_{j=1}^{s}(d_j,d_j),
 \qquad d_j=h-j-a_j.
$$
Indeed the initial $c$ column heights decrease from $M$ to $h+1$; the next $k+1-c$ heights equal $h$. Each remaining height $h-1,\dots,1$ occurs twice, with a gap of four rather than two between surviving upper lengths across each single skipped index $i_j$. That gap makes two additional occurrences of the height equal to the number of surviving upper lengths above the skipped length, namely $k-i_j-(s-j)=d_j$. The $d_j$ are distinct and in $[h-2s,h-1]$. Thus $L$ consists of a full bottom staircase $\rho_{h-2s-1}$ and $4s+(k-c)$ rows of lengths in $[h-2s,h]$, of multiplicities at most three.

Move an arbitrary $s$ rows $V$ from the highest $2s$ rows of $\rho_M$ to $L$, and put $Q=L\sqcup V$, $P=\rho_M\setminus V$. The sizes of $Q$ attained form a full integer interval of width $s^2$: choose $s$ of $2s$ consecutive integers and use the same nondecreasing-offset argument as in §4. Let $Q_0$ be its lower endpoint. Add remaining nongiant columns singly to the reservation for $Y$ until reaching or passing $Q_0$. The overshoot is less than $32k\le s^2$, so an exact choice of $V$ exists. Indeed $Q_0\ge N_{h-1}>k^2/4$, every $|Q|\le N_k+4ks\le0.51k^2$, and after excluding $X$ and the reservation of $Z$ the available total is at least $(1.49-0.51-0.25)k^2$.

All remaining columns, including all giant ones, form $Z$. Since $\gamma_k=B\sqcup T$ and $T'=P\sqcup Q$, this has size $|P|$. Both $Q$ and $P$ satisfy §2: for $Q$ take the near-$h$ band just described and the higher $s$ rows $V$; for $P$ take the $s$ unmoved high rows above $\rho_{M-2s}$. These high bands have lengths in $[M-2s+1,M]$ strictly above all relevant lower rows. Each diagram has at most $5s+1\le50\sqrt k$ additional rows. The reserved squares therefore give that $Q$ supplies $Y$ and $P$ supplies $Z$. Semigroup for row unions and simultaneous transposition of both copies of $T'$ now imply that $\gamma_k$ supplies $X+Y+Z=\lambda$. This proves the theorem.
