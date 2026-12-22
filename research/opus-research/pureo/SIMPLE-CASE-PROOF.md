# Stanley's pure O-sequence conjecture for corank-three matroids whose dual is simple: a self-contained proof

*This is an AI-generated research draft. It has not been peer reviewed.*

**Credit.** The argument below is not new here. It is the "Theorem A" proof of the public repository
<https://github.com/alandaitch/stanley-corank3> (file `paper/simple_dual.tex`, release v2.0, 28 November 2026).
That proof was also AI-generated and, as its authors state, no human has refereed it. This file gives a
self-contained rewrite. Every step was re-derived and checked independently for this write-up. The
implementation in `code/` was written from scratch and does not reuse the repository's code.
Places where the original text was terse are expanded, and are marked **(expanded)**.
The source paper is by Alan Daitch (2026) and is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Changes made here: the text was rewritten, terse steps were expanded, and new checking code was added. The source author has not reviewed or endorsed this version.

**Theorem.** Let $N$ be a simple matroid of rank $3$ and $M=N^*$. Then the $h$-vector of the independence
complex of $M$ is a pure $O$-sequence. Line sizes may be arbitrary and $N$ need not be representable.

**Corollary (common weight).** The same holds if every parallel class of a loopless rank-3 matroid $N$ has the same size $c$.
(Loops of $N$ are coloops of $M$, which are cone points, so they do not change the $h$-vector. Hence "loopless" costs nothing.)

Throughout, an *order ideal* is a finite set of monomials in $x,y,z$, written as exponent vectors in $\mathbb N^3$,
that is closed under divisibility. It is *pure* if all of its maximal elements have the same degree.

---

## 1. Notation and the $h$-polynomial

$N$ is a finite linear space on $n$ points. Its *lines* are the rank-2 flats, including the 2-point lines.
Two points lie on exactly one line. Two lines meet in at most one point. Not all points are collinear.
Fix a line $L_0$ of maximum size $K$, and put $k=n-K\ge1$. Every other line is *secondary*. For secondary $L$ put $m_L=|L|-1\ge1$. Define
$$
J=\max_{L\neq L_0} m_L-1,\qquad \beta_i=\#\{L\ne L_0: m_L\ge i+1\},\qquad b=\beta_0,\qquad R_i=\sum_{L\ne L_0}(m_L-i)^+ .
$$
Thus $R_i-R_{i+1}=\beta_i$ and $R_{J+1}=0$, and $b$ is the number of secondary lines. Let $\lambda_m$ be the number of lines (including $L_0$) with $m$ points.

**Proposition 1.1.** For a matroid $Q$ of rank $r$ on $m$ elements put $Z_Q(x)=\sum_{A\text{ spanning}}(x-1)^{|A|}$ and
$H_Q(y)=y^mZ_Q(1/y)/(1-y)^r$. Then $H_Q$ is the $h$-polynomial of $Q^*$. For $N$ as above,
$$(1-y)^3H_N(y)=1-\sum_{L}y^{\,n-|L|}+(\text{terms of degree }n-1\text{ and }n),$$
the sum running over all lines.

*Proof.* The independent sets of $Q^*$ (rank $m-r$) are the complements of spanning sets $A$ of $Q$. Hence
$\sum_I y^{|I|}(1-y)^{m-r-|I|}=\sum_A y^{m-|A|}(1-y)^{|A|-r}=y^m(1-y)^{-r}\sum_A(1/y-1)^{|A|}$.
For $N$, the subsets that do not span are the empty set, the singletons, and the subsets of size at least 2 of rank 2.
Each of the last kind lies in exactly one line. Therefore
$Z_N(x)=x^n-1-n(x-1)-\sum_L\bigl(x^{|L|}-1-|L|(x-1)\bigr)$. Substituting $x=1/y$ and multiplying by $y^n$ gives the claim.
Only the terms $y^{n-|L|}$ have degree at most $n-2$; no line has $n$ points. $\square$

Equivalently, for $0\le j\le n-3$: $h_{n-3-j}=\binom{n-1-j}{2}-\sum_L\binom{|L|-1-j}{2}$, where $\binom a2=0$ for $a<2$.
(This was checked against brute-force enumeration of independent sets; see §7.)

## 2. From chains to a pure order ideal

**Board.** The board has $K$ rows of length $k$ and one row of each length $1,2,\dots,k-1$. For $1\le s\le k$
exactly $n-s$ rows have length $\ge s$. A row is *sufficient* for $v$ if its length is $\ge v$. Its total area is
$A=Kk+\binom k2$.

**Chains.** A *chain* is a sequence $(t_1,\dots,t_r)$ of integers in $[1,k]$ with $1\le r\le J$. The entry $t_i$ is its *level-$i$ label*. A finite family of chains is *valid* if

* (C1) in each chain, $t_i>t_{i+1}$, except that $t_i=t_{i+1}=k$ is allowed;
* (C2) for each $i\in[1,J]$, the level-$i$ labels of all chains sum to $R_i$;
* (C3) the labels can be assigned to pairwise distinct sufficient rows of the board, the first label of each chain receiving **two** rows and every other label one row.

**Theorem 2.1.** If a valid family of chains exists (the empty family when $J=0$), then $h(M)$ is a pure $O$-sequence.

*Proof.* **Floors.** For $s=1,\dots,k$ put $W_s=n-s$. A chain $c$ with $t_1\ge s$ gives a *brick* of size
$\sigma_s(c)=1+\#\{i:t_i\ge s\}$. Since labels are non-increasing, the labels $\ge s$ form a prefix that contains $t_1$.
By (C3) such a chain occupies exactly $\sigma_s(c)$ rows of length $\ge s$. So the bricks of floor $s$ have total size at most $n-s=W_s$.
Floor $s$ is a *composition* (an ordered sequence of positive parts) of $W_s$: its bricks together with $W_s-\sum\sigma_s$ parts equal to $1$ ("loose units").
It has at least two parts. Indeed a brick has size at most $J+1\le K-1<K\le W_s$ (Lemma 3.1 gives $J\le K-2$), and without bricks there are $W_s\ge K\ge2$ units.

**Ordering the floors (expanded).** Order floor 1 arbitrarily. Suppose floor $s<k$ is ordered. Passing to $s+1$, a brick changes size by $\#\{i:t_i=s\}$. This is at most $1$, because repeated labels equal $k>s$.
A brick whose first label equals $s$ has size $2$ at floor $s$; it becomes a loose unit. Let $i_1<\dots<i_r$ be the positions of bricks that lose a unit.
If $r\ge1$, replace the part $w_{i_t}$ by the two parts $(w_{i_t}-1,1)$ for $t<r$, and replace $w_{i_r}$ by $w_{i_r}-1$. A part of size $1$ counts as a loose unit.
If $r=0$, delete one loose unit. One exists, because the bricks are unchanged while the total drops by one, and floor $s+1$ again has brick total $\le W_{s+1}$.
In both cases the result is a composition of $W_s-1=W_{s+1}$, and its bricks are exactly those of floor $s+1$ with the correct sizes.

**Cuts.** The *cuts* of a composition $(w_1,\dots,w_d)$ are the internal partial sums $l_i=w_1+\dots+w_i$, $1\le i<d$.
In the passage above, partial sums before position $i_r$ are unchanged, because each modified block keeps its sum. The new cuts inside modified blocks are (old cut)$-1$, and those cuts are internal because they precede $i_r$.
Every partial sum from position $i_r$ on drops by exactly $1$. Deleting a unit behaves in the same way.
Hence **every cut of floor $s+1$ equals $l$ or $l-1$ for some cut $l$ of floor $s$.**

**Staircases.** For a composition with cuts $\{l\}$ and total $W$ put $E=\bigcup_l[0,W-l)\times[0,l)\subset\mathbb N^2$.
It is closed under going down, and its maximal points are $(W-l-1,l-1)$, all of degree $W-2$; none dominates another.
If $l'\in\{l,l-1\}$ is a cut of a composition of $W-1$, then its rectangle is $[0,W-1-l)\times[0,l)$ or $[0,W-l)\times[0,l-1)$, which lies inside $[0,W-l)\times[0,l)$.
Hence $E_{s+1}\subseteq E_s$, where $E_s$ is the staircase of floor $s$.
Put $\Gamma=\bigcup_{s=1}^kE_s\times\{s-1\}$. Nesting makes $\Gamma$ an order ideal.
A maximal element of $\Gamma$ is $(v,s-1)$ with $v$ maximal in $E_s$, of degree $(W_s-2)+(s-1)=n-3$. So $\Gamma$ is pure of degree $n-3$, the degree of $h(M)$.

**Hilbert series.** For a composition $(w_1,\dots,w_d)$ of $W$, summing the generating functions of the horizontal strips $[l_{i-1},l_i)$, each of width $W-l_i$, gives
$$(1-y)^2P_E(y)=\sum_{i=1}^{d-1}(y^{l_{i-1}}-y^{l_i})(1-y^{W-l_i})=1-\sum_{i=1}^dy^{W-w_i}+(d-1)y^W ,$$
where $l_0=0$, $l_d=W$, and $W-l_i+l_{i-1}=W-w_i$. Hence, writing $t_c$ for the total number of parts of size $c$ over all floors,
$$(1-y)^3P_\Gamma=\sum_{s=1}^k y^{s-1}(1-y)\Bigl[1-\sum_{w\in\text{floor }s}y^{W_s-w}+(d_s-1)y^{W_s}\Bigr]
=1-y^k+\sum_c t_c\,(y^{n-c}-y^{n-1-c})+(\text{degrees }n-1,n).$$

**Counting parts.** For $c\ge2$, a part of size $\ge c$ on floor $s$ is a brick whose chain has a level-$(c-1)$ label $\ge s$.
Summing over $s=1..k$, a label of value $t$ is counted $t$ times. By (C2), the total number of parts of size $\ge c$ is $R_{c-1}$ (zero if $c-1>J$).
Hence $t_c=\beta_{c-1}=\#\{L\ne L_0:|L|\ge c+1\}$ for $c\ge2$. Also $\sum_c c\,t_c=\sum_sW_s=kn-\binom{k+1}2=A$.
On the other hand $\sum_{c\ge1}c\,\#\{L\neq L_0:|L|\ge c+1\}=\sum_{L\ne L_0}\binom{|L|}2=A$, because every pair of points not both on $L_0$ lies on exactly one secondary line.
Hence the same formula holds for $c=1$: $t_1=b$.

**Comparison.** For $2\le m\le n-1$, the coefficient of $y^{n-m}$ in $(1-y)^3P_\Gamma$ is
$t_m-t_{m-1}-[m=K]=-\#\{L\ne L_0:|L|=m\}-[m=K]=-\lambda_m$. Compare Proposition 1.1, using $k=n-K$.
So $(1-y)^3(P_\Gamma-H_N)=y^{n-1}(\alpha+\beta y)$. Since $(1-y)^3$ divides this and $y\nmid(1-y)^3$, the polynomial $\alpha+\beta y$ would be divisible by $(1-y)^3$, so it is $0$.
Therefore $P_\Gamma=H_N$: the pure order ideal $\Gamma$ has the $h$-vector of $M$ as its Hilbert function. If $J=0$ there are no bricks and the same computation applies. $\square$

## 3. Numerical facts about $N$

**Lemma 3.1.** Assume $J\ge1$. Then:
(a) $J\le\min(K-2,k-1)$;
(b) $A=Kk+\binom k2=2R_1+R_2+\dots+R_J+b$;
(c) for $1\le i\le J$ and $B=\beta_i$: $R_i-k\le\binom B2-iB$;
(d) $b\ge\lfloor k/2\rfloor+\binom J2+J$.

*Proof.* (a) A secondary line with $J+2$ points has at most $K$ points, and at most one of them lies on $L_0$, so at least $J+1\le k$ lie off $L_0$.
(b) There are $Kk+\binom k2$ pairs of points not both on $L_0$, and each lies on a unique secondary line. A secondary line $L$ carries $\binom{m_L+1}2$ of them, and $\binom{m+1}2=1+2(m-1)+\binom{m-1}2$, which is its contribution to $b+2R_1+R_2+\dots$.
(c) Take the $B$ lines with $m_L\ge i+1$; each has at least $m_L$ points off $L_0$. If an exterior point lies on $v\ge1$ of them, it contributes $v\le1+\binom v2$ incidences. Since two lines share at most one point, $\sum m_L\le k+\binom B2$. Subtract $iB$.
(d) Let $L_1$ be a secondary line with $J+2$ points and $a=|L_0\cap L_1|\le1$. The $(K-a)(J+2-a)$ pairs in $(L_0\setminus L_1)\times(L_1\setminus L_0)$ span distinct lines other than $L_0,L_1$. So $b\ge(K-1)(J+1)+1\ge(J+1)^2+1$.
By de Bruijn–Erdős (a non-collinear linear space on $n$ points has at least $n$ lines), $b\ge n-1\ge k$. Average the two bounds: $b\ge\frac12(k+(J+1)^2+1)\ge\lfloor k/2\rfloor+\binom{J+1}{2}$. $\square$

## 4. Algorithm D′ and the supply of rows

Assume $J\ge1$. The algorithm keeps a set of *free* rows (initially the whole board), needs $\nu_1,\dots,\nu_J$ (initially $\nu_i=R_i$), and a number $p$ of *active* levels $1,\dots,p$ (initially $p=J$).
In each round the free rows are listed by non-increasing length as $f_0,f_1,\dots$; equal rows keep distinct identities, and we write $f_i$ both for a row and for its length.

**Round.**
1. If $\nu_1=\dots=\nu_p=0$ (or $p=0$), stop. Otherwise the round has *positive demand*. It needs the row $f_p$ to exist (Lemma 4.2).
2. *Offers:* $u_i=\min(k,f_p+p-i)$ for $0\le i\le p$. Let $q\ge0$ be maximal with $\nu_i\ge u_i$ for all $1\le i\le q$.
3. *Regular payments:* for $1\le i\le q$ level $i$ gets label $u_i$ and $\nu_i\mathrel{-}=u_i$. Remove $f_0,\dots,f_q$: level 1 occupies $f_0,f_1$, and level $i\ge2$ occupies $f_i$.
4. *Exits:* for $j=q+1,\dots,p$ in this order, if $\nu_j>0$, level $j$ gets the final label $\nu_j$, sets $\nu_j=0$, and removes the shortest free row sufficient for $\nu_j$; level 1 removes the two shortest. Rows removed by exits are *reservations*.
5. The positive labels of the round, in order of level, form a chain. Set $p:=q$.

**Remark 4.1.** $u_i\le f_i$. If $f_i<k$, then $f_i,\dots,f_p$ are staircase rows of distinct lengths, so $f_i\ge f_p+p-i$; if $f_i=k$, use the minimum. Also $u_i-u_{i+1}\in\{0,1\}$, and $u_i=u_{i+1}$ only if both equal $k$. Regular removal always removes the longest free rows.

**Lemma 4.2.** At the start of every round with positive demand, the row $f_p$ exists, provided all earlier rounds were completed.

*Proof.* Weight level-1 payments twice. The *weighted demand* is $2\nu_1+\nu_2+\dots+\nu_J$, initially $A-b$ by Lemma 3.1(b).
The *waste* $W$ is the total length of removed rows minus the weighted amount paid. Then
$$\text{weighted demand}+b=\text{free area}+W.\tag{4.1}$$
A regular step removes $f_0,\dots,f_q$ and pays $2u_1+u_2+\dots+u_q$, so it wastes $(u_0-u_1)+\sum_{i=0}^q(f_i-u_i)$. An exit that pays $v$ with a row of length $w$ wastes $w-v$.
Suppose some round with positive demand has at most $p$ free rows, and take the first such round.

*(i) The terms $u_0-u_1$ total at most $\lfloor k/2\rfloor$.* A term equal to $1$ forces $u_1<k$, so $f_p<k$ and $u_1=f_p+p-1$.
Then the free rows are $f_0,\dots,f_{p-1}$ and staircase rows of distinct lengths $\le f_p$, at most $p+f_p=u_1+1\le k$ rows in all. Rows never return, and each such (regular) round removes at least two rows. So there are at most $\lfloor k/2\rfloor$ such rounds.

*(ii) Charging regular waste.* If $f_i>u_i$, then $u_i=f_p+p-i<k$. The $f_i-f_p-1$ lengths strictly between $f_p$ and $f_i$ are staircase lengths, each carried by one row.
At most $p-i-1$ of these rows are free (they would be among $f_{i+1},\dots,f_{p-1}$). A non-free one was not removed regularly: it would have been removed while the strictly longer row $f_i$ was free.
So at least $f_i-u_i$ of them are reservations. Charge one unit to each of $f_i-u_i$ of them, *associated with the removed row $f_i$*.

*(iii) Charging exit waste.* Each length in $[v,w)$ is $<k$ and carried by one row, which is neither free ($w$ was the shortest sufficient free row) nor regularly removed (by the same argument). So it is an earlier reservation.
Charge it one unit associated with the removed row $w$. (For the double exit of level 1, which ends the algorithm, the same holds row by row.)
Consequently, the charges to a fixed reservation are associated with pairwise distinct removed rows, all strictly longer than it.

*(iv) The bad round.* Level 1 is active, so every exited level is $\ge2$ and removed at most one row. Hence there are $z\le J-p$ reservations.
No free row has length $k$. Otherwise no staircase row was removed regularly, so all $k-1$ staircase rows are free or reserved, and at least $1+(k-1)-z\ge k-J+p\ge p+1$ rows are free, using $J\le k-1$.
Hence all $m\le p$ free rows are staircase rows, and every length below a free row is carried by a free or reserved row. Ordering the free rows by length, the $j$-th has length $j$ plus the number of reservations shorter than it. So, with $X$ the number of pairs (reservation, longer free row),
$$\text{free area}=\binom{m+1}2+X.\tag{4.2}$$

*(v) Per-reservation bound (expanded).* Number the reservations $\ell=1,\dots,z$ in order of creation. Fix $\ell$, and let $R^*$ be the first round after its creation at which at most $p^*$ free rows are longer than it, where $p^*$ is the number of active levels of $R^*$. Such a round exists, because the bad round qualifies.
Before $R^*$, no regular step charges $\ell$. A regular charge at a round with $p''$ active levels needs $\ell$ strictly longer than $f_{p''}$, so at most $p''$ free rows are longer than $\ell$ there, and that round is $R^*$ or later.
Each exit charges $\ell$ at most once, and every exit that charges $\ell$ creates a reservation numbered after $\ell$. So $\ell$ received at most $z^*-\ell$ charges before $R^*$, where $z^*\le J-p^*$ is the number of reservations at the start of $R^*$.
From $R^*$ on, each charge to $\ell$ is associated with a distinct removed row longer than $\ell$, and that row was free at the start of $R^*$. The rows longer than $\ell$ that are still free in the bad round are $\ell$'s pairs in $X$, and they are disjoint from the removed ones. Together these number at most $p^*$.
So reservation $\ell$ accounts for at most $(z^*-\ell)+p^*\le J-\ell$ units of $W+X$ beyond (i).

*(vi) Conclusion.* $W+X\le\lfloor k/2\rfloor+\sum_{\ell=1}^{J-p}(J-\ell)=\lfloor k/2\rfloor+\binom J2-\binom p2$.
By (4.1), (4.2), $m\le p$ and Lemma 3.1(d), the weighted demand is at most
$\binom{p+1}2+\lfloor k/2\rfloor+\binom J2-\binom p2-b\le p-J\le0$, contradicting positive demand. $\square$

**Lemma 4.3.** If level $i\ge2$ is active with $\nu_i>0$, then $\nu_{i-1}>\nu_i$.

*Proof.* Both levels were regular in every earlier round. Initially $\nu_{i-1}-\nu_i=\beta_{i-1}\ge1$, since a line has $m_L=J+1\ge i$.
In a round the difference drops by $u_{i-1}-u_i$, which is $1$ exactly when $u_i<k$ (call the round *counted*). So the difference is now $\beta_{i-1}-c$, where $c$ is the number of counted earlier rounds.
The first round is not counted: there are $K\ge J+2$ rows of length $k$, so $f_J=k$ and all offers equal $k$. If $c\ge1$, level $i$ was paid $k$ in the first round.
In a counted round $f_p<k$, so at most $p+f_p=i+u_i$ rows are free. If $d$ counted rounds remain from it on, each removes at least $f_0,\dots,f_i$, i.e. $i+1$ rows, so $u_i\ge1+(i+1)(d-1)$.
Summing over the counted rounds, adding the $k$, and using that level $i$ never pays more than $R_i$ together with Lemma 3.1(c):
$c+(i+1)\binom c2\le R_i-k\le\binom{\beta_i}2$. Here $\beta_i\ge1$. If $c\ge\beta_i$, the left side would be at least $\beta_i+3\binom{\beta_i}2>\binom{\beta_i}2$.
So $c<\beta_i\le\beta_{i-1}$. $\square$

**Proposition 4.4.** D′ terminates and its chains form a valid family.

*Proof.* Induction on rounds, with Lemma 4.2 supplying $f_p$.
In a round with positive demand $\nu_1>0$: if $\nu_1=0$, Lemma 4.3 would force every active need to vanish.
If $q<p$, then $\nu_{q+1}<u_{q+1}$. By Lemma 4.3, the positive needs among the exiting levels form an initial segment $q+1,\dots,q+r$ and strictly decrease. Offers drop by at most $1$ per level, so $\nu_j<u_j\le f_j$ for each of them, by induction on $j$.
Thus each such exit could use its own row $f_j$; for level 1 (only when $q=0$) use $f_0,f_1$. These rows survive the regular removal of $f_0,\dots,f_q$ and are pairwise distinct.
The requests are processed in strictly decreasing size, and each takes the shortest sufficient free row. If that row was tentatively assigned to a later request, swap: the current request's own tentative row is long enough for the smaller later request. So every exit finds its row(s).
Each round's positive labels are $u_1\ge\dots\ge u_q$ (strict except at $k$) followed by $\nu_{q+1}>\dots>\nu_{q+r}>0$, with $\nu_{q+1}<u_{q+1}\le u_q$. This gives (C1), and the chain has at most $J$ entries. Every label occupies its own sufficient row(s), giving (C3).
Every regular round removes at least two rows, and a round with $q=0$ sets $p=0$; hence the algorithm terminates. At the end all needs are $0$, so exactly $R_i$ was paid at level $i$, giving (C2). $\square$

## 5. Proof of the Theorem

If $J=0$, the empty family is valid. If $J\ge1$, Proposition 4.4 gives a valid family. Theorem 2.1 then gives a pure order ideal in three variables whose Hilbert function is $h(M)$. $\square$

## 6. Proof of the Corollary (common weight $c$)

Let $N$ be simple and $N[c]$ the matroid obtained by replacing each point with $c$ parallel copies, so $|N[c]|=cn$. By the weighted numerator formula (STATUS.md, §3, checked by brute force),
$(1-y)^3H_{N[c]}(y)=1-\sum_Ly^{c(n-|L|)}+\sum_p(d_p-1)y^{c(n-1)}+Dy^{cn}$, which is the numerator for $N$ evaluated at $y^c$.
Since $(1-y^c)^3=(1-y)^3[c]_y^3$, this gives $H_{N[c]}(y)=[c]_y^3H_N(y^c)$, where $[c]_y=1+y+\dots+y^{c-1}$.
If $\Gamma$ is a pure order ideal of degree $n-3$ for $H_N$, then $\Gamma_c=\{c\,a+r: a\in\Gamma,\ r\in[0,c)^3\}$ has Hilbert series $[c]_y^3P_\Gamma(y^c)$.
It is an order ideal: lowering a coordinate with $r_i=0$ lands in $c(a-e_i)+(c-1)e_i+\dots$, and $a-e_i\in\Gamma$. It is pure of degree $c(n-3)+3(c-1)=cn-3$: every element lies below $c\,a'+(c-1,c-1,c-1)$ for some maximal $a'\ge a$. $\square$

## 7. Independent checks performed for this write-up

* `code/brute_h.py`: brute-force $h$-vectors from independent sets agree with the weighted numerator formula on 300 random weighted linear spaces with up to 13 elements (`t1`).
* `code/dprime.py` (own implementation of D′, of Theorem 2.1's floors, and a check of closure, purity and Hilbert function):
  * passed on 552 linear spaces: PG(2,p) and AG(2,p) for p = 2, 3, 5, 7; random restrictions of PG(2,3), PG(2,5) and PG(2,7); and 400 random linear spaces with up to 40 points (`t2`);
  * D′ produced valid chains (C1–C3) for **all 140,859 numerical data** $(K,k,\{m_L\})$ with $A\le140$ that satisfy (a)–(d) of Lemma 3.1, and the full ideal was checked whenever $n\le26$ (`t3`). Lemmas 4.2–4.4 use only (a)–(d). This exercises the combinatorial part of the proof beyond geometric examples.
* The scaling identity of §6 was checked on 400 random instances (`t5`).

See `code/README.md` for the commands and expected outputs.
