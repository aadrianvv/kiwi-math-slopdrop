# An exact covering number for subspaces meeting a fixed flat

All dimensions are vector dimensions over $\mathbb F_q$, where $q$ is any prime power. Put $[j]=(q^j-1)/(q-1)$. Fix a $k$-space $W$ in a space $V$ of dimension $k+a$, where $a\ge2$ and $2\le r<k$. Call an $r$-space a target if its image in $V/W$ has dimension at most one.

**Theorem.** The minimum number of $k$-spaces covering all targets is
$$
                              q[r][a].                              \tag{1}
$$
Every optimal family has the following form. For each point $P$ of $V/W$ choose a $(k-r)$-space $T_P$ of $W$. Their union must meet every $r$-space of $W$ nontrivially. For each $P$, take every $k$-space projecting onto $P$ whose intersection with $W$ is a hyperplane of $W$ containing $T_P$.

For $r=2$ this gives the exact completion cost for any lifted maximum rank distance code covering the lines disjoint from $W$ when $a=k$. In particular the minimum size of a line covering containing such a code is
$$
               q^{2k}+q(q+1)[k].
$$
The question of improving **unrestricted** line coverings remains separate. We also obtain a quantitative restriction on how many blocks such an improvement must replace.

## 1. A weighted subspace cover

Give a proper subspace of codimension $i$ weight
$$
                         w_i=q^i/[i].
$$
Suppose a multiset of proper subspaces of an $m$-space covers all its $t$-spaces, $1\le t<m$. Its total weight is at least $q[t+1]$. Equality requires only hyperplanes, namely all those through a fixed $(m-t-1)$-space. This last description, once only hyperplanes remain, is the dual of the classical Bose–Burton minimum blocking-set theorem. Indeed their annihilators meet every $(m-t)$-space of the dual and equality means they are all points of a $(t+1)$-space. Repetitions cannot occur at equality.

First take $t=1$. If there is a hyperplane $H$, choose a uniform vector outside it. A codimension $i$ subspace contains this vector with probability at most $q^{-i}$, and the other members must cover every such vector. Since $w_i\ge q^2 q^{-i}$ with strict inequality for $i>1$, their total weight is at least $q^2$. Adding $w_1=q$ proves the assertion.

If there is no hyperplane, then $\sum q^{-i}>1$ by counting nonzero vectors. For $q\ge3$, $w_i q^i\ge q^4/(q+1)>q(q+1)$ for $i\ge2$, proving strictness. For $q=2$ there are at least five members, and six or more suffice since each weight exceeds one. If there are five, at least four must have codimension two since $3/4+2/8=1$. Their weights plus the remaining weight exceed $4(4/3)+1>6$.

For $t\ge2$, condition on a nonzero vector $v$. The members containing it project in the quotient by its span to a cover of the $(t-1)$-spaces, with codimensions unchanged. If a hyperplane $H$ occurs, average this lower bound over $v$ outside $H$. Each other member contributes at most $1/q$ of its weight, strictly less for codimension greater than one. The total is at least $q+q^2[t]=q[t+1]$. Without a hyperplane average instead over all nonzero $v$. Each member contributes at most $1/q^2$ of its weight, giving at least $q^3[t]>q[t+1]$. This proves the weighted assertion.

For $t=1$ the proof in fact gives the lower bound
$$
                   q(q+1)+N_{\ge2}/15,                            \tag{2}
$$
where $N_{\ge2}$ counts members of codimension at least two. In the hyperplane case each such member contributes at least $1/3$ excess in $w_i-q^2 q^{-i}$, using $w_2=q^2/(q+1)$ and $w_i>q-1$ for $i\ge3$. Without a hyperplane and $q\ge3$, the relative excess as a fraction of the total weight is at least $1-(q+1)^2/q^3$. For $q=2$ the case of five was estimated above. With six, use $w_i\ge1+2^{-i}$ and $\sum 2^{-i}>1$, and with seven or more use just $w_i>1$.

## 2. Incidences and equality

Fix a projective point $x$ outside $W$ and a representative vector $v$. For every $(r-1)$-space $D\le W$ the space $D+\langle v\rangle$ must be covered. Thus the intersections with $W$ of the blocks through $x$ cover all such $D$. A block projecting to dimension $i>0$ has intersection of codimension $i$ and contains $[k]-[k-i]=q^{k-i}[i]$ external points. Its total contribution to the weighted counts at these points is exactly $q^k$. There are $q^k[a]$ external points. The weighted assertion with $t=r-1$ proves (1) as a lower bound. Equality excludes $W$ itself as a block and requires every projecting block to project onto just one point.

For such equality, fix a quotient point $P$, choose a representative modulo $W$, and identify the external points over $P$ with the affine space on $W$. Each block over $P$ now gives an affine hyperplane. Every affine point lies on exactly $[r]$ chosen hyperplanes, by the local equality case. For any direction $H$, every affine translate of $H$ meets all selected hyperplanes of other directions in $q^{k-2}$ points each. Summing the constant point degrees over a translate shows that the multiplicity of that translate is independent of the translate. Thus each chosen direction occurs with all its translates. The local equality description at one point now gives a common $T_P$ as in the theorem.

Conversely, all hyperplanes through $T_P$ cover every $(r-1)$-space of $W$, since their sum with $T_P$ has dimension at most $k-1$ for each such space. Taking the $q$ lifts of each direction at $P$ covers every target projecting onto $P$. An $r$-space inside $W$ is covered precisely when it meets some $T_P$ nontrivially, by the same dimension test. This condition is attainable. Fix a $(k-r+1)$-space inside $W$ and cover it by the $q+1$ hyperplanes through one of its codimension-two subspaces. Use these hyperplanes for $q+1$ different quotient points, possible since $a\ge2$, and repeat choices for any remaining points. Every $r$-space of $W$ meets the fixed space nontrivially. This completes the proof.

## 3. Completing and modifying a lifted code

Take $a=k$ and $r=2$, identifying both summands of $V$ with $\mathbb F_{q^k}$, with $W$ the second. The $q^{2k}$ graphs of maps $x\mapsto ux+vx^q$ form a lifted code covering every line disjoint from $W$ exactly once, since prescribing the values on two independent arguments determines $u,v$ uniquely. No graph covers any target. Thus (1) gives the claimed exact completion.

More generally, in any full line cover let $B_i$ count blocks projecting to dimension $i$. Applying (2) at the external points gives
$$
 \sum_{i=1}^{k-1} B_i
   \ \ge\ q(q+1)[k]+\frac1{15}\sum_{i=2}^{k-1} q^{-i}[i]B_i.         \tag{3}
$$
Here disjoint blocks are omitted before applying (2), since their intersections are zero. Every block projecting to dimension at most one covers no disjoint lines. Counting disjoint lines, whose number is $q^{2k}$ times the number of lines per block by the lifted code, gives $B_k+\sum_{i=2}^{k-1}B_i\ge q^{2k}$. Hence if the cover improves on the displayed completion by $g>0$ blocks, then
$$
       q^{2k}-B_k\ \ge\ g+\frac1{15q}\sum_{i=2}^{k-1}B_i
                        \ \ge\ g+\frac1{15q}(q^{2k}-B_k).
$$
This applies relative to every choice of $W$.

### How much of a lifted code must change?

In fact a strict improvement must omit at least
$$
                         q^{2\lfloor k/2\rfloor}/20
$$
graphs of **any** fixed lifted code of the type above. This applies to every such code covering each disjoint line exactly once. To prove this we first give a stronger weighted estimate.

Use $t=1$ in §1 and replace $w_i$ by $\widetilde w_i=(1-\alpha_i)w_i$ where $\alpha_1=0,\alpha_2=1/10$ and $\alpha_i=3/10$ for $i\ge3$. The lower bound $q(q+1)$ persists. In the hyperplane case use the same outside-vector argument, since $\widetilde w_i q^i\ge q^2$. Without a hyperplane and with $q\ge3$, we have $\widetilde w_i q^i>q(q+1)$ for every $i\ge2$ by the explicit formula. For $q=2$, if a codimension-two member occurs, it costs $6/5$. Condition a uniform vector to lie outside it. Each other member then has probability at most $2^{-i}$ of containing the vector by the subspace dimension formula. Each costs at least $(24/5)2^{-i}$, proving the bound. Otherwise there are at least nine members and each costs more than $7/10$.

Thus in (3) the extra term on the right can be replaced by $\sum_{i=2}^{k-1}\alpha_i B_i$. Suppose the improvement omits $h$ graphs of the fixed code and adds $n$ new blocks disjoint from $W$. As $B_k=q^{2k}-h+n$, strict improvement implies
$$
                    h>n+\sum_{i=2}^{k-1}\alpha_i B_i.
$$
Measure the lines in the omitted graphs in units of one graph's line count. The new blocks must cover $h$ units since the original graphs have pairwise intersection dimension at most one. A new block intersects those graphs in dimensions $d_s\le k-1$ with $d_s+d_t\le k+1$ for distinct indices. Hence at most one exceeds $\lfloor(k+1)/2\rfloor$. The number of units it covers is at most
$$
   \sum_s\frac{{d_s\brack 2}_q}{{k\brack 2}_q}
                  \le q^{-2}+h q^{-2\lfloor k/2\rfloor},
$$
using the product formula for the Gaussian coefficients. If its projection dimension is two, each $d_s\le2$ and the better bound $h/{k\brack 2}_q$ applies. For $h<q^{2\lfloor k/2\rfloor}/20$ the first bound is below $3/10$ and the second below $1/10$ since $\displaystyle{k\brack 2}_q\ge q^{2k-4}$. Blocks projecting to dimension at most one contribute nothing. Summing contradicts the strict inequality above.

## 4. Prescribing a higher projection dimension

The method also gives the exact answer for a single stratum of higher projection dimension when $q\ge3$. Let $1\le j<r<k$, let $\dim W=m=k-j+1$, and take $\dim(V/W)=a\ge j$. Require every $r$-space projecting to dimension **exactly** $j$ to be covered by $k$-spaces. The answer is
$$
                     q^j[r-j+1]{a\brack j}_q,                      \tag{4}
$$
where the Gaussian coefficient counts $j$-spaces of an $a$-space.

Fix a $j$-space $X$ disjoint from $W$. Every $(r-j)$-space in $W$ must be covered by the intersections with $W$ of the blocks through $X$. A block meeting $W$ in codimension $t$ in $W$ projects to dimension $j-1+t$, so $t\ge1$ for such a block. Choose normalized weights
$$
     u_t=\frac{q^{j(t-1)}}{{j-1+t\brack j}_q}
        =\prod_{i=1}^j\frac{1-q^{-i}}{1-q^{-(i+t-1)}}.
$$
Here $u_1=1$ and $u_t\ge 1-\sum_{i\ge1} q^{-i}\ge1/2$. Consequently the weighted argument in §1 gives total weight at least $[r-j+1]$ at $X$. Explicitly, in the base case a chosen hyperplane costs one and every other member has $u_t\ge q q^{-t}$, giving $1+q$. Without a hyperplane the cost exceeds $q^2/2>1+q$. In the induction the same alternatives give $1+q[l]$ and at least $q^2[l]$ for a cover of $l$-spaces.

There are $q^{jm}{a\brack j}_q$ choices of $X$. Each block of the indicated codimension contributes weight $u_t$ at exactly $q^{j(m-t)}{j-1+t\brack j}_q$ such spaces, by choosing a projection and a linear lift in the block. The product is $q^{j(m-1)}$, proving the lower bound. For each $j$-space of the quotient use the $[r-j+1]$ hyperplanes of $W$ through a fixed $(k-r)$-space and all $q^j$ lifts per hyperplane. Each $(r-j)$-space in $W$ lies in one of these hyperplanes, so all required $r$-spaces are covered. This proves (4).

## Prior work and scope

[Etzion, Covering of Subspaces by Subspaces (2011 preprint), Theorem 13 and §7](https://arxiv.org/abs/1111.4319) gives the binary upper bound $2^{2k}+6(2^k-1)$ and proposes lower bounds via the different intersection types in problem 1 of §7. [Pavese (2019), Construction 4.1 and Theorem 4.2](https://arxiv.org/abs/1904.12270) gives the upper bound in the case $a=k=4$, $r=2$, for every prime power. Both use a lifted code for the disjoint lines. For $k=3$, [Pavese, Theorem 3.2](https://arxiv.org/abs/1904.12270) reports the Cossidente–Pavese unrestricted construction beating the completion by exactly one for every $q$. We claim the lower bound for arbitrary completions, the equality description and the weighted extensions, without claiming priority for those constructions or a solution for unrestricted coverings. The hyperplane case is classical Bose and Burton (1966), Journal of Combinatorial Theory 1, 96–104, also cited as reference 7 in Etzion.

Searches covered both project collections, zbMATH, DataCite, Zenodo and GitHub README results, including queries about $q$-covering designs, covering by subspaces, lifted MRD codes and subspace transversal designs. No matching weighted lower bound or completion classification was located. These searches are incomplete, with limited result pages and some failed queries.
