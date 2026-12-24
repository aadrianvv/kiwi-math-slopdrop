# Restricted upper bound by dilating away collisions

For fixed integers $k>\ell>0$, write $\mathscr M^c_{(k,\ell)}(N)$ for the minimum over $N$-element sets of positive integers of the maximum cardinality of a subset with no equality of a sum of $k$ terms and a sum of $\ell$ terms, where entries must be distinct within each side. The ordinary lower bound $N/(k+\ell)$ holds automatically: take elements mapping into the middle arc of length $1/(k+\ell)$ centered at $1/(2(k-\ell))$ under a common random dilation modulo one. In the other direction the ordinary upper bound of [Jing–Wu, Theorem 1.1(iv)](https://arxiv.org/pdf/2001.05632#page=3) transfers even when **all** entries are required distinct. This gives
$$
 \mathscr M^c_{(k,\ell)}(N)
 =\left(\frac1{k+\ell}+o(1)\right)N
$$
for all $k>\ell>0$, including $k>2\ell+1$ in [their Conjecture 4](https://arxiv.org/pdf/2001.05632#page=30).

Indeed, fix $\epsilon>0$ and choose a fixed $m$ and $W\subset\mathbb N$, $|W|=m$, in which all ordinary $(k,\ell)$-sum-free subsets have size $\le (\alpha+\epsilon)m$, $\alpha=1/(k+\ell)$. For an integer $H$ take the set
$$
 A_H=\bigcup_{n=1}^H (L+n)W,\qquad L=2H\max W.
$$
This labels its elements injectively by $(n,w)$ since the intervals $[(L+1)w,(L+H)w]$ for distinct $w$ do not overlap. Suppose $B\subseteq A_H$ avoids all solutions with all entries distinct; let $B_n=\{w\in W:(L+n)w\in B\}$.

Fix an ordinary forbidden tuple $w_1,\ldots,w_{k+\ell}\in W$, allowing repetitions, so that $\sum_i\sigma_iw_i=0$ with $k$ plus and $\ell$ minus signs. Choose pairwise distinct nonnegative integers $d_i$ with $\sum_i\sigma_i w_i d_i=0$: the rational hyperplane for this equality is not contained in any diagonal, because there are at least three nonzero coefficients; avoid their finite union, clear denominators and add a common constant. By Szemerédi's theorem the set
$$
 \{n\in[H]:w_i\in B_n\text{ for every }i\}
$$
has size $o(H)$ uniformly in $B$. Otherwise it would contain an arithmetic progression of length $1+\max d_i$, in particular $n_0+t d_i$ for all $i$ and some $t>0$. The elements $(L+n_0+t d_i)w_i$ would then be pairwise distinct, belong to $B$ and give a forbidden solution.

There are only finitely many tuples to consider. Thus all but $o(H)$ of the $B_n$ are ordinary $(k,\ell)$-sum-free, and $|B|\le(\alpha+\epsilon+o(1))mH$. Take $H=\lfloor N/m\rfloor$ and pad $A_H$ by fewer than $m$ new distinct positive integers; these increase the bound by at most $m$. Letting $N$ grow, then $\epsilon$ decrease, gives the result. This finite transfer uses no quantitative uniformity over witnesses $W$.
