# Common heterogeneous product measures

For each $i\in[n]$ choose a real $0<\rho_i\le1/512$. Let $\mu$ be the law of a random set with independent inclusion probabilities $\rho_i$. Consider families $\mathcal U,\mathcal V$ such that $|U\cap V|\ge r$ for every $U\in\mathcal U,V\in\mathcal V$. Every pair maximizing $\mu(\mathcal U)\mu(\mathcal V)$ consists of two families of the form
$$
     \{S:|S\cap T|\ge |T|-i\},\qquad \{S:|S\cap T|\ge |T|-j\},
     \qquad i+j=|T|-r,
$$
where $|i-j|\le1$. This only requires a modification of the initial reduction in [the proof](PROOF.md).

An optimal pair is increasing by strict positivity of all point masses. Complement the sets in both families to obtain down-sets $A,B$ satisfying (1). Maximizing the product is equivalent to using the weights $w_i=(1-\rho_i)/\rho_i=p_i-1$ with real $p_i=1/\rho_i\ge512$. Delete unrestricted coordinates as before. If one family is unrestricted on a coordinate, maximality forces the other to be so too, since adjoining that coordinate to any member on the other side preserves (1).

Here is the weighted form of the Pach–Tardos marginal argument. Fix a relevant coordinate of weight $w$ and let $A_0,A_1$ be the weights of the sections without and with this coordinate, omitting its weight, and similarly for $B$. Thus $A_0\ge A_1$ and $B_0\ge B_1$. Assume $t=n-r\ge1$. Let $Z$ be the maximum product on the remaining coordinates with union bound $t-1$. Then $A_1B_0,A_0B_1\le Z$, while
$$
 (A_0+wA_1)(B_0+wB_1)\ge (1+w)^2 Z
$$
by testing a pair unrestricted on this coordinate. Thus $z=A_0B_0/Z>1$, using relevance. The two section ratios are at most $1/z$, so $(1+w)^2\le z(1+w/z)^2$, implying $z\ge w^2$. The probability of containing this coordinate on each side is at most $w/(z+w)\le1/(1+w)$, proving (2). The rest of the proof uses only real weights. Strict balancing of the two radii follows from strict log-concavity of the partial sums of positive elementary symmetric functions. Indeed the underlying consecutive ratios of elementary symmetric functions are nonincreasing by Newton's inequalities, so the ratio of each partial sum to its final term strictly increases.
