# Which Gaussian mixtures occur?

The [comparison proof](mixtures.md) also gives an exact description of the set of attainable laws. Here $K$ remains fixed. Take a uniform $T$ in a finite binary vector space, and finitely many vectors $b_j(T)\in\mathbb R^K$ whose entries are either identically zero or signed characters $\pm(-1)^{\ell(T)}$, with $\ell$ linear. Let $a_j\ge0$ be constants with
$$
                 \sum_j a_j b_{ji}(T)^2=1\qquad(1\le i\le K).
$$
Take independent standard real Gaussians $G_j$, independent also of $T$. Then the attainable limiting distributions are **exactly the weak closure** of the laws of
$$
                         \sum_j \sqrt{a_j}\,b_j(T)G_j .             \tag{1}
$$
This formulation includes partial sharing between the coordinate systems. A summand can be absent from any subset of the coordinates.

For necessity take the Gaussian approximants from the comparison proof, with one summand of weight $1/n$ per occupied coset. Within a coset factor out the character of one representative, absorbing its sign into the independent normal conditionally on the original point. All remaining characters belong to $W$, so only the restriction $T$ of the point to $W$ matters, and this is uniform in the dual of $W$. Supply any diagonal variance deficits with independent single-coordinate summands. These additions have total variance $o(1)$ in the diagonal selection. As shown by the moment argument there, the approximants converge along that selection to the desired law.

For the converse fix (1), and write $d$ for the dimension of the space of $T$. In dimension $n>d$ split a uniform point as $(T,Z)$, where $Z$ is uniform in dimension $N=n-d$. Make $\lfloor Na_j\rfloor$ slots of type $j$ (drop identically zero vectors). For each slot $s$ choose a uniform independent binary linear functional $U_s$ on the $Z$ space, allowing zero. For every coordinate $i$ present in this slot take the signed character
$$
                        b_{ji}(T)(-1)^{U_s(Z)} .
$$
Let $X$ be the vector of their sums over the slots divided by $\sqrt n$.

Over the choice of functionals the conditional laws $\mathcal L(X\mid (U_s)_s)$ converge in probability in the weak topology to (1). Indeed for any bounded continuous test function the mean tends to the proposed integral, since for fixed $Z\ne0$ the slot signs are independent fair signs and the ordinary central limit theorem applies separately to each type of positive weight. For the second moment sample two independent points with the same functionals. With probability $1-O(2^{-N})$ the two $Z$ coordinates are linearly independent. Then both arrays of signs are jointly independent and the same argument gives the square of the limit. Use a countable convergence-determining set of tests, or a finite collection at a time in each weak neighborhood.

For each $i$ there are $m_i=N-O(1)$ slots, at most $N$. The expected number of dependencies to discard in row reduction of their $Z$ functionals is less than one, since at step $l+1$ the probability of lying in the preceding span is at most $2^{l-N}$. Thus there exist deterministic choices giving convergence of the conditional laws and at most $n^{1/4}$ discarded slots per coordinate, by Markov's inequality and diagonal selection. Within each coordinate the retained full functionals are independent because their $Z$ parts are. Complete them to a basis of the dual space arbitrarily, choosing a translate to realize the prescribed signs. Dropping and adding these terms changes each normalized sum by $O(n^{-1/4})$ uniformly in the point. This realizes (1) with actual affine bases. Diagonal selection over the laws in (1) realizes their weak closure.

## Two bases

In this case the random correlation in each finite description is a Walsh polynomial
$$
                 R(T)=\sum_\ell c_\ell(-1)^{\ell(T)},
                  \qquad \sum_\ell |c_\ell|\le1.
$$
This follows by retaining just the shared slots. Conversely take one shared type per coefficient, of weight $|c_\ell|$, with entries $1$ and $\operatorname{sgn}(c_\ell)(-1)^{\ell(T)}$. Fill out the two variances separately. In particular a mixing correlation uniform on $[-1,1]$ is possible by using the first $d$ independent signs with coefficients $2^{-1},\ldots,2^{-d}$ and passing to the limit.
