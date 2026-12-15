# Strict positivity at the optimal weighted power-sum index

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Optional appendix to [*Hall’s first nonpositive Taylor coefficient: the sharp uniform bound*](PROOF.md).

Let $q\ge2$, $w_j>0$, $u_j\in\mathbb C$ not all zero. Then
$$
 \max_{1\le k\le 3^q} S_k>0,\qquad S_k=\Re\sum_{j=1}^q w_j u_j^k .
$$
The strict version therefore has the same optimal index as the nonnegative version by the construction in §6 of the main note. For $q=1$ with nonzero base the optimal strict index is $4$: $u_1=\mathrm i$ attains it, and the sign of the first, second or fourth cosine gives the upper bound.

We use the nonnegative assertion already proved there. Conjugate bases as needed, discard zero bases and pool equal bases. It suffices to prove the result when all $q$ bases are distinct nonzero numbers in the closed upper half-plane: with fewer effective bases apply that statement at the smaller number, or the one-base bound $4\le3^q$. Order them as $u_j=r_j e^{i\theta_j}$ with $\pi\ge\theta_1\ge\cdots\ge\theta_q\ge0$.

Suppose $S_k\le0$ throughout $1\le k\le3^q$. Necessarily
$$
 \theta_j\ge\frac{\pi}{2\cdot3^{j-1}} \qquad(1\le j\le q).
$$
Otherwise the last $q-j+1$ terms have strictly positive real sum for every $k\le3^{j-1}$, contradicting the nonnegative assertion on the first $j-1$ bases (or the empty sum when $j=1$). Also $\theta_q<\pi$, since otherwise $S_2>0$.

For each $j<q$ choose a polynomial $Q_j$ of degree $d_j=\lceil\pi/\theta_j\rceil$ with nonnegative real coefficients, positive constant and leading terms, vanishing at $1/u_j$ but not at $1/u_q$. If $d_j\theta_j=\pi$ use $1+(r_j z)^{d_j}$: its roots with smallest absolute argument have absolute argument $\theta_j$, and the unique one with argument $-\theta_j$ is $1/u_j$. Otherwise, the directions of $(1/u_j)^l$, $0\le l\le d_j$, have cyclic gaps strictly less than $\pi$. Hence their convex hull contains zero in its interior, so there is a linear combination with all coefficients positive summing to zero. For clarity, first assign small equal positive coefficients to all the vectors, then represent the negative of that sum using the interior neighborhood of zero. The resulting polynomial can be perturbed by a small real multiple of $(1-u_j z)(1-\bar u_j z)$: its degree is at most $d_j$ and it vanishes at $1/u_j$ but not at $1/u_q$. Thus the extra nonvanishing can be imposed as well.

Write $Q=\prod_{j<q}Q_j=\sum_{l=0}^D c_l z^l$. With $K=3^{q-1}$ we have
$$
 1\le D\le\sum_{j<q}2\cdot3^{j-1}=K-1.
$$
Consequently for $D<k\le3K$,
$$
 0\ge\sum_{l=0}^D c_l S_{k-l}
 =w_q\Re\left(u_q^k Q(1/u_q)\right).
$$
The surviving nonzero complex sequence advances in angle by $0<\theta_q<\pi$ per step. It must stay within one closed semicircle for $3K-D$ consecutive terms; it cannot jump across the open complementary semicircle in one step. Thus $(3K-D-1)\theta_q\le\pi$. By the preceding bounds this forces $D=K-1$ and $\theta_q=\pi/(2K)$. But then at $k=K$, each $\cos((K-l)\theta_q)$ for $1\le l\le D$ is strictly positive, and $\cos(K\theta_q)=0$. Since $c_D>0$, the surviving real part is strictly positive, a contradiction.
