# A six-vertex certificate for the covering problem

For the covering question of [Sawhney and Stoner, Question 5.2](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p009.pdf#page=22) we obtain
$$
 a_{n,3,2}\ge \frac{13377118233}{20000000000}n^2>0.66885 n^2
$$
for every $n$. This strengthens the [elementary three-fifths bound](lower.md). Here the computation only checks an inequality on graphs with two vertices from each of three parts, independent of $n$.

## Local measurements

Represent the chosen lines as edges of a tripartite graph as in the elementary bound. Orient each used line out of the common endpoint of a rook responsible for it, breaking ties arbitrarily. For each vertex $v$ let $z(v)$ denote the larger of its two outgoing degrees divided by $n$. Then $\sum_v z(v)/n$ is at most the number of rooks divided by $n^2$. Every tripartite triangle has at least one edge.

Order the parts uniformly at random. Draw two independent uniform vertices from each part, **with replacement**, obtaining $a_0,a_1$ in the first part, $b_0,b_1$ in the second and $c_0,c_1$ in the third. Write $A_{ij},B_{ij},C_{ij}$ for the colors of the pairs
$$
 (a_i,b_j),\qquad(b_i,c_j),\qquad(c_i,a_j),
$$
using 0 for absent, 1 for directed from first to second, and 2 for the reverse. The quantities below use
$$
 t_{ijk}=A_{ij}+3B_{jk}+9C_{ki},\quad t=t_{000},\qquad
 U=1_{A_{01}=1},\quad V=1_{C_{10}=2}.
$$

Set $j=t+27A_{10}+81C_{01}$. Let $M=100000$, and let $\lambda_j$ be integers of absolute value at most $M$. Define
$$
 F=\frac32\big(U+V+\lambda_j(U-V)/M\big).
$$
Conditionally on the part order and $a_0,a_1,b_0,c_0$, the expectations of $U,V$ are exactly the two outgoing degrees of $a_0$ divided by $n$. Thus the conditional expectation of $F$ is at most $3z(a_0)$, since the nonnegative coefficients add to three. Consequently $\mathbf E F$ is at most the normalized number of rooks.

## Subtracting squares

Let $G_0,G_1,G_2$ be positive semidefinite matrices of order 9, and $G_3,G_4$ of order 27, indexed from zero. Set
$$
 R=G_{A_{00}}[B_{00}+3C_{00},B_{01}+3C_{10}]
    +G_3[t,t_{011}]+G_4[t,t_{111}].
$$
Every term has nonnegative expectation. In the first term condition on the part order and $a_0,b_0$. The indices are then independent and identically distributed because the two choices of $c$ are independent. In the second term condition on the part order and $a_0$, and in the last condition just on the part order. In each case the expected entry is the quadratic form evaluated at the common distribution of the indices. Thus $\mathbf E(F-R/M^2)\le\mathbf E F$.

## Finite inequality

The [integer data](cert.json) give the 243 entries of $\lambda$ followed by pairs $(k,u)$ contributing $u u^\top$ to $G_k$, starting from zero matrices. The [standard-library checker](verify_flags.py) verifies the following inequality. For every choice of three two-by-two arrays $A,B,C$ of colors with no all-zero tripartite triangle,
$$
 \frac1{48}\sum_{\sigma}(F-R/M^2)(\sigma(A,B,C))
 \ge \frac{13377118233}{20000000000}.
$$
The sum runs over the six orders of the parts and the eight independent index swaps within parts. Reversing the direction of a pair in the notation transposes its array and exchanges colors 1 and 2. The checker enumerates all $3^{12}$ arrays, skips those with an empty triangle and those whose entire relabeling orbit has already been checked, and computes each orbit average with multiplicities. It uses integer scores scaled by $2M^2$. Precisely 405264 arrays meet the triangle requirement. Run `python3 verify_flags.py` with the data in the same directory.

The law of the sample is invariant under every such relabeling, including when some vertices sampled within a part coincide. Taking expectations gives the required bound. The certificate was found by optimizing over the small arrays with a linear program and adding nonnegative square constraints from violated eigenvectors. Only the displayed integer inequality and its exact verification are used for the proof.
