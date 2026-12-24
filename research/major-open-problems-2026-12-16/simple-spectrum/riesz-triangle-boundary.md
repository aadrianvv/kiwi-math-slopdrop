# Exponential Riesz bases on the boundary of every triangle

This is an affirmative special case of [Kolountzakis–Lai, arXiv:2507.00581, §6.3, Question 3](https://arxiv.org/pdf/2507.00581#page=25) on polygonal **boundaries**. It concerns length measure, not area measure on a triangle. The separate [square-boundary construction](riesz-square-boundary.md) does not enter the proof.

**Theorem.** Let $p_1,p_2,p_3$ be noncollinear points of $\mathbb R^2$, with cyclic subscripts. For $i=1,2,3$ let $L_i$ be the real affine function having the values $2,0,1$ at $p_i,p_{i+1},p_{i+2}$ respectively. Set $\delta_i=(i-1)/3$. On the boundary of their triangle, with arclength, a Riesz basis of exponentials has frequency set
\[
 \Lambda=\bigcup_{i=1}^3\{(n+\delta_i)\nabla L_i:n\in\mathbb Z\}.
\]

**Proof.** Use $e(t)=\exp(2\pi i t)$. We can use the functions $e((n+\delta_i)L_i)$, since this changes each exponential by a unimodular constant. Parametrize the edges by $P_j(t)=(1-t)p_j+tp_{j+1}$, $0<t<1$. Their length factors are fixed and positive, so pulling back and replacing the three weighted norms by standard $L^2$ norms gives an equivalent Hilbert norm on $L^2((0,1);\mathbb C^3)$. The three gradients are pairwise nonparallel: their triples of derivatives on the edge parameters are the three cyclic rotations of $(-2,1,1)$, pairwise nonproportional. Thus the frequency description has no duplicates; zero occurs only in the first block.

For finite coefficients $c_{in}$ let
\[
 g_i(t)=\sum_{n\in\mathbb Z} c_{in}e((n+\delta_i)t),\qquad
 g=(g_1,g_2,g_3)^\top .
\]
Completion makes $c\mapsto g$ unitary. On edges $i,i+1,i+2$ the values of $L_i$ are respectively $2-2t,t,1+t$. Hence the synthesis is
\[
 g\longmapsto Cg(t)+D(t)g(\{-2t\}),\qquad
 C=\begin{pmatrix}0&\omega&1\\1&0&\omega^2\\1&1&0\end{pmatrix},
 \quad \omega=e(1/3).
\]
Here $\{\cdot\}$ denotes fractional part, and $D(t)=D_0=\operatorname{diag}(1,\omega,\omega^2)$ for $0<t<1/2$, $D(t)=I$ for $1/2<t<1$. Indeed $2-2t$ exceeds $\{-2t\}$ by one or zero on the two halves, whereas $1+t$ gives the factors $e(\delta_i)$. The folding map preserves Lebesgue measure, so the operator is bounded.

Set $x=(\omega,1,1)^\top$. Since $CC^*=I+xx^*$, the matrix $C^{-1}$ is a contraction, with $\|C^{-1}w\|=\|w\|$ exactly on $x^\perp$. Factor synthesis as $C(I+T)$ where
\[
 (Tg)(t)=C^{-1}D(t)g(\{-2t\}).
\]
Write $A_0=C^{-1}D_0$ and $A_1=C^{-1}$. Both contract, and the common norm-preserving subspace is
\[
 U=x^\perp\cap D_0^{-1}x^\perp
   =\mathbb C v,\qquad v=(\omega^2,\omega^2,1)^\top .
\]
This follows by solving $\omega^2w_1+w_2+w_3=\omega^2w_1+\omega w_2+\omega^2w_3=0$. Further $Cv=(2,2\omega^2,2\omega^2)^\top$ is not proportional to $v$.

Each half-interval maps bijectively modulo endpoints onto $(0,1)$ by $t\mapsto\{-2t\}$ with absolute derivative two. Iterating the change of variables gives
\[
 \|T^2g\|_2^2=\int_0^1\frac14\sum_{i,j=0}^1
 \|A_i A_j g(s)\|^2\,ds .
\]
For a unit vector $w$, the four-term average is strictly below one. Equality would force all four norms to be one, hence both $\|A_jw\|=1$, so $w\in U$, and also $A_1w=C^{-1}w\in U$. This contradicts $Cv\notin U$. By compactness of the unit sphere in $\mathbb C^3$, the strict bound is uniform. Thus $\|T^2\|<1$, so $(I+T)^{-1}=(I-T)(I-T^2)^{-1}$ is bounded. Combined with the unitary coefficient map and equivalent edge norms, this proves the theorem.


The prior fixed-direction exclusion of [Lai–Sheynis](https://arxiv.org/abs/2309.14625) does not constrain this three-direction spectrum. For comparison, [Ortega–Cerdà](https://arxiv.org/abs/2609.18426) studies the interior area-measure problem, not arclength on three line segments. The proof was independently read; exact priority remains provisional.
