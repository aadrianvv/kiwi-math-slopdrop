# Walsh-channel lower bound for the simultaneous rank in Gale rank two

Assume $P$ has precisely $n=d+2$ antipodal vertex pairs $\pm v_j$, and a rank-two matrix $A=(a_1,\ldots,a_n)$ whose rows form a basis of the linear relations on $v_1,\ldots,v_n$. Suppose its columns are nonzero and pairwise nonparallel. The polar is linearly equivalent to $[-1,1]^n\cap\ker A$. Every positive-dimensional face of the box section has at least three free coordinates, hence all active coordinates are independent constraints on the section: dimension is the number of free coordinates minus two. Thus its dual is a simplex. The nonsimplex facets $F$ of $P$ are indexed by vertices with zero or one free coordinate in the box. For such $F$ put $e_F=1$ or $2$ respectively; this is the number of completions of its signs to a word $\epsilon\in\{\pm1\}^n$. The completed sign cylinders are pairwise disjoint: two corresponding section vertices would differ only on the union of their free sets, at most two coordinates, and the corresponding columns are independent.

Retain $D_F$, $R_i$, $g_i(F)$ and $m$ from the link restriction lemma. We prove, for $1\le i\le m$,
\[
 \boxed{\quad R_i\ \ge\ \frac{1}{2^n(i+1)}
 \sum_{\substack{0\le s<i\\i-s\ {\rm odd}}}(i-s+1)\binom ns
                       \ \sum_F e_F g_i(F) .\quad}                 \tag{1}
\]

## 1. A common space of binary forms

Let $M=\operatorname{Sym}^i(\mathbb R^2)$, viewed as degree-$i$ binary forms; write $\alpha_j$ for the linear form with coefficients $a_j$. For each $F$ there is a fixed quotient $q_F:M\to(D_F)_i$: identify the selected variable $x_{\epsilon_j v_j}$ with $\epsilon_j\alpha_j$ at a fixed index, and kill $\alpha_t$ at a missing index $t$. Indeed, on all $n$ formal variables $X_j$ the substitution $X_j\mapsto\alpha_j$ identifies the quotient by $\sum v_j X_j=0$ with the polynomial ring in two variables, by the definition of $A$ and its rank. Set $X_t=0$ if needed, absorb the other signs into the variables, then impose the boundary nonfaces of $F$. This proves the quotient assertion and shows it is independent of the missing sign.

In $\Phi_i$ the polynomials $y_j=x_{v_j}-x_{-v_j}$ and $z_j=x_{v_j}+x_{-v_j}$ therefore act at a completion $\epsilon$ as $\alpha_j$ and $\epsilon_j\alpha_j$ in the quotient, even at $t$ where both are zero. For any $S\subset[n]$, $s=|S|<i$, $i-s$ odd, the anti-invariant polynomials
\[
              \left(\prod_{j\in S}z_j\right) B(y_1,\ldots,y_n)
\]
with $B$ homogeneous of degree $i-s$ give the entire channel $\epsilon\mapsto q_F(\epsilon_S u)$, $u\in M_S=(\prod_{j\in S}\alpha_j)\operatorname{Sym}^{i-s}(\mathbb R^2)$, $\epsilon_S=\prod_{j\in S}\epsilon_j$. Here the $\alpha_j$ span the linear forms. Duplicating the output on two completions does not change the rank, since these evaluations agree at both: channels involving $t$ vanish there. No condition on a nonface product surviving in an individual quotient is needed.

## 2. Approximate isotropy of the product subspaces

Let $\mathcal S$ be the family of the sets $S$ just specified, and put
\[
 b=\frac{\sum_{S\in\mathcal S}\dim M_S}{i+1}
  =\frac{\sum_{s<i,\ i-s\ {\rm odd}}(i-s+1)\binom ns}{i+1}.
\]
In any fixed Euclidean structure on $M$ there exist invertible $G_\ell$ on $M$ for which
\[
                \sum_{S\in\mathcal S}\Pi_{G_\ell M_S}\longrightarrow b I,
                                                               \tag{2}
\]
where $\Pi$ is orthogonal projection. We give a proof to avoid any strict-stability assumption.

For any $(i+1)$-set $T$ the $i+1$ products $u_j^T=\prod_{k\in T\setminus\{j\}}\alpha_k$ for $j\in T$ form a basis of $M$: evaluate at a nonzero annihilator of $\alpha_j$ and use nonparallelism. For $S\subset T$, the subfamily indexed by $j\notin S$ is a basis of $M_S$ by dimension. For an invertible $G$ write $v_S(G)$ for the volume expansion on $M_S$, that is, the volume of the image of an orthonormal basis. The function
\[
                f(G)=\sum_{S\in\mathcal S}\log v_S(G)-b\log|\det G|
\]
is bounded below. Indeed fix $T$ and a permitted size $s$, and order its basis. For any subfamily the Gram–Schmidt lengths of its images under $G$ dominate the corresponding lengths in the full ordered image basis. Multiplying over the subfamilies $T\setminus S$, $|S|=s$, each index occurs $\binom i s$ times. Dividing by the fixed original subfamily volumes and taking logs gives
\[
 \sum_{S\subset T,\ |S|=s}\log v_S(G)\ge
                    \binom i s\log|\det G|+c_{T,s}.
\]
Averaging over $T$ and multiplying by $\binom ns/\binom{i+1}s$ gives the lower bound for that size, with coefficient $\binom ns(i-s+1)/(i+1)$. Sum over sizes.

For a symmetric matrix $J$ of Frobenius norm one, the derivative at 0 of $f(e^{uJ}G)$ is the trace pairing of $J$ with $\sum_S\Pi_{G M_S}-bI$, by differentiating the subspace Gram determinants. The second derivative is uniformly bounded: in an eigenbasis of $J$, the squared volume is a positive sum of exponentials with exponents of absolute value at most $2(i+1)$ by Cauchy–Binet, so its log has second derivative bounded by $4(i+1)^2$ (a variance); the log determinant is affine. Along a minimizing sequence for $f$, all these unit-direction derivatives tend uniformly to zero, by taking a short descent step whenever a derivative is bounded away from zero. This proves (2).

## 3. Rank by projection traces

Use the real Hilbert space of $M$-valued functions on $\{\pm1\}^n$ with counting measure. The space of unquotiented channels is the orthogonal direct sum $\bigoplus_{S\in\mathcal S}\epsilon_S M_S$, by Walsh orthogonality. For any invertible $G$ replace each $M_S$ by $GM_S$ and each output quotient by $q_F G^{-1}$; this changes no rank. Denote the projection onto the resulting channel space by $U$. At each completed word let $V$ be the projection onto $(\ker(q_FG^{-1}))^\perp$, and at unused words take zero, making $V$ block diagonal. Then $R_i\ge\operatorname{rank}(VU)\ge\operatorname{tr}(VU)$: projecting onto the kernel complement realizes the same rank as applying the quotients, and the nonzero singular values of $VU$ are at most one with squared sum $\operatorname{tr}(UVU)=\operatorname{tr}(VU)$.

Each word-diagonal block of $U$ equals $2^{-n}\sum_S\Pi_{GM_S}$, while $\operatorname{tr}V=\sum_F e_F g_i(F)$. Take $G=G_\ell$ from (2). The diagonal blocks of $U$ converge to $2^{-n} bI$, so the trace tends to $2^{-n}b\sum_F e_F g_i(F)$ even though $V$ can vary. This proves (1).
