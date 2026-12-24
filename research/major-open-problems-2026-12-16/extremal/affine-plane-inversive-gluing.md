# Gluing local completions by a missing-line rank bound

Let $q\ge2$ and let $\mathcal I$ be a partial $3$-$(v,q+1,1)$ design: any triple is contained in at most one block, called a circle. Suppose each derived partial design $\mathcal I_x$ (delete $x$ from all circles through it) has a completion to a $2$-$(v-1,q,1)$ design by adding $e_x$ lines. We do not initially require uniqueness.

**Theorem.** If $e_x+e_y\le q+1$ for every distinct $x,y$, there is a unique completion of $\mathcal I$ on its given points.

**Corollary.** For every fixed $0<c<1$ and all sufficiently large $q$, a partial inversive plane, i.e. $v=q^2+1$, has a unique completion if every point lies on at least $q^2+q-c q^{2/3}$ circles. In particular no assumption on parallelism in the derived planes is needed. This follows by the automatic-parallelism theorem in [affine-plane two-thirds theorem](affine-plane-two-thirds.md), since the number of derived lines equals the corresponding number of circles.

**Comparison.** [Grace–Metsch–Van de Voorde, *A completion result for partial affine and inversive spaces*, Lemma 7, Theorem 8 and Corollary 2](https://arxiv.org/pdf/2505.23995#page=10) use simple points to propagate candidate circles under other hypotheses. We use their simple-point observation, then a different rank argument in the missing lines. Our numerical hypothesis does not imply the square-root pointwise bound on multiplicity of missing lines from Theorem 8(i), and conversely that theorem can apply when many more lines in total are missing.

## Proof

Fix one completion at every $x$. If all $e_x=0$ we are done. A candidate circle at $x$ is $C=\{x\}\cup L$ where $L$ is one of its added lines. A point $z\in L$ is simple if $L$ is the only added line through $z$ there. At most $e_x-1$ points of $L$ are not simple since other added lines meet $L$ at most once. At each simple $z$ the same circle $C$ is a candidate in the completion at $z$: the missing triples containing $\{x,z\}$ have as their third points exactly $C\setminus\{x,z\}$. This forces a unique added line through $x$ in $\mathcal I_z$ with these other points.

Let $S$ consist of $x$ and these simple points, so $|S|\ge q-e_x+2$. We prove $C$ is a candidate at every remaining $y\in C\setminus S$. Then $e_y\ge1$ and
$$
                       |S|\ge e_y+1.
$$
Every pair of distinct points of $S$ lies on an added line in $\mathcal I_y$, because the corresponding triple with $y$ is missing, as seen from either point of the pair. If $S$ is not contained in one added line, the incidence matrix of the points of $S$ against the $e_y$ added lines has full row rank over $\mathbb R$. Indeed all its rows have weight at least two (otherwise all points would be on one line), and its row Gram matrix is the all-ones matrix plus a positive diagonal matrix. This is impossible by $|S|>e_y$. Hence $S$ lies on an added line $D$ at $y$. For any $w\in C\setminus(\{y\}\cup D)$, all triples $\{y,w,z\}$ with $z\in S$ are missing, by the candidate at $z$. Therefore the distinct added lines joining $w$ to these $z$ would again number more than $e_y$. It follows that $D=C\setminus\{y\}$, as desired.

Add the union of all candidate circles, without repetitions. At every vertex the induced lines added are exactly the chosen local completion, by the consistency just proved. Thus every triple is covered exactly once. For uniqueness, a candidate $C$ at $x$ has at least one simple point: any $y\in C\setminus\{x\}$ has $e_y\ge1$, so $e_x\le q$. The missing triples on the pair of $x$ and a simple point force $C$ globally. This gives uniqueness. $\square$
