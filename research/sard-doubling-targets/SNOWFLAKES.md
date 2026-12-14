# The bounded non-contraction problem for all snowflakes of doubling spaces

Research draft. Proposed proof, not externally reviewed. Companion to the [modulus threshold](PROOF.md).

Let $(Y,\rho)$ be a bounded doubling metric space with at least two points, $d\ge2$ an integer, and $0<\theta<1$. Define
$$
D_{d,\theta}(Y)=
\inf_{F:Y\to\mathbb R^d}
\left\{\operatorname{diam} F(Y):
 |F(x)-F(y)|\ge\rho(x,y)^\theta\quad(x,y\in Y)\right\}
$$
with value $+\infty$ if no bounded such map exists. **No upper distortion bound or continuity of $F$ is imposed.** Write $D=\operatorname{diam}Y$ in the original metric. With closed balls for $\rho$, define
$$
\mathcal G_{d,\theta}(Y)=
\sup_{\mu}\int_0^D t^{\theta-1}
  \int_Y\mu(B(y,t))^{-1/d}\,d\mu(y)\,dt ,
\tag{1}
$$
taking the supremum over **finitely supported probability measures** on $Y$. Integrands involving reciprocals need only be evaluated on the support.

**Theorem.** With constants depending only on $d,\theta$ and the doubling constant,
$$
D_{d,\theta}(Y)\asymp \mathcal G_{d,\theta}(Y).
\tag{2}
$$

This gives an intrinsic necessary and sufficient condition for [Altaf and Csörnyei, *On the modulus of continuity of functions whose image has positive measure, and metric embeddings into* $\mathbb R^d$ *without shrinking*, Problem 3, p.4](https://arxiv.org/pdf/2504.06488#page=4) when their prescribed distance is **any fixed positive snowflake power below one of any doubling metric**. Their theorem handles a bounded-growth framework including the scalar Sard and homogeneous Cantor cases. No Ahlfors regularity is assumed in (2); the mass profile is optimized over the space. This is not a claim for unsnowflaked general metrics or the unrestricted array Problem 4. Indeed the formula with $\theta=1$ would fail on a $d$-cube: equally weighted uniform grids make (1) unbounded although the identity works.

## 1. Discretization and mass comparison

Put $p=1/\theta$, $q=(d-1)/d$. By rescaling the original metric we can take $D=C_d^p$, where $C_d=100\sqrt d$ as in the [main note](PROOF.md). Both sides of (2) scale by the same factor. Set
$$
r_i=2^{-i},\qquad W_i=(C_dr_i)^p=D2^{-pi}\qquad(i\ge0).
$$
For a finitely supported probability $\mu$ use
$$
a_i(y)=r_i\mu(B(y,2W_i))^{-1/d},
\qquad A_i=\int a_i\,d\mu,\qquad
H_{j,N}=\sum_{i=j}^N A_i.
\tag{3}
$$
Uniformly in such $\mu$, $\sum_{i\ge0}A_i$ is comparable to its integral in (1). Indeed split at the radii $2W_i$: on each interval the ball factor is between its endpoint values and the integral of the weight is comparable to $r_i$, with the initial interval $[2W_1,D]$ contributing at least a positive constant depending on $d,\theta$. Here $A_0=1$.

We record the direction of a mass comparison. At one level let $Z$ be a $W_i$-separated net of the support, or more generally a $W_i$-separated set in $Y$. Suppose the support has been partitioned into cells indexed by $z\in Z$, each contained in $B(z,2W_i)$, of masses $b_z$. Empty cells are permitted. Then
$$
\sum_z b_z^q\le C A_i/r_i,\qquad
\sum_z \mu(B(z,W_i))^q\le C A_i/r_i.
\tag{4}
$$
To see the first inequality, put $t_z=\sum_{w:\rho(w,z)\le6W_i} b_w$. Every $y$ in cell $z$ has $\mu(B(y,2W_i))\le t_z$. Each neighbor list has bounded cardinality, by doubling and separation. By subadditivity of the $q$-power, $\sum_z t_z^q\le C\sum_z b_z^q$. Thus by Hölder, omitting zero cells,
$$
\sum_z b_z^q
=\sum_z (b_z t_z^{-1/d})^q t_z^{q/d}
\le (A_i/r_i)^q\left(C\sum_z b_z^q\right)^{1/d}.
$$
This proves the first bound; $\mu(B(z,W_i))\le t_z$ gives the second. The estimate would not follow simply by replacing a cell by a larger ball in a negative power.

## 2. Necessity

Fix an arbitrary finite subset with an injective map satisfying the distance lower bound, and let $K$ be its image in $\mathbb R^d$. The inverse map $f:K\to Y$ satisfies
$$
\rho(f(x),f(x'))\le |x-x'|^p .
$$
For **every** probability $\mu$ supported on $f(K)$ and all $N\ge j\ge0$ we claim
$$
V_j(K):=|\{x:\operatorname{dist}(x,K)\le C_d r_j\}|
\ \ge\ c\, H_{j,N}(\mu)^d.
\tag{5}
$$
The claim is uniform in all finite sets, including subsets of the given one.

Apply the truncated Whitney construction and boundary estimate of [§2 of the main note](PROOF.md), with $\omega(t)=t^p$. Use every level between $j$ and $N$: the ratios $r_i/W_i$ grow geometrically by $2^{p-1}>1$, so the summation there works with a constant depending also on $p$. We restate precisely the outputs needed. At level $i$ let $Z_i$ be a maximal $W_i$-separated net in $f(K)$,
$$
K_z=K\cap f^{-1}(B(z,W_i)),\qquad m_z=\mu(B(z,W_i)).
$$
For a fixed integer $L\ge1$ with $C_d2^{-L}\le1$, the random unions of cubes $E_{i,z}$ satisfy
$$
|E_{i,z}|\ge V_{i+L}(K_z),\qquad
\sum_{i=j}^N r_i\,\mathbb E\sum_{z\in Z_i}P(E_{i,z})\le C V_j(K).
\tag{6}
$$
In fact $E_{i,z}$ contains the full $r_i$-neighborhood of the nonempty $K_z$. Isoperimetry therefore gives $P(E_{i,z})\ge c_1 r_i^{d-1}$, even at terminal levels. For $y\in B(z,W_i)$ we have $\mu(B(y,2W_i))\ge m_z$. Covering the support by these balls shows
$$
\int \sum_{i=j}^N a_i^d\,d\mu
\le \sum_{i=j}^N r_i^d\,\# Z_i
\le C V_j(K).
\tag{7}
$$

Prove (5) by induction on $N-j$. If $N=j$, (7) suffices. In the induction step write $H=H_{j,N}(\mu)$,
$$
T_i(y)=\sum_{\ell=i+L}^N a_\ell(y)
$$
with empty sums zero. For $m_z>0$ let $\mu_z$ be the normalized restriction to $B(z,W_i)$. This is supported on $f(K_z)$, and $\mu_z(B(y,t))\le\mu(B(y,t))/m_z$. Thus the tail functional for this new probability satisfies
$$
H_{i+L,N}(\mu_z)\ge m_z^{1/d}\int T_i\,d\mu_z
$$
when $i+L\le N$. The induction hypothesis for $K_z$, (6), and isoperimetry give
$$
P(E_{i,z})\ge c_2 c^q m_z^q
                   \left(\int T_i\,d\mu_z\right)^{d-1}.
$$
The inequality is trivial for the empty-tail case. Hence, with weights $w_{i,z}=r_i m_z^q$ and zero masses omitted,
$$
\sum_{i,z} w_{i,z}\left(\int T_i\,d\mu_z\right)^{d-1}
\le C c^{-q} V_j(K),\qquad
\sum_{i,z}w_{i,z}\le C H .
\tag{8}
$$
For the second bound use (4) with a nearest-net-point partition, including zero cells if $\mu$ has smaller support.

Here is the step that lets local tails vary arbitrarily. On $B(z,W_i)$ we have $a_i\le r_i m_z^{-1/d}$. By covering and then Hölder in (8),
$$
\begin{aligned}
\int\sum_i a_i T_i\,d\mu
&\le \sum_{i,z} w_{i,z}\int T_i\,d\mu_z\\
&\le C H^{(d-2)/(d-1)}
           (c^{-q} V_j(K))^{1/(d-1)} .
\end{aligned}
\tag{9}
$$
For $d=2$ the last bound is just the first part of (8). By interpolation between the first and $d$th moments on the product of $\mu$ with counting measure, (7) similarly gives
$$
\int\sum_i a_i^2\,d\mu
\le C H^{(d-2)/(d-1)} V_j(K)^{1/(d-1)}.
\tag{10}
$$
All unqualified scale sums here run from $j$ through $N$. In the expansion of $(\sum_i a_i)^2$, the pairs fewer than $L$ indices apart are bounded in total by $2L\sum_i a_i^2$. The rest give $2\sum_i a_i T_i$. By Jensen and (9)–(10), taking $0<c\le1$,
$$
H^2\le C H^{(d-2)/(d-1)}
     (c^{-q} V_j(K))^{1/(d-1)}.
$$
Equivalently $V_j(K)\ge c_3 c^q H^d$. This closes the induction for a sufficiently small fixed $c>0$.

If $F$ is a bounded non-contraction of the whole snowflaked space, apply (5) to the image of the support of an arbitrary finite probability, with $j=0$. Its $C_d$-neighborhood has volume $O_d((\operatorname{diam} F(Y))^d)$ since $\operatorname{diam} F(Y)\ge D^\theta=C_d$. Let $N\to\infty$, then take the supremum over the probabilities. This proves the lower bound in (2).

## 3. Sufficiency

Take any finite nonempty $X\subset Y$. At each level $i$ take a maximal $W_i$-separated net of $X$ (use the convention strictly greater than $W_i$ for distinct net points), until a level $N$ at which the net is $X$. The root at level zero is a singleton. Join each node to a nearest parent in the preceding net, pruning nodes with no terminal descendants. Branching is at most a constant $B$ depending on $p$ and doubling, since children are in a ball of radius $W_i$ about their parent and separated by $W_{i+1}$. The descendants in $X$ of any node at level $i$ form a cell contained in the $2W_i$-ball about that node, by the geometric sum of the parent distances.

Define numbers on the resulting tree recursively:
$$
C_v=r_i+\left(\sum_{w\text{ child of }v}C_w^d\right)^{1/d}
\qquad (v\text{ at level }i)
$$
with an empty sum zero. Then
$$
C_{\rm root}=\max_{\mu\ {\rm probability\ on}\ X}
        \sum_{i=0}^N r_i\sum_{v\ {\rm at\ level}\ i}\mu(X_v)^q,
\tag{11}
$$
where $X_v$ denotes the terminal descendants of $v$. Indeed on a subtree with root mass one, distributing masses $p_w$ among children gives an optimal descendant contribution $\sum p_w^q C_w$ for that split, by homogeneity and induction. Its maximum is $(\sum C_w^d)^{1/d}$ by Hölder, attained with masses proportional to $C_w^d$. This also constructs an optimizing measure on the **finite** tree. From (4), (3) and (1),
$$
C_{\rm root}\le C\,\mathcal G_{d,\theta}(Y).
\tag{12}
$$

Give each node an axis-parallel box in $\mathbb R^d$ of volume $(A C_v)^d$, starting with a cube at the root, for a sufficiently large fixed $A$. Inside each parent cut perpendicular to a longest side to make its child boxes, prescribing their volumes and leaving gaps of at least $(4W_i)^\theta=4^\theta C_d r_i$. This is possible regardless of the aspect ratios. Indeed the cutting face area is at most $(A C_v)^{d-1}$, while the spare volume is
$$
A^d\big[C_v^d-(C_v-r_i)^d\big]\ge A^d C_v^{d-1}r_i .
$$
Taking $A\ge B\,4^\theta C_d$ suffices. Choose one point per terminal box. If two leaves split at a level-$i$ parent, their original distance is at most $4W_i$ and their image distance at least $(4W_i)^\theta$. Thus this is a non-contraction into a cube of side at most $C'\mathcal G_{d,\theta}(Y)$, uniformly for all finite $X$.

Finally, if (1) is finite, use a fixed closed cube of that side for all the finite constructions. In its product indexed by $Y$, the closed constraints on pairs have the finite intersection property, so compactness gives a map for the whole space. No consistency of the finite optimizers, or maximizing measure on an infinite space, is needed. Together with necessity this proves (2), including infinite values.
