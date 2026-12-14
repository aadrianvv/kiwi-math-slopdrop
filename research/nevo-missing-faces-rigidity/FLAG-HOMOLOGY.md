# The flag $g$-minimum without a PL hypothesis

Research draft. Proposed proof, pending external review. This is a companion to the [square-detection lemma](MODIFIED-G.md), §1, applying it to an antistar.

**Theorem.** For every flag simplicial $(d-1)$-dimensional $\mathbb F_2$-homology sphere $\Delta$ (with the link conditions) and $1\le j\le\lfloor d/2\rfloor$,
$$
 g_j(\Delta)\ge \binom dj-\binom d{j-1}.
$$
Equality at even one of these indices implies $\Delta$ is the boundary of the cross-polytope. In addition, in a generic real embedding of such a sphere, the span of all order-$(j-i)$ partial derivatives of affine $j$-stresses equals the space of affine $i$-stresses for all $1\le i<j\le\lfloor d/2\rfloor$.

For flag PL spheres the results and the numerical induction are due to [Novik–Zheng, Theorems 6.3 and 6.5](https://sites.math.washington.edu/~novik/publications/affine-equivalence-final.pdf#page=19). Their remark after Corollary 6.4 discusses extending the argument to homology spheres. We supply the needed injectivity for homology balls by a characteristic-two argument, and use their partition-of-unity theorem. We do not claim a new result for the PL class.

## 1. Homology balls

Let $B$ be a simplicial $\mathbb F_2$-homology $(d-1)$-ball, and suppose every minimal interior face has size at most $r$. For a generic linear parameter reduction $C$ of its face ring in characteristic two and a further generic linear form $\ell$, we have
$$
 \ell:C_a\longrightarrow C_{a+1}\quad\text{injective whenever }2a<d-r.
 \tag{1}
$$
Indeed $C$ has no socle below $d-r$. By the canonical-module theorem for balls (see [Murai–Novik–Yoshida, §1](https://arxiv.org/pdf/1602.06613#page=1)), the canonical module is the ideal of interior faces and is therefore generated in degrees at most $r$. After reduction by $d$ linear parameters this module is dual to $C$ with degrees paired to $d$, so its generator degrees are complementary to the socle degrees of $C$. This last duality follows also from the canonical-module formula for a regular sequence: reducing by a homogeneous nonzerodivisor of degree one gives the reduced canonical module shifted by one, and the canonical module of an Artinian algebra is its graded dual.

If $\ell y=0$ for $y\in C_a$, differentiate in the coefficients of $\ell$ in any constant direction $x$, allowing the coefficients of $y$ to vary rationally. Then $xy+\ell D_x y=0$, hence $xy^2=0$. The socle bound implies $y^2=0$. By [square detection](MODIFIED-G.md), §1, applied to the face ring of $B$ and the $d$ generic parameters, $y=0$. This proves (1).

## 2. The flag antistar

Let $v$ be any vertex. Its deletion $B=\Delta-v$ is a homology ball with boundary $\operatorname{lk}(v)$: one can use the homology sequence for the union with the vertex star and apply it also in every link containing $v$ as a vertex. Flagness implies the boundary is the induced complex on the neighbors of $v$, so the minimal interior faces are vertices. Thus (1) applies with $r=1$ and $a=j-1$ throughout the asserted range. It also holds for generic parameters over the reals: the rank of the maps presenting the quotient by $d+1$ forms can only increase on passing from characteristic two to characteristic zero, while the Hilbert function after $d$ forms is unchanged by Cohen–Macaulayness over both fields. Explicitly the quotient dimension in degree $j$ is $h_j-h_{j-1}$ in characteristic two, and this is already the smallest possible dimension over the reals.

Over the reals choose generic parameters and an extra linear form simultaneously for $\Delta$, $B$ and all vertex stars, and write $A$ for parameter reduction and $D=A/(\ell)$, indicating the complex in parentheses. The sequence
$$
 0\longrightarrow A(\operatorname{st}(v))(-1)
 \xrightarrow{X_v} A(\Delta)\longrightarrow A(B)\longrightarrow 0
$$
is exact: it is exact on face rings before reduction and the parameters are regular on the quotient. By (1) for $B$, it remains exact in degree $j$ upon passage to $D$. Indeed, if an element in the image of $X_v$ is $\ell y$, then $y$ maps to zero on $B$ by that injectivity. The generic linear form induces a generic linear form on the link after eliminating the cone vertex. Thus
$$
 g_j(\Delta)=g_j(B)+g_{j-1}(\operatorname{lk}(v)),\qquad
 g_j(B)=\dim D_j(B)\ge0.                                   \tag{2}
$$
Here $g_j(B)$ is simply the difference $h_j(B)-h_{j-1}(B)$; on spheres we used generic Lefschetz.

The dual of the injection in degree $j$ is the derivative onto the affine $(j-1)$-stress space of the star, in the differential pairing (rescale variables to make the extra linear form the sum of variables). Since $j-1\le\lfloor(d-1)/2\rfloor$, for $j\ge2$ these star spaces span the affine $(j-1)$-stress space of $\Delta$ by [Novik–Zheng, Theorem A.1](https://sites.math.washington.edu/~novik/publications/affine-equivalence-final.pdf#page=25). Iteration proves the stress assertion.

## 3. The numerical induction

For $j=1$ the assertion follows by taking a facet and one opposite vertex across each ridge; these $d$ new vertices must be distinct by flagness. In case of equality there are $2d$ vertices; every vertex has degree at least $2d-2$ by the same argument on its link (the zero-sphere has two vertices), and none is universal because flagness would give a cone. Thus the complement is a matching and the claim follows.

For $j\ge2$ argue by induction on $d$. Write $c(D,i)=\binom Di-\binom D{i-1}$. In (2), the link term is at least $c(d-1,j-1)$. For $d=2j$ this equals $c(d,j)$. For $d>2j$, take a nonneighbor $w$ of $v$; its star lies in $B$, hence restriction gives a surjection $D_j(B)\to D_j(\operatorname{st}(w))$. The target has dimension $g_j(\operatorname{lk}(w))\ge c(d-1,j)$. Pascal's identity now gives the bound.

Equality forces every vertex link to be octahedral by induction. For completeness, fix $v$. Each neighbor $u$ of $v$ has a unique neighbor $w_u$ outside the closed neighborhood of $v$, because the vertex links are octahedral and induced. In the link of $u$, the vertices $v,w_u$ are opposite. Thus $w_u$ is adjacent to every neighbor of $u$ in the link of $v$. Connectivity of the latter link gives a common $w_u=w$. All vertices in the closed neighborhood and $w$ now have their full degree $2d-2$ inside this set. Connectivity proves these are all vertices, and flagness gives the cross-polytope boundary. Conversely this boundary has $h=(\binom dj)_{j=0}^d$ by taking the join of $d$ zero-spheres.
