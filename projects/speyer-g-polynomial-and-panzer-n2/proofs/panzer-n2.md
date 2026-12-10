# Panzer’s second invariant for three graph families

For the three families below the cycle matroids are connected. In the expansion $`g_M(t)=t\sum_{j\ge 0}N_j(M)(1+t)^j`$, the coefficient studied here is $`N_2(M)=-g_M''(-1)/2`$; this uses the vanishing of $`N_1`$ for connected graphic matroids.

**Theorem.** For $`n\ge3`$,

```math
N_2(K_{3,n})=N_2(K_{1,1,1,n})=-\frac{n(n-3)}2,
\qquad N_2(K_n)=\frac{1+(-1)^n}{2}.
```

These are the second-invariant consequences of [Panzer’s Conjectures 4.7 and 4.8](https://arxiv.org/html/2506.18788v1#S4.SS2). They neither prove those full-polynomial conjectures nor the conjecture for all planar 3-connected graphs.

## A general two-moment formula

For a graph with connected cycle matroid, let $`g_M(t)=t\sum_j N_j(M)(1+t)^j`$. Work with the cyclic-flat lattice $`\mathcal Z`$, rank $`R=r(E)`$, nullity $`\ell(F)=|F|-r(F)`$, $`L=\ell(E)-1`$. A Schubert chain has heights $`h(y)=\ell(F)`$, with $`F`$ the last chain flat of rank at most $`y`$, $`1\le y\le R-1`$. Admissible rook positions in row $`y`$ have columns $`x=h(y)+1,\ldots,L`$. For $`y<z`$, the number of increasing pairs of columns is

```math
\binom L2-\tfrac12 h(z)(h(z)-1)-Lh(y)+h(y)h(z).
```

Write $`S_1=\sum_y h(y)`$, $`S_w=\sum_y y h(y)`$, and $`S_{w2}=\sum_y y h(y)^2`$. Summing pairs yields

```math
N_2(S_C)=\binom{R-1}2\binom L2+\tfrac12 S_1^2-\tfrac12 S_{w2}
+(L+\tfrac12)S_w-(L(R-1)+\tfrac12)S_1.
```

Use the weighted cyclic-flat-chain formula of [Panzer, §3.1–3.2](https://arxiv.org/html/2506.18788v1#S3). Its chain weight is $`\prod -\mu(A,B)`$ over consecutive pairs. The aggregate for one transition is $`-\mu(A,B)`$, and for two ordered transitions is the product of the two factors, by summing interval-chain weights between the fixed transitions (the sum is the zeta function). Thus the aggregate $`S_1^2`$ is

```math
\sum_{A<B}(-\mu(A,B))\left[X^2 D^2+2u_A XD\right],
\quad X=\ell(A),\quad D=r(B)-r(A),
```

where $`u_A`$ is the aggregate $`S_1`$ on the lattice of the restriction to $`A`$. Since the one-rook count is $`(r(A)-1)(X-1)-S_1`$, Panzer’s connected graphic $`N_1=0`$ and direct-sum multiplicativity give $`u_A=(r(A)-1)(X-1)+b-1`$ when the graphic restriction has $`b`$ matroid components.

Define $`m_j(A)=\sum_{B\ge A}\mu(A,B)(r(B)-r(A))^j`$. The transition contribution to $`S_w`$ is $`X(\binom{r(B)}2-\binom{r(A)}2)`$, and to $`S_{w2}`$ it is the same expression with $`X^2`$ instead of $`X`$. The resulting general formula is

```math
N_2(M)=\binom{R-1}{2}\binom L2-\sum_A\{\alpha_A m_2(A)+\gamma_A m_1(A)\},
```

```math
\alpha_A=\frac{X(X+2L+1)}4,\qquad
\gamma_A=X\left[X\left(\frac{r(A)}2-\frac34\right)
+b-\frac{r(A)}2-\frac34+L\left(r(A)-R+\frac12\right)\right].
```

The empty flat contributes zero regardless of conventions for $`b`$.

## Complete bipartite and four-partite joins

Let $`s=0`$ in the bipartite case and $`s=1`$ in the join case. Each nonempty cyclic flat has one connected bridgeless block containing two or three of the distinguished vertices, and any allowed subset of $`i`$ leaves. No second nontrivial block is possible because each needs two distinguished vertices. For two distinguished vertices the nullity is $`i-1+s`$ and rank $`i+1`$, with $`i\ge2`$ for $`s=0`$ and $`i\ge1`$ for $`s=1`$. For three distinguished vertices the nullity is $`2i-2+3s`$ and rank $`i+2`$, with $`i\ge2`$ for $`s=0`$ and $`i\ge0`$ for $`s=1`$. In the $`s=1`$ case this is the induced block of the join containing the clique edges.

The upper interval is Boolean of dimension $`n-i+1`$ or $`n-i`$ respectively, with rank increment equal to subset size. Hence $`m_1,m_2`$ vanish unless the gap is 1 or 2. At gap 1 both moments are $`-1`$, giving contribution $`(R-2)\binom X2`$ after subtraction. At gap 2 $`m_1=0`$, $`m_2=2`$ and the contribution is $`-\binom X2-(L+1)X`$. The relevant counts are $`n,3`$ at gap 1, and $`\binom n2,3n`$ at gap 2 for the three- and two-vertex types. The excluded three-vertex $`i=1`$ case for $`n=3,s=0`$ has formal $`X=0`$ and contributes zero. Substitute $`R=n+2`$, $`L=2n-3+3s`$ to obtain

```math
N_2=n[L^2+(n-3)L+(3-n)/2]-3nL(n-2+s)=-n(n-3)/2.
```

## Complete graphs

A cyclic flat of $`K_n`$ is a vertex partition with $`a`$ singleton blocks and $`b`$ clique blocks of size at least three. Put $`k=a+b`$. Its rank is $`n-k`$ and its nullity $`X`$ is the sum of $`\ell(K_m)=(m-1)(m-2)/2`$ over nontrivial blocks. Upper intervals partition these $`k`$ atoms. The only forbidden block type is two singleton (light) atoms together. Möbius multiplicativity over blocks and the defining sum of Möbius values show that the exponential generating function of weighted upper partitions is $`\phi(x,y)^u`$, $`\phi=1+x+y+x^2/2`$, with $`u`$ marking upper blocks. Indeed at $`u=1`$ the Möbius sum is zero for every nontrivial interval with top, and is one on empty, singleton, and the forbidden two-light case, the last having only the all-singleton partition. The exponential formula then gives the power $`\phi^u`$.

The EGF for $`m_j`$ is $`f_j=(K-u\partial_u)^j\phi^u|_{u=1}`$ with $`K=x\partial_x+y\partial_y`$. Substitute $`x=z,y=Y=e^z-1-z-z^2/2`$. To insert $`X`$ and $`X^2`$ before substitution use

```math
W_1(f)=Y_1 f_y,\qquad W_2(f)=Y_2 f_y+Y_1^2 f_{yy},
\quad Y_1=e^z(1-z+z^2/2)-1,\quad Y_2=Y_1+e^zz^4/4.
```

These mark one or two sums of clique nullities. Use $`D_z=z\partial_z`$ for $`n`$ after substitution and $`K,y\partial_y`$ for $`k,b`$ before substitution. With $`\mathcal L=D_z(D_z-3)/2`$, which marks $`L=n(n-3)/2`$, the two sums to subtract in the general formula have EGFs

```math
A=\tfrac14[W_2(f_2)+(2\mathcal L+1)W_1(f_2)],
```

```math
B=(D_z/2-3/4)W_2(f_1)-W_2(Kf_1)/2+W_1(y\partial_y f_1)
+(-D_z/2-3/4)W_1(f_1)+W_1(Kf_1)/2
+\mathcal L[(3/2)W_1(f_1)-W_1(Kf_1)].
```

The constant-term EGF is $`(D_z-2)(D_z-3)\mathcal L(\mathcal L-1)e^z/4`$. The [included exact symbolic checker](../checks/panzer-n2.mjs) subtracts and simplifies exactly in the Laurent polynomial ring in $`p=e^z`$ over dyadic rationals in $`z`$; the answer is $`(p+p^{-1})/2-1+z-z^2/2`$. Thus the $`n\ge3`$ coefficients in EGF normalization are the asserted parity.

Here are the derivatives needed to make the Laurent-polynomial simplification explicit. Set $`p=e^z`$, $`A_0=p-1+z^2/2`$, and evaluate each derivative after putting $`x=z,y=Y`$. The derivatives of $`f_1`$ are

```math
(f_1)_y=-z,\quad (f_1)_{yy}=-p^{-1},\quad
(Kf_1)_y=-z-A_0p^{-1},\quad
(Kf_1)_{yy}=-2p^{-1}+A_0 p^{-2},\quad
(y(f_1)_y)_y=-z-Yp^{-1}.
```

The remaining two are

```math
(f_2)_y=z^2+z-2A_0p^{-1},\qquad
(f_2)_{yy}=(2z-1)p^{-1}+2A_0p^{-2}.
```

For example, writing $`\lambda=\log\phi`$, direct differentiation gives
$`f_1=K\phi-\phi\lambda`$ and
$`f_2=K^2\phi-2(K\phi)(1+\lambda)+\phi(\lambda+\lambda^2)`$.
The displayed derivative table follows before putting $`\phi=p`$, $`\lambda=z`$.
Inserting it in $`A,B`$, apply $`D_z(z^j p^i)=jz^j p^i+i z^{j+1}p^i`$.
The coefficient of $`z^0`$ in the difference is
$`(p+p^{-1})/2-1`$; the coefficients of $`z`$ and $`z^2`$
are $`1,-1/2`$, and all higher powers cancel. This is an identity
in $`z,p,p^{-1}`$ and only then is $`p`$ specialized to $`e^z`$.
