# Speyer’s whole polynomial as a cyclic-subset convolution with free coextensions

This signed convolution is an input to the [ordinary-flat identity](../proofs/ordinary-flat.md). The left kernel is identified using the established Fink–Speyer K-theory invariant.

Write F(N) for the free coextension of a coloopless matroid N of positive corank: F(N) = (N* + free point)*. It is connected, loopless and coloopless, and all coefficients of its Speyer polynomial are nonnegative by duality and the connected-contraction criterion for free extensions. Loops of N are allowed. For a loopless, coloopless M with b components, fix p ∈ E and for each subset Y write c(Y) = |Y| − rk_M(Y). A cyclic subset is one whose restriction has no coloops (including the empty set). Then

```math
g_M(t) = \sum_{\substack{Y\text{ cyclic}\\ p\notin \mathrm{cl}_M(Y)}} (-1)^{b+1+c(Y)+b(M|Y)}\, g_{M|Y}(-1-t)\, g_{F(M/(Y+p))}(t).
```

The empty restriction has polynomial 1 and zero components. The Y=empty term for connected M is g_(F(M/p))(t). Every term uses an explicitly positive free-coextension factor. The other factor can have either sign; in particular a cyclic subset that is a single circuit in a connected M contributes −(1+t) times its free-coextension polynomial. This sign is a genuine remaining difficulty.

## 1. Left ballot kernel

Use the kernels (L_j,R_j) from the [ballot lemma](ballot-kernels.md). Let L_N(u)=sum_j L_j(N)u^j. For loopless N, removing coloops does not affect L_N. If the reduced matroid N0 is loopless and coloopless, then

```math
L_N(u) = (-1)^{b(N_0)} g_{N_0}(u-1).
```

Here L_empty=1. In fact L_N is the constant equivariant character of the Fink–Speyer invariant F_M^(0,T)(s,t) written in the variable u=st. To see the connection, sum over permutations σ with greedy basis B and complement Q, using rational function

```math
\sum_\sigma \left(\prod_{i<n} \frac{1}{1 - z_{\sigma_{i+1}}/z_{\sigma_i}}\right) \prod_{a\in B}\left(1+\frac{s}{z_a}\right) \prod_{d\in Q}(1+t z_d).
```

The coefficient of s^j t^j has the degree-(n−1) denominator of the ballot lemma with the missing factor at the **last** label. Indeed `1/(1-z_next/z_current)=z_current/(z_current-z_next)`, and these current labels are exactly all but the last. In every internal prefix the initial exponent sum is its length plus the ballot height. Thus its constant Laurent term is exactly the unrestricted-left kernel (L_j). Grouping by B sums the maximal braid-cone fractions over the normal cone of the B-vertex. By the valuation of lattice-point generating functions and polar-cone additivity (lower-dimensional normal faces polarize to cones with lines, whose Hilbert-series valuation is zero), this sum is the lattice generating function of the translated tangent cone at B. (For a non-full-dimensional matroid polytope, use the normal cone with its lineality; this is the same polar identity.) The resulting expression is exactly the equivariant fixed-point formula for F_M^(0,T) in [Fink–Speyer, Theorem 8.5 and §9](https://arxiv.org/html/1004.2403#S8). For loopless/coloopless N it equals h_N(1-st)=(-1)^b(N) g_N(st−1), with h_N defined in [Speyer](https://arxiv.org/abs/math/0603551). A coloop contributes the factor (1+s/z_a), and a loop (1+t z_a); taking the constant coefficient in the independent variables for those labels removes these factors. This follows either from the tangent-cone description (fixed components in every basis) or direct insertion.

## 2. Inverting the right kernel on independent subsets

For coloopless N on m elements set Rbar_j(N)=(-1)^(m−1)R_j(N). The contraction N/I remains coloopless, since coloop removal rank differences are unchanged by contraction of other elements. For a general loopless/coloopless M of rank r, the [compulsory-marker identity](ballot-kernels.md) becomes

```math
g_i(M) = (-1)^{b+r+i-3} \sum_{\substack{X\subseteq E-p\\ p\notin \mathrm{cl}(X)}} (-1)^{|X|} \sum_{j=0}^{i-1} L_j(M|X)\, \overline{R}_{i-1-j}\bigl(M/(X+p)\bigr).
```

For M=F(N) on the new mark p the condition p not in cl(X) is precisely X independent in N: the rank of the free coextension with p deleted is min(|X|,r_N(X)+1), while with p included it is r_N(X)+1. Thus L_j(M|X)=0 for j>0 and L_0=1. Substitution yields

```math
(-1)^{r(N)+k} g_{k+1}(F(N)) = \sum_{I\text{ indep.\ in }N} (-1)^{|I|}\, \overline{R}_k(N/I).
```

The inverse of the alternating independent-subset operator is the same sum without signs. In the composition, an independent set J can be split at every I⊆J, because independence of I in N and J−I in N/I is equivalent to independence of J. The inner sum is (1−1)^|J|. Consequently

```math
\overline{R}_k(N) = (-1)^{r(N)+k} \sum_{I\text{ indep.\ in }N} (-1)^{|I|}\, g_{k+1}\bigl(F(N/I)\bigr).
```

## 3. Cancellation of all noncyclic left subsets

Insert this inverse in the compulsory-marker identity. Put Y=X∪I. For fixed Y the admissible I are exactly subsets of the coloops of M|Y, provided p not in cl_M(Y): the condition I independent over X+p gives rk(Y)=rk(X)+|I| and rk(Y+p)=rk(Y)+1; the converse is immediate from the two equalities. Deleting any of these coloops leaves L_j unchanged. The sign of a term with ordering pair (X,I) is (-1)^(b+1+c(Y)+j+|I|), from r(M/(X+p))=r−rk(Y)+|I|−1. The sum over I is therefore zero unless Y is cyclic, and the sole surviving term then has I=empty. Summing over i gives the stated formula.

## 4. Group by cyclic flats

The closure of a cyclic subset is a cyclic flat. If Y spans F, then M/(Y+p) is obtained from M/(F+p) by adding the |F−Y| loops. Adding a loop to N has no effect on g_(F(N)): in the dual the added element is a coloop before the free extension, so it becomes series to the free mark (every circuit that contains either contains both), hence parallel in the coextension. Speyer g is invariant under parallel extension, e.g. the 2-sum rule with U_(1,3) whose g equals t. Thus, for connected M,

```math
\begin{aligned} g_M(t) &= \sum_{\substack{F\text{ cyclic flat}\\ p\notin F}} A_F(t)\, g_{F(M/(F+p))}(t),\\ A_F(t) &= \sum_{\substack{Y\subseteq F\\ Y\text{ spanning, cyclic in }F}} (-1)^{c(Y)} L_{M|Y}(-t). \end{aligned}
```

The notation F(N) on the right means the coextension operation, not the flat used as subscript. A_F depends only on M|F. Equivalently A_F is (-1)^c(F) times the alternating sum of L_((M|F)* / I)(-t) over the independent flats I of (M|F)*, by duality. This is a finite rank-decreasing expansion with no generic directions or permutations. The open question is how to pair or bound the signed cyclic-flat factors without discarding the positive surplus.
