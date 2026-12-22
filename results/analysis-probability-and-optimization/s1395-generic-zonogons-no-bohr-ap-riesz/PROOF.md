# No Bohr almost periodic Riesz spectrum on generic zonogons, beginning with octagons

This strengthens the finite-rank obstruction of [the transverse toral note](riesz-toral.md) and [its Bohr almost periodic addendum](riesz-toral-ap.md). We use their operator model and the degree decomposition, not a new structure theorem for almost periodic point sets.

Call a uniformly discrete $\Lambda\subset\mathbb R^2$ **Bohr almost periodic** (AP) if for every smooth compactly supported $\rho$, the convolution $\rho*\sum_{\lambda\in\Lambda}\delta_\lambda$ is a uniform limit of trigonometric polynomials on $\mathbb R^2$. There is no restriction on the rank or finite generation of the Fourier–Bohr group.

**Theorem.** Let $\alpha_1<\cdots<\alpha_r$ be real, $t_i>0$, and
\[
 Z(t)=\sum_{i=1}^r[0,t_i(1,\alpha_i)],\qquad
 F=\mathbb Q(\alpha_1,\ldots,\alpha_r),\qquad r\ge2.
\]
If $L^2(Z(t))$ admits a Riesz basis of exponentials with real frequencies forming a Bohr AP set, then
\[
          \dim_F\operatorname{span}_F\{t_1,\ldots,t_r\}\le3.
\]
In particular, with any fixed slopes and $r\ge4$, almost every positive parameter vector gives a polygon admitting exponential Riesz bases but **none** with a Bohr AP frequency set. The same holds for almost every joint parameter choice of slopes and lengths. For an explicit octagon take $\alpha=(0,1,2,3)$ and $t=(1,\sqrt2,\sqrt3,\sqrt6)$; these lengths are independent over $\mathbb Q$. All polygons here have exponential Riesz bases by [Debernardi–Lev, Theorem 1.1](https://arxiv.org/abs/1907.04561). The failure is solely for the AP class; in particular this excludes uniformly discrete spectra with unit counting measure whose Fourier transform is pure point with locally finite support, by the addendum. No assertion about general cut-and-project windows or weaker meanings of almost periodicity is intended. These statements concern area, not arclength.

The main point is that a common $F$-linear change of numerical parameters preserves all *finite* strict incidence patterns for small changes, even if there are additional frequencies with arbitrarily many coincidences. We use finite test matrices of a **fixed** range chosen before perturbing. Neither global order preservation by the $F$-linear map nor openness of the Riesz-basis property under domain perturbation is assumed.

## 1. Strip input

Suppose there is such an AP Riesz basis. The perturbation lemma of [the addendum, §§1–2](riesz-toral-ap.md) gives, on this same bounded domain, a basis realized by a compact embedded smooth toral transversal in **finite** dimension. Briefly, the disjoint smooth bumps of a separated AP point set can be uniformly approximated through two derivatives by a trigonometric polynomial. High local maxima move bijectively by arbitrarily little; the strict Hessian condition on those maxima gives an embedded transverse critical set on the torus of the finitely generated approximant, and small uniform frequency displacement preserves the basis. This is why the original AP group need not be finitely generated.

Use [the transverse note, Theorem A and §§2–5](riesz-toral.md). To make precise which inputs are needed, write $n=2+k$ and let $V$ be the real $2\times n$ matrix of the finite flow after orbit-closure reduction. The return set of the flow $V^T$ through a compact embedded smooth transversal $Y\subset\mathbb T^n$ supplies the basis. The component parametrizations are
\[
 y_i(s)=P_i s+V^T h_i(s)\pmod{\mathbb Z^n},
       \qquad s\in\mathbb T^k,\quad i=1,\ldots,l,
\]
where $P_i$ is integral of size $n\times k$, $h_i$ periodic continuous, and $[P_i,V^T]$ invertible. In particular
\[
 K_i=\ker_{\mathbb Z}P_i^T,\qquad h_i^0=[\mathbb Z^k:P_i^T\mathbb Z^n]
\]
have rank two and finite index respectively (the latter notation denotes an integer, not a function). Fix integral bases $a_i,b_i$ of $K_i$ oriented by $\det(Va_i,Vb_i)>0$. As in §5 of that note, the bivector
\[
 z=\sum_i h_i^0\, a_i\wedge b_i
\]
is decomposable over $\mathbb Q$. Indeed any two real kernel planes must meet in a nonzero vector. Otherwise $[P_i,-P_j]$ would be onto; composing a linear right inverse with the bounded periodic corrections as in that proof gives a Brouwer fixed point and a forbidden common point of the two components. Thus the summands wedge pairwise to zero, so $z\wedge z=0$; $z\ne0$ by its evaluation on $V$. This uses embedded disjoint components, not connectedness.

Most importantly, the finite-range replacement in §3, formula (4) of that note gives finitely many fixed complex polynomials $f_{i,l'}$ on $\mathbb R^2$, zero for $l'\in\mathbb Z^k$ outside a fixed ball of radius $R$. On
\[
 I_u=\{m\in\mathbb Z^n:u-Vm\in Z(t)\}
\]
there is a matrix
\[
 A(u):\ell^2(I_u)\longrightarrow
        \mathcal H:=\bigoplus_{i=1}^l \ell^2(\mathbb Z^k),
 \qquad A_{i,j;m}(u)=f_{i,j-P_i^Tm}(u-Vm),                    \tag{1}
\]
uniformly bounded and uniformly invertible for almost every $u\in\mathbb R^2$. The finite-range replacement is an operator norm approximation on the original strip, obtained by expanding the bounded phase factors and approximating the periodic multipliers by finite Fourier sums. The original degree identity, §4 formula (9), reads
\[
       |Z(t)|=\sum_i h_i^0\det(Va_i,Vb_i)
              =(\bigwedge\nolimits^2 V)(z),                    \tag{2}
\]
identifying $\bigwedge^2\mathbb R^2$ with $\mathbb R$ by the usual determinant. We will need this identity for deformed parameters, not just the original scalar equality.

## 2. Deformations and local patterns

Let $E\subset\mathbb R$ be the finite-dimensional $F$-vector space spanned by the $t_i$ and all entries of $V$. For $\tau\in\operatorname{Hom}_F(E,\mathbb R)$ put $t^\tau_i=\tau(t_i)$ and $V^\tau_{ij}=\tau(V_{ij})$. Identify this parameter space with an ordinary real vector space by taking the values on any $F$-basis. We work near the inclusion $\tau_0$; positivity of the lengths and the signs of the finitely many kernel determinants persist, and the combined linear maps
\[
           m\longmapsto(V^\tau m,P_i^Tm)
\]
remain uniformly invertible over the reals. Define $I^\tau_u$ and $A^\tau(u)$ by (1) with the deformed data, **without changing the polynomials or the $P_i$**.

All facet inequalities of $Z(t)$ have normals in $F^2$ and right-hand sides $F$-linear in the lengths, with the same coefficients after deformation. Indeed take both signs of $(-\alpha_i,1)$; the support value is the sum of the positive parts of the evaluations on the generating segments. The signs are fixed by the slope order. These suffice since every edge of a planar zonogon is parallel to a generator (the exposed face is the sum of the exposed segment faces).

Fix finitely many integer labels $m$. Off the lines supporting the corresponding translated polygons, a sign pattern specifies strict linear inequalities in $u$ with coefficients in $F$ and right sides $\tau(c)$ for some fixed $c\in E$. Whether a given pattern is feasible is unchanged near $\tau_0$. To see this, eliminate both coordinates by Fourier–Motzkin elimination: compare every lower bound strictly with every upper bound, retaining constraints independent of the eliminated variable. If there are no lower or no upper bounds, the remaining one-sided bounds cause no obstruction. The final finite list is of the form $0<\tau(c')$, $c'\in E$. Zero right-hand sides stay exactly zero, and nonzero ones keep their sign. There are only finitely many patterns in question.

In particular, if $\tau_s\to\tau_0$, $u_s\to u_*$ and these strict signs stabilize along the sequence, the old arrangement has an open chamber with these signs whose closure contains $u_*$. Indeed the weak inequalities hold at $u_*$ and one can interpolate toward any old strict solution. Consequently any uniform bound valid a.e. on that old chamber for a continuous expression holds at the limit of its corresponding deformed values. We use strict signs only: for each parameter we may discard the countable union of translated supporting lines in the $u$ plane.

## 3. Transferring both inverses at finite range

The deformed matrices are uniformly bounded already from (1): every column has boundedly many rows, and every row has boundedly many columns by the uniform combined inverse bound and boundedness of the deformed polygons; entries are bounded. All statements below are on the actual column space $\ell^2(I_u^\tau)$, not on extra zero columns. Let $\delta>0$, $0<\rho<1$ satisfy
\[
 \|I-\delta A^*A\|,\quad\|I-\delta AA^*\|\ \le\ \rho
\]
for the original data, uniformly a.e., possible by uniform invertibility. For a positive integer $N$ define the two deformed defects
\[
 L_N=(I-\delta (A^\tau)^* A^\tau)^N,\qquad
 R_N=(I-\delta A^\tau (A^\tau)^*)^N.
\]
There is a constant $C$ independent of $N,u,\tau$ in the fixed initial neighborhood above such that each row and each column of either defect has at most $C(1+N)^n$ possible nonzero entries. We verify this and the local-pattern reduction together.

The matrix is covariant under $(u,m,(i,j))\mapsto(u+V^\tau g,m+g,(i,j+P_i^Tg))$ for $g\in\mathbb Z^n$. Two input labels $m,m'$ sharing an output row satisfy
\[
 |V^\tau(m-m')|\le\operatorname{diam} Z(t^\tau),\qquad
 |P_i^T(m-m')|\le2R.
\]
Thus $|m-m'|$ is uniformly bounded. Starting at an input anchor we can therefore translate the anchor to $m=0$, putting $u$ in a fixed bounded box and all input labels reached in at most $2N$ steps within $O(1+N)$ of zero. Output labels are then bounded similarly by (1). Starting instead at an output anchor $(i,j)$, first translate so $j$ is one of a fixed finite list of representatives modulo $P_i^T\mathbb Z^n$. Then translate further by $g\in K_i$ so $u$ lies in the half-open parallelogram spanned by $V^\tau a_i,V^\tau b_i$. This stays in a fixed bounded box without changing the new $j$. Every possible first input now obeys uniform bounds on $V^\tau m$ and $P_i^Tm$, so is uniformly bounded. Again the paths of length at most $2N$ use only labels within $O(1+N)$ of zero. The identity paths cause no difficulty, including at an output with no adjacent input. Counting these labels proves the claimed polynomial bound; the defects are self-adjoint.

For each **fixed** $N$, after further shrinking the neighborhood of $\tau_0$, every entry of both defects has modulus at most $2\rho^N$ for a.e. $u$. Otherwise take a violating sequence with $\tau_s\to\tau_0$, choosing points off all translated lines. Anchor as above, which preserves avoidance of the lines. Pass to a subsequence on which both endpoint labels are fixed, $u_s$ converges, and the strict signs for all potentially visited input labels stabilize. The labels to test lie in a fixed finite ball, enlarged if necessary to cover all old and new parameters with the anchored $u$ in a slightly larger fixed box. For fixed signs the defect entry is a finite sum of products of continuous expressions (1) and their conjugates, with all input memberships fixed. By §2 its limiting value is a limit of values on an old open chamber. The old a.e. norm bound on that chamber gives modulus at most $\rho^N$, a contradiction.

Now choose $N$ large enough that $2C(1+N)^n\rho^N<1$, **then** take the neighborhood supplied for this $N$. The Schur test gives $\|L_N\|,\|R_N\|<1$ uniformly. In particular the deformed matrices are uniformly invertible a.e.: the two positive Gram operators have spectra bounded away from zero by the norm bounds on the powers, giving bounded-below synthesis and adjoint. This argument makes no assumption that the deformed matrices themselves arise from a transverse manifold or that the new flow is dense.

## 4. Trace and signature

We include the trace argument to distinguish it from a statement about actual Riesz spectra on nearby domains. Fix one such $\tau$ and let $B(u)$ be the inverse of $A^\tau(u)$, extending input or output labels by zero outside $I^\tau_u$ as appropriate. It is measurable and covariant, for instance by the uniformly convergent Gram-inverse series on the fixed output space. Put
\[
 C_{i,j,m}(u)=A^\tau_{i,j;m}(u)\,B_{m;i,j}(u).
\]
In these expressions columns absent from the strip give zero. The two exact diagonal identities a.e. are
\[
 \sum_{i,j} C_{i,j,0}(u)=\mathbf1_{Z(t^\tau)}(u),\qquad
 \sum_m C_{i,j,m}(u)=1 .
\]
These sums are finite from the $A^\tau$ factor. Integrate the first over the plane. In the $i$-th sum write $j=j_0+P_i^Tg$ using representatives $j_0$ as above and $g$ modulo $K_i$. By covariance and a translation of $u$ the resulting integral for $j$ is that of $C_{i,j_0,-g}$ over the plane. Split this plane into translates of the above fundamental parallelogram by $V^\tau h$, $h\in K_i$. The summands become $C_{i,j_0,-g-h}$ on that parallelogram. Together $-g-h$ run through all integer input labels once, and the second diagonal identity applies. There is no convergence issue: before relabeling only finitely many rows enter for $m=0$, and after relabeling only finitely many columns enter on each bounded cell for the fixed output anchor by the combined inverse bound. Thus
\[
      |Z(t^\tau)|=\sum_i h_i^0\det(V^\tau a_i,V^\tau b_i)
                = \det(V^\tau a,V^\tau b),                       \tag{3}
\]
where $z=a\wedge b$ over $\mathbb Q$ as in §1.

On the other hand the area of this zonogon equals
\[
      \sum_{i<j} (\alpha_j-\alpha_i)t_i^\tau t_j^\tau .
\]
Indeed adding a segment increases area by its length times the previous orthogonal projection length perpendicular to it, and projected lengths add. Both sides of (3) are quadratic forms on the parameter space. Agreement on an open neighborhood makes them identical.

Put $s=\dim_F\operatorname{span}_F\{t_i\}$. The map $\tau\mapsto(t_i^\tau)_i$ has real rank $s$, by extending an $F$-basis of that span to one of $E$. On its image, the area form is strictly negative on the codimension-one subspace $\sum_i x_i=0$: indeed
\[
  \sum_{i<j}(\alpha_j-\alpha_i)x_i x_j
     =-\sum_{j=1}^{r-1}(\alpha_{j+1}-\alpha_j)
                    \left(\sum_{i\le j}x_i\right)^2
       \quad\text{when }\sum_i x_i=0 .
\]
The image contains the positive vector $t$, so this subspace has dimension $s-1$. Taking a linear right inverse onto the image gives an $(s-1)$-dimensional strictly negative subspace in parameter space. The determinant of two two-vectors of real linear forms, however, has negative index at most two: it vanishes on the joint kernel of the first two-vector's coordinates, of codimension at most two. Hence $s-1\le2$, proving the theorem. For fixed slopes the field $F$ is countable; dependence for generic lengths is excluded by countably many proper hyperplanes, and the joint assertion follows by Fubini (the exceptional relations can be described by countably many rational functions of the slopes).
