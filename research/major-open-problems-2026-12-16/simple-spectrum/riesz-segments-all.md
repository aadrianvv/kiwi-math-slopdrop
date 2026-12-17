# Exponential Riesz bases for length measure on all finite unions of segments

**Theorem.** Let $S\subset\mathbb R^d$ be any finite union of nondegenerate line segments, with length measure $\sigma$. There exists a real-frequency exponential Riesz basis of $L^2(\sigma)$. This includes separated fragments on the same line and arbitrary families of parallel lines. Equivalent norms give the same conclusion for measures with densities bounded above and below by positive constants relative to $\sigma$.

In particular **every polygonal boundary** admits such a basis, answering [Kolountzakis–Lai, §6.3, Question 3](https://arxiv.org/pdf/2507.00581#page=25), including the earlier [Lai–Liu–Prince, §7 Questions 2 and 4](https://arxiv.org/pdf/2005.13802#page=27) about crossing segments and triangle or square boundaries, and the [Lai–Sheynis square question](https://arxiv.org/pdf/2309.14625#page=3). This concerns length, not area. It gives Riesz bases, not orthogonal bases or tight frames. The simpler explicit square and triangle formulas are not used.

The proof is standalone apart from the integer-spectrum theorem of Kozma–Nitzan. The main construction reserves finitely many modes in one direction for a group of frequencies addressing a single mode of a different direction. Very wide but finite windows shield those reserved modes. Every other slot in a window is itself filled by one exponential.

## 1. Lines, coordinates and the starting bases

Write $e(t)=\exp(2\pi i t)$. In dimension one use the finite-interval theorem of [Kozma–Nitzan](https://arxiv.org/pdf/1501.05257#page=1): for a finite union of intervals in $[0,1]$ there is an exponential Riesz basis with frequencies in $\mathbb Z$. In dimensions above two a generic linear projection to the plane is nonconstant on every supporting line, takes distinct parallel lines to distinct parallel lines and nonparallel directions to nonparallel directions. These conditions exclude finitely many proper polynomial zero sets (for parallel lines, test a direction and an independent displacement). After merging collinear pieces the map is one-to-one up to finitely many crossings. The projected measure has constant positive densities on the lines, so frequencies pull back by the transpose. Work henceforth in the plane with all pieces on each affine line merged into a finite union of intervals.

We record a scalar-to-vector construction. On lines numbered $j=1,\ldots,r$ let the parameter sets $E_j$ lie in a common interval of length one. Set $F_k=\{t:\#\{j:t\in E_j\}\ge k\}$. For each positive-measure $F_k$ take a Kozma–Nitzan integer spectrum $\Lambda_k$ by translating, setting $\Lambda_k=\varnothing$ otherwise. Take distinct nodes $z_j$ on the unit circle, $V_{jk}=z_j^{k-1}$. Then the columns
\[
                (V_{jk}e(nt)|_{E_j})_{j=1}^r,\qquad n\in\Lambda_k,
                \tag{1}
\]
form a Riesz basis of $\bigoplus_j L^2(E_j)$. Indeed the scalar sums $f_k$ synthesize boundedly on the whole parameter interval by integer orthogonality. At $t$ of multiplicity $b$ invert the square Vandermonde matrix of the active rows and columns $1,\ldots,b$. This boundedly identifies the output with $\bigoplus_k L^2(F_k)$. In row $k$ the transformed synthesis gives $f_k|_{F_k}$ plus bounded terms only from columns with index $>b\ge k$. The finite upper triangular system has invertible diagonal. If all lines are parallel, use common Cartesian coordinates $(t,y_j)$ after a scaling and translation, and $z_j=e(\epsilon y_j)$ for small positive $\epsilon$. Formula (1) is the desired basis.

Suppose there are at least two directions. A class is all lines of one direction. Arrange the finitely many classes in a directed cycle; for class $i$ use $i-1,i+1$ for its predecessor and successor, which may coincide with each other but not with $i$. Choose one distinguished line numbered 1 in each class. On line $j$ of class $i$ choose origin $o_{ij}$ at its intersection with line 1 of class $i-1$, and use
\[
              x=o_{ij}+t v_i,\qquad t\in E_{ij}.
\]
Take $v_i$ parallel to class $i$, scaled so that the convex hull of the closure of the union of the $E_{ij}$ has length one. Ignore the fixed positive length factors in the norm. Thus the union has intervals up to both endpoints of a length-one interval. Define distinct real numbers $c_{ij}$ by $o_{ij}=o_{i1}+c_{ij}v_{i-1}$. With sufficiently small $\epsilon_i>0$ take $z_{ij}=e(\epsilon_i c_{ij})$ distinct, and set $\sigma_{ik}=(k-1)\epsilon_i$. Apply (1) on each class. Its index set consists of slots $(i,n,k)$ with $n\in\Lambda_{ik}$. We have a Riesz basis in each class, with columns
\[
             \big(e(\sigma_{ik}c_{ij})e(nt)|_{E_{ij}}\big)_j. \tag{2}
\]
In particular the first column type $k=1$ has equal phases on all lines. In each class, integer labels have bounded multiplicity. The direct sum of the class spaces is the whole output Hilbert space.

## 2. Slow changes to the bases

We give quantitative facts about the reference systems used below. Constants may depend on the fixed geometry and bases (2). A window centered at an integer $M$ with inner radius $a\ge1$ and taper parameter $\epsilon>0$ uses the scalar mask
\[
     \chi(x)=\max\{0,\ 1-\epsilon\log^+(|x-M|/a)\}, \tag{3}
\]
with value 1 at $M$. It is one on the inner interval and zero outside the interval of radius $a\exp(1/\epsilon)$. Here $\log^+ r=\max(0,\log r)$.

**Mask estimate.** For two real label families with uniformly bounded counts per unit interval, the nonnegative matrix
\[
        \frac{|\chi(n)-\chi(m)|}{1+|n-m|} \tag{4}
\]
has operator norm on $\ell^2$ at most $C\epsilon$, uniformly in $a,M$. Indeed let $r_x=\max(a,|x-M|)$. The numerator is bounded by $\epsilon|\log(r_n/r_m)|$. Use Schur weights $r_x^{-1/2}$. For $r_m$ within a factor two of $r_n$, the entries are at most $2\epsilon/r_n$ by Lipschitz continuity of $r_x$, with $O(r_n)$ such columns. For $r_m\asymp 2^j r_n$ or $2^{-j}r_n$ at ratios outside $[1/2,2]$, the denominator is bounded below by a constant times the larger radius, there are $O(2^{\pm j}r_n)$ such columns whenever nonempty, and the weighted row sums are $O(\epsilon(1+j)2^{-j/2})$. The transpose satisfies the same bounds. This proves the estimate, also for sums with summable taper parameters by the triangle inequality.

On each class consider disjoint finite windows of form (3) and write
\[
             \theta(x)=\sum_l a_l'\chi_l(x),\qquad
             \beta(x)=\sum_l b_l'\chi_l(x),\qquad |a_l'|\le R.
\]
The coefficients $b_l'$ can be arbitrarily large, but take the respective taper parameters so small that
\[
            \sum_l (1+|a_l'|+|b_l'|)\epsilon_l\le\epsilon_* . \tag{5}
\]
We can always increase the finite outer radii as needed. Replace (2) in that class by
\[
        u_{n,k}=\big(e((\sigma_{ik}+\beta(n))c_{ij})
                    e((n+\theta(n))t)|_{E_{ij}}\big)_j . \tag{6}
\]
Write $U_i$ for its synthesis and $G_i=U_i^*U_i$. For a sufficiently small fixed $\epsilon_*$, (6) is a Riesz basis with bounds independent of $R$ and of the windows.

Here are details. Both scalar changes have Lipschitz constants at most $\epsilon_*$ by (3) and (5). Expand an entry of the Gram matrix as a finite sum over lines of interval integrals. Both $\int_{E_{ij}}e(ut)\,dt$ and its $u$-derivative are bounded by $C/(1+|u|)$, by integration by parts. Since $|\theta(n)-\theta(m)|\le |n-m|/2$, the change of each Gram entry from (2) is bounded by
\[
 C\,\frac{|\theta(n)-\theta(m)|+|\beta(n)-\beta(m)|}{1+|n-m|}.
\]
By (4) the operator norm change is at most $C\epsilon_*$; choose $\epsilon_*$ for uniform upper and positive lower bounds. For finitely many windows scale both changes from zero to their final values. The synthesis varies continuously in operator norm (only finitely many columns change), and a uniform lower bound preserves surjectivity along the path. Indeed invertibility is open and closed on that path by the common inverse bound. For infinitely many windows the columns stabilize in finite truncations. The lower frame bound passes as well: for smooth functions compactly supported inside the finitely many line intervals, the sampled inner products have summable squared tails uniformly by rapid decay and bounded shifts $|\theta|\le R$. Pass to all functions by density and the uniform synthesis upper bound. Thus the infinite reference system is also complete. Write $U=\bigoplus_i U_i$. All this holds for any choices satisfying (5); neither the number of indices per window nor their locations affect the bounds.


## 3. Protecting selected coordinates

We will also use masks to estimate contributions in the **inverse** reference coordinates. In one class omit its subscript, and let $P$ be the diagonal multiplier by a sum of disjoint masks of form (3), with taper parameters summing to at most $\epsilon'$. The Gram entries of (6) are bounded by $C/(1+|n-m|)$ by the preceding argument. Hence
\[
           \|[P,G]\|\le C\epsilon',
 \qquad \|[P,G^{-1}]\|\le C\epsilon'
\]
by (4) and the inverse commutator identity.

Suppose $B$ synthesizes columns having scalar frequency $\omega$ on the lines of this class and uniformly bounded complex amplitudes on each line. Assume bounded counts per unit interval for the $\omega$'s. These columns are Bessel: partition bounded-multiplicity families into finitely many separated families, or directly majorize each interval by a smooth nonnegative compactly supported function and apply Schur to its rapidly decreasing Fourier kernel. In particular $\|B\|\le C$. If every $\omega$ is outside the mask support, or simply $P(\omega)=0$ as a scalar function, then
\[
                   \|P U_i^{-1} B\|\le C_R\epsilon'. \tag{7}
\]
Indeed the mixed Gram entries are bounded by $C_R/(1+|n-\omega|)$ since the shifted integer differs from $n$ by at most $R$. Thus $\|P U_i^*B\|\le C_R\epsilon'$ by (4), with the scalar difference $P(n)-P(\omega)$. Now commute $P$ through $G^{-1}$ in $U_i^{-1}=G^{-1}U_i^*$. Equivalently, (7) controls the projection onto any indices where $P(n)=1$. Bounded coefficient amplitudes other than one cost a fixed multiplicative factor, by using the separate line contributions. We do not assume any pointwise decay bound on the inverse Gram matrix.

## 4. Making a large target amplitude with a small column norm

For a target class $i$ write $A=i+1$ for its anchor. Write
\[
            v_{i-1}=a v_i+b v_A,\qquad b\ne0.
\]
The coefficient $b$ is nonzero also for two classes. Choose a sequence of integers $M\to+\infty$ such that
$\Lambda_{A,1}-M\to\Gamma$ pointwise on $\mathbb Z$. The limit is a Riesz spectrum on $F_{A,1}$: finite synthesis inequalities pass by stabilization and translation, and the lower frame estimate passes by dominated convergence against the squared integer Fourier coefficients of each function on this set extended by zero to its enclosing unit interval. Expand $e(qt)$, $q=1/2$, on $F_{A,1}$ in the limit basis:
\[
          e(qt)=\sum_{r\in\Gamma} d_r e(rt).
\]
Then $\sum_r |d_r|=\infty$. Otherwise the right side would be a continuous periodic function agreeing at both endpoints with $e(qt)$, impossible since $F_{A,1}$ contains intervals up to those endpoints and they differ by one.

Fix a target error tolerance $\eta>0$ and a large gain threshold $L>1$. We can choose a finite $F\subset\Gamma$, a scalar $G$ of modulus $\ge L$, and a phase vector $\phi$ in the closure of the one-parameter group
\[
             g(y)=(e(y c_{ij}))_j
\]
such that, for each line of $i$,
\[
 \left| G^{-1}\left(e(bq c_{ij})
                   -\sum_{r\in F}d_re(br c_{ij})\right)-\phi_j\right|<\eta.
                   \tag{8}
\]
To see this, partition the pairs $(d_r/|d_r|,g(br))$ for $d_r\ne0$ into finitely many sets of arbitrarily small diameter in a compact torus. One part has divergent sum of $|d_r|$. Choose a representative $(z,\phi)$ of it and a finite subset $F$ with sum of absolute coefficients as large as needed, and take $G=-z\sum_{r\in F}|d_r|$. The bounded first term in (8) is then negligible. All choices in this paragraph can be made once per class.

We record a uniform phase adjustment. For any target slope $n$ and type $k$ of class $i$, and any integer center $M$, one can choose a real shift $\theta$ with $|\theta|\le R$ for which
\[
      |e((a n+b(M+\theta))c_{ij})\phi_j-e(\sigma_{ik}c_{ij})|<\eta
                             \quad\text{for every }j . \tag{9}
\]
Indeed the desired multiplier for $g(b\theta)$ is in the compact group $\overline{g(\mathbb R)}$; a bounded portion of the orbit is $\eta$-dense there by a finite subcover. Since $b\ne0$, the bound $R$ is uniform in $n,k,M$ and can be fixed for all finitely many classes. Its possible growth as $\eta$ decreases does not affect the uniform bounds on (6).

## 5. One group of principal columns

For an as yet unassigned target slot $(i,n,k)$ outside all windows, choose a sufficiently late center $M$ of the sequence in §4. Take the corresponding $\theta$ in (9). On the anchor $A$ insert a new window of (3), with changes in (6) equal on its core to
\[
                    \theta(m)=\theta,\qquad \beta(m)=n .
                    \tag{10}
\]
It is precisely for these potentially large changes that (5) was used. The window will be disjoint from earlier ones, and will avoid all earlier target slots. Its sizes and the ordering of choices are specified below.

For $r\in F\cup\{q\}$ take the frequencies and columns
\[
 \xi_r\cdot v_i=n,\qquad \xi_r\cdot v_A=M+\theta+r,\qquad
                  e(\xi_r\cdot(x-o_{A,1})). \tag{11}
\]
There are $1+|F|$ such columns, accounting for one target and $|F|$ **protected** slots $(A,M+r,1)$, $r\in F$, in the core. There is no further input dimension. Indeed let $w=(w_r)_{r\in F}$ be desired protected data and $u$ the scalar target datum. Put $\kappa=e(\xi_r\cdot(o_{i1}-o_{A,1}))$, independent of $r$ since the two origins lie on the distinguished line of $i$. Choose coefficients
\[
                   y=z_q=\frac{u}{\kappa G},
        \qquad z_r=w_r-d_r y\quad(r\in F). \tag{12}
\]
This finite square transformation is invertible, with bounded inverse after $F,G$ are fixed, uniformly over all slots and centers. Its forward norm is bounded independently of $F,G$ by the fixed $\ell^2$ norm of the limit coefficients. The raw norm for $w=0$ is at most $C|u|/L$.

On the target class $i$ the ordinary reference column is unmodified. Each principal column in (11) restricts on line $j$ of $i$ to
$\kappa e(nt)e((a n+b(M+\theta+r))c_{ij})$.
By (8) and (9), for $w=0$ the combination (12) agrees with $u$ times (2) up to an amplitude error of at most $2\eta |u|$ on each line, at this same slope $n$. For the $w$ part the slope is also $n$, with amplitudes bounded by $|F|^{1/2}\|w\|_2$.

On the anchor $A$ the columns in (11) restrict on line $j$ to
\[
               e(n c_{Aj})e((M+\theta+r)t).
\]
Thus for $r\in F$ these are **exactly** the reference columns at the protected slots, by (10) and $M+F\subset\Lambda_{A,1}$. The $q$ column has the matching common phase, so we can approximate it in the anchor space by a finite partial sum of the limit expansion, transported to actual reference columns. More precisely at step $l$ choose finite $F'_l\supset F$ in $\Gamma$ so the error of the expansion on $F_{A,1}$ is at most $\delta\,2^{-l}$ with $\delta>0$ to be fixed. Require $M+F'_l\subset\Lambda_{A,1}$ and all these indices in the window core. Then on the whole anchor the error is at most $C\delta\,2^{-l}$ since the number of lines is bounded. Its inverse reference coordinate error is also at most $C\delta\,2^{-l}$. The partial sum has coefficients $d_r$ at all the protected slots of this group and is zero at all other protected slots. Consequently (12) contributes the prescribed $w$ there, with a total error operator of norm $\le C\delta$ after summing all steps. Outside protected slots the total contribution of all the anchor $u$ parts has norm at most $C/L$: for each anchor, the scalar slopes $M+\theta+r$ in (11) are separated with a uniform lower bound, also between groups by the disjoint core choices and (5) (for $q$ use the core containing this real label too). Apply the scalar Bessel estimate and (12). The anchor $w$ part has no error anywhere.


## 6. Choosing the windows and filling the other slots

There are three kinds of slots: protected $W$ as just described, helpers $H$ (every other reference slot in the chosen windows), and ordinary targets $U_{\rm ord}$ outside those windows. The artificial data are denoted $(w,h,u)$ in this order. A helper slot is filled by exactly one column. A group of principal columns is evaluated principally in its target and anchor classes. Call its restrictions to all other classes **external**. For a helper call every class except its own external.

We arrange two simultaneous forms of shielding, using (7).

* The windows of (10) have an inner core containing $M+F'_l$ and $M+q$, with radius at least one. Their masks sum on each class to a multiplier one at $W$ and zero at ordinary targets. Use taper parameters satisfying (5) and also with sum so small that in (7) the bound, even for the $|F|^{1/2}$ amplitude cost in the target $w$ part, is at most $\delta$ up to fixed class constants. The target $u$ part has bounded amplitude. Hence all contributions **in the target class** from either input into protected coordinates have norm at most $C\delta$. More explicitly, for slope $n$ at an ordinary target, its finite block maps $(u,w)$ boundedly into its tuple of line amplitudes with norm $\le C(1+|F|^{1/2})$. Apply (7) separately on each line to the resulting scalar amplitude sequences with frequencies $n$ of bounded multiplicity. All these $n$ are outside the windows.
* Around each such window use a second mask equal to one on the entire closed window, supported in a larger finite interval, and again with taper parameters summing sufficiently small for (7) with error $\delta$. These larger intervals are disjoint within each class. Require **every** external scalar slope in a class to lie outside all its larger intervals. Also require bounded counts per unit interval for these slopes, uniformly independently of the window sizes and $F$. Then (7) gives total external contributions into $W\oplus H$ of norm at most $C\delta$ in raw coefficients. Their total norm into all output coordinates is bounded by a fixed constant, by Bessel.

For clarity here is the precise induction realizing the requirements. Enumerate all slots. At step $l$ choose the first not yet assigned to a previous group or window as ordinary target $(i,n,k)$. Fix $F'_l$ and the core radius for the new anchor window as in §5. For its taper parameter use the bound $|a_l'|\le R,\ |b_l'|=|n|$ in (5), and also bound the two new taper parameters by constants times $2^{-l}$ as required by the shielding estimates. This determines finite radii for the window and its larger interval **before** choosing $M$. Take $M$ in the subsequence of §4 sufficiently large for $M+F'_l\subset\Lambda_{A,1}$, for the larger interval to avoid all previous larger intervals of that class, and for it to avoid all previous target slopes and external slopes of that class. These are finitely many constraints. Adjust $\theta$ by (9), with bound $R$. For each class $J$ other than $i,A$, the vector $v_J$ is a linear combination of $v_i,v_A$ with a nonzero coefficient on $v_A$. Thus for the fixed target all external slopes in (11) tend to infinity in modulus as $M\to\infty$, uniformly in this bounded adjustment. They can be kept outside all earlier larger intervals of their classes and at distance at least one from earlier external slopes. Within (11) the differences for such $J$ are a nonzero fixed multiple of $r-r'$; the latter have modulus at least $1/2$. This gives the asserted uniform local counts. Avoid equality with the finite list of all earlier frequency vectors as well.

Now assign all as yet unassigned slots of the entire closed anchor window: its selected $W$ slots have their columns already; each remaining slot $(A,m,k')$ is a helper. Use one frequency $\xi$ with
\[
      \xi\cdot v_A=m+\theta(m),\qquad
      \xi\cdot v_i=\sigma_{A k'}+\beta(m)+T ,
\]
and the phase origin $o_{A,1}$. Here $\theta,\beta$ denote the actual functions of the new window. Choose $T$ arbitrarily large with $|e(Tc_{Aj})-1|<\delta$ for all $j$ by simultaneous recurrence (returns of integer multiples in a compact torus). On its own class the column is thus (6) with componentwise amplitude error at most $\delta$. These errors synthesize with norm at most $C\delta$ since the scalar slopes in (6) are uniformly separated at distinct integers by (5) and have bounded multiplicity. For every other class the slope escapes to infinity in modulus with $T$, since its direction is not parallel to $v_A$. Choose the helpers successively to impose all external separations, larger-interval exclusions and avoidance of earlier full frequency vectors. Each window has only finitely many slots, regardless of size. Future placements of larger intervals avoid all these external slopes. This proves both shields.

At every finite step only finitely many slots have been assigned. A selected ordinary target will never be put in a window later, and every slot is eventually assigned by the first-unassigned rule. The windows are disjoint by class. The inductive description uses only the uniform bounds proved for any resulting reference system; no knowledge of its future dual functions is required.

## 7. Bounded inverse

Compose actual synthesis with the direct sum of (12) on the input, the identity on helper inputs, and the full inverse reference synthesis on the output. We obtain on the three coordinate spaces $W,H,U_{\rm ord}$ the following block bounds:
\[
 \begin{pmatrix}
 I+O(\delta)&O(\delta)&O(\delta)\\
 O(C_F)& I+O(\delta)& O(\eta+1/L+\delta)\\
 O(C_F)& O(1)& I+O(\eta+1/L)
 \end{pmatrix}. \tag{13}
\]
Here $C_F$ denotes a bound allowed to depend on the fixed finite sets of §4. All other implied constants are independent of $L,\eta,F,\delta$; (7) is used with the small taper parameters chosen **after** $R,F$ are fixed. To check (13), the anchor computation of §5 gives its protected identity with small error, and the two shields control the other protected contributions. In the helper row only the own-class helper columns give its identity. External helper errors there are shielded. Target-class $w$ contributions to ordinary and helper rows can cost $C_F$, but the target-class $u$ errors are $O(\eta)$ by the bounded multiplicities and Bessel, since each ordinary target corresponds to exactly (2). Anchor or external $u$ contributions are $O(1/L)$ by (12) and Bessel. Helper contributions in the ordinary row require only a fixed upper bound. These estimates apply to finite data first and give bounded extensions.

First choose $\eta$ small and $L$ large, so that the bottom-right two-by-two block at small $\delta$ is boundedly invertible with fixed bounds, by perturbation of a unit lower triangular matrix with bounded off-diagonal. Fix the finite sets and gains of §4 and their $C_F$ and the finite shift bound $R$. Then take $\delta$ so small that the entire matrix (13) is invertible by perturbation of its block lower triangular version with first row $(I,0,0)$. This is consistent with the induction in §6. Finally the direct sum of the finite square changes (12) is onto the whole raw coefficient space with bounded inverse because there are finitely many class choices of $F,G$ and all additional factors are unimodular. The reference synthesis is an isomorphism by §2. Thus the exponential synthesis itself is an isomorphism, as required.

## Prior results and scope

[Iosevich–Lai–Liu–Wyman](https://doi.org/10.1093/imrn/rnz318) proved existence of Fourier frames for polytopal boundaries. [Kolountzakis–Lai](https://arxiv.org/abs/2507.00581) excluded tight exponential frames for closed polygonal curves and asked about bases. The structured-spectrum obstruction of [Lai–Sheynis](https://arxiv.org/abs/2309.14625) does not apply to the frequency sets assembled here. [Kolountzakis–Shi–Wu](https://arxiv.org/abs/2512.19872) study orthogonal spectra, not arbitrary Riesz bases. Asipchuk et al.'s construction for [planar domains](https://doi.org/10.1007/s40840-026-02112-7) uses bases on one-dimensional cross-sections to treat two-dimensional Lebesgue measure and does not give a basis for the singular measures above. No exact previous result for arbitrary finite segment unions was found in the targeted search; priority remains provisional.
