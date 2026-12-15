# A bit-polynomial implementation without an exact optimum oracle

The square-root rounding guarantees can be attained in deterministic polynomial bit complexity from the graph alone, measured against the **real** SDP optimum. This requires neither an exact SDP optimizer nor any assumption that the exact SDP has interior. The key is to retain all the linear constraints (including the diagonal tests) exactly, and to charge a small additive PSD error to the **bounded** rounding certificate. We also give a single output competitive with every boundary–gap pair, without knowing the outside boundary of the target.

## 1. Model and claims

Let $G$ be a finite undirected graph with positive rational edge capacities $c_e$ (unit capacities in the original problem), $d_i=\sum_{e\ni i}c_e$, and $\Delta=\max_i d_i$. Discard zero edges and loops and combine parallel edges. Let $2\le s=\delta n\le n$ be rational. Denote by $\lambda(B)$ the second-smallest eigenvalue of the **induced**, positive, unnormalized capacity Laplacian on $B$, and put $h(B)=\sum_{e\in E(B,V\setminus B)}c_e/|B|$.

Use the following program with real variables and a trial objective $\lambda>0$. Write $L_{ij}=(e_i-e_j)(e_i-e_j)^*$, $L_x=\sum_{ij\in E}x_{ij} L_{ij}$ and $L_y=\sum_{i<j} y_{ij}L_{ij}$. Demand pairs are unordered, with diagonal demands allowed (they do not enter $L_y$). The variables obey
$$
 \begin{split}
 x_e\ge0,\quad y_{ij}=y_{ji}\ge0,\qquad
 p_i:=\sum_j y_{ij}\ge z_i\ge0,\qquad
 x_{ij}\le c_{ij}\min(z_i,z_j)\quad(ij\in E),\\
 s y_{ij}\le p_i,\qquad \sum_i p_i=1,\qquad
 L_x-\lambda L_y\succeq0 .                                      \tag{1}
 \end{split}
$$
Optionally include, for a supplied rational $0\le h^*\le\Delta$,
$$
 H_x:=\sum_i d_i z_i-2\sum_e x_e\le h^*\sum_i z_i .               \tag{2}
$$
In all cases $0\le H_x\le\Delta$. The normalization $\sum p_i=1$ only fixes the homogeneous scale; $x\ne0$ follows from the diagonal inequalities. In the notation of the rounding papers $H_x$ here is the **normalized** slack because total row mass is one.

With unit capacities and regular degree $\Delta$, (1) and (1)–(2) are [Oveis Gharan–Rezaei's SDP 1 and SDP 2](https://arxiv.org/pdf/1511.02786#page=5) respectively, with a linearization: take $z_i$ down to the maximum incident $x_e$ without worsening (2), since $h^*\le\Delta$. For irregular weighted graphs these are the explicit conventions of the capacitated companion: the row variable dominates the fractions $x_e/c_e$, and one does **not** reduce it to the maximum fraction in (2) when $d_i<h^*$. The distinction matters for the boundary budget.

**Theorem.** If there is positive feasibility, a deterministic algorithm polynomial in the binary input length returns a single set $B$ of size at least $\max(2,3s/8)$ such that, simultaneously for every real feasible witness of the chosen program,
$$
 \lambda(B)\ \ge\
 \frac{a\lambda}{(1+\log(1/\delta))^2}
       \exp\!\left(-A\sqrt{H_x/\lambda}\right).                    \tag{3}
$$
Here $a,A>0$ are absolute. In particular the guarantee applies with the real optimum and $\Delta$ in place of $H_x$, or $h^*$ in place of $H_x$ under (2). The output is not required to satisfy (2) integrally. If positive feasibility fails the algorithm can report that fact.

**Corollary.** With no imposed budget, the same output competes simultaneously with every $S$ of size at least $s$ and $\lambda(S)>0$:
$$
 \lambda(B)\ \ge\
 \frac{a\lambda(S)}{(1+\log(1/\delta))^2}
        \exp\!\left(-A\sqrt{h(S)/\lambda(S)}\right).
$$
Indeed take $x_e=c_e/|S|$ internally, $z_i=1/|S|$ on $S$, and $y_{ij}=1/|S|^2$ on $S\times S$, zero elsewhere. Its objective is $\lambda(S)$ and $H_x=h(S)$. With (2) the same deduction applies for targets with $h(S)\le h^*$. When there is no positive-gap target the integral inequality with a zero right side is automatic for any sufficiently large set.

The statement is not exact optimization of an SDP. Individual approximate trials may succeed even when the exact trial is infeasible; only the certified gap of the rounded set is used.

## 2. Stability of the rounding comparison

For fixed rational $\lambda>0$, impose as **linear constraints**
$$
 \sum_{e\ni i} x_e \ \ge\ \lambda(p_i-y_{ii})\quad\text{for all }i . \tag{4}
$$
These are necessary for (1), and ensure $p_i>0$ iff $z_i>0$, since $p_i-y_{ii}\ge p_i/2$. Keep every other linear constraint exact, including any boundary or slack cap. Relax only the matrix comparison to
$$
 L_x-\lambda L_y\succeq-\varepsilon I,\qquad
                    0<\varepsilon\le\lambda/(1024 n).            \tag{5}
$$

Run the same **continuous** dyadic-scale and local partition rounding procedure as in the [boundary-sensitive](SDP2-BOUNDARY.md) and [capacitated](CAPACITIES.md) companions: use $\ell(u)=j+u/2^j-1$ on $2^j\le u<2^{j+1}$, not a discontinuous bin index. We detail the sole change to its proof. The nonzero tent coefficients $\theta_{i,a}$ at a supported vertex are nonnegative and sum to one, by linear interpolation between two adjacent grid points. Each local map $\Phi_i^a$ has norm at most one. Therefore the final orthogonal sum $X_i=(\theta_{i,a}\Phi_i^a)_a$ obeys
$$
 \sum_i\|X_i\|^2\le n .
$$
The construction of these maps and the demand lower bound use only the exact row, support and spread comparisons: at least half the row mass retains assigned margin one and coefficient at least $1/2$, and at least a quarter of each such row goes outside its terminal cell. Thus $\sum_{i<j} y_{ij}\|X_i-X_j\|^2\ge1/64$. Testing (5) on every coordinate gives
$$
 \sum_{ij\in E} x_{ij}\|X_i-X_j\|^2
 \ge \lambda/64-n\varepsilon\ge15\lambda/1024 .                   \tag{6}
$$
The upper estimate still uses only the linear constraints and the capacities. With $W=\max(1,\lceil200\sqrt{H_x/\lambda}\rceil)$, $J=10^{18}(1+\lceil\log_2(n/s)\rceil)$ and $\gamma$ the largest recorded quotient (zero if none), it is
$$
 \sum_{ij\in E} x_{ij}\|X_i-X_j\|^2
 \le 32 H_x/W^2+C\gamma J^2 2^{2W}.
$$
Indeed on each edge the scale-difference cost is at most $4c_{ij}|z_i-z_j|$, summing to at most $4H_x$, and the local partition certificate uses induced capacity energies. The first term is at most $32\lambda/40000$. It follows that a candidate exists with an actual gap at least half its recorded quotient and satisfying (3) for this trial, with absolute constants. The bit algorithm for this step uses only rational data. No exact positive-semidefiniteness test on the original unrelaxed instance is used in (6).

## 3. Finding a rational point with exact linear constraints

Consider any rational trial $\lambda>0$, rational $\varepsilon>0$, and any optional rational upper bound $H_x\le b$ in addition to (2) if imposed. The following procedure is polynomial in the total bit lengths, **including those of the trial, tolerance and cap**. It either supplies a rational witness with every linear constraint exact and (5), or correctly concludes that there is no witness satisfying all the trial constraints with zero PSD error.

Let $\mathcal P$ consist of all the linear constraints, including (4), without the PSD test. This is a compact rational polytope: all $p_i,z_i,y_{ij}$ lie between zero and one and $0\le x_e\le c_e$. The diagonal tests preclude an all-zero edge vector. We use standard [polynomial-time rational linear programming](https://www.mathnet.ru/php/archive.phtml?jrnid=zvmmf&option_lang=eng&paperid=5239&wshow=paper) and the [Grötschel–Lovász–Schrijver finite-precision central-cut ellipsoid method, Theorem (3.2.1) and its algorithm, pp. 87–88](https://www.mpi-inf.mpg.de/fileadmin/inf/d1/ellipsoid-lovasz.pdf#page=24). The role of relative dimension is as follows.

* By exact rational LP detect emptiness of $\mathcal P$, and if nonempty find affinely independent rational points $v_0,\ldots,v_r$ in $\mathcal P$ spanning its affine hull. Start with $v_0$. Given a partial list, compute a rational basis of the orthogonal complement of the differences from $v_0$. Maximize and minimize each basis functional on $\mathcal P$. A value different from the one at $v_0$ supplies an additional independent point; if there is none the affine hull has been found. One can take vertices throughout, for instance by lexicographic optimization on a chosen optimal face. These are vertices of the original polytope and have polynomial bit lengths by clearing denominators and Cramer's rule. Thus the auxiliary basis computations and LPs stay polynomial, and the number of iterations never exceeds the ambient dimension.
* For $r=0$ test the sole point directly. Otherwise write points as $v=v_0+Tw$ with $T$ the matrix of $v_j-v_0$, $1\le j\le r$. In these coordinates $\mathcal P'$ contains the standard simplex $\mathcal D=\mathrm{conv}(0,e_1,\ldots,e_r)$. It lies in a ball centered at zero of computable polynomial-bit radius $R\ge1$: invert any nonsingular $r$-row submatrix of $T$ and use the coordinate bounds above. Concretely one may use $1+2r\max(1,\Delta)$ times the maximum of one and the induced infinity norm of that inverse.
* Let $M(w)=(L_x-\lambda L_y)(v_0+Tw)$. Throughout $\mathcal P'$, $M(w)\succeq-2\lambda I$, because $L_x$ is positive semidefinite and
$$
 f^*L_y f\le2\sum_i p_i f_i^2\le2\|f\|^2.
$$
If a real exactly feasible $w_*$ exists, the set
$$
 \mathcal K=\{w\in\mathcal P': M(w)\succeq-\varepsilon I\}
$$
contains $(1-\tau)w_*+\tau\mathcal D$ for $\tau=\min(1/2,\varepsilon/(4\lambda))$, by affinity and convexity. Its $r$-dimensional volume is therefore at least $\tau^r/r!$, with a polynomial-bit rational expression. This does not require a positive-volume exact SDP feasible set, or even a rational exact SDP point.

At a rational center, test the linear constraints directly. If they pass, test $M(w)+\varepsilon I$ by rational symmetric elimination. A failed PSD test gives a rational vector $f$ with negative quadratic form, by the same pivot and back-substitution argument as in [the square-root rounding proof, §7](SQRT-ROUNDING.md#7-deterministic-polynomial-implementation). The affine inequality $f^*(M(\cdot)+\varepsilon I)f\ge0$ separates that center from $\mathcal K$. A violated constant inequality certifies emptiness. All entries and the separation vector have polynomial bit lengths in the data and the rational query, by the minor bounds for rational elimination. A nonconstant violated inequality supplies a central cut after relaxing its right side to the value at the query and normalizing its normal to infinity norm one.

Use the cited central-cut algorithm with volume threshold $\tau^r/(2r!)$, these exact cuts and the stated outer ball. In that algorithm the point-output branch is the center accepted by the oracle; our oracle accepts **only actual membership** in $\mathcal K$, so a point returned this way meets every LP constraint exactly, not just within a neighborhood. Otherwise a containing ellipsoid of volume below the required simplex bound rules out exact feasibility. If a constant violation certifies emptiness, stop immediately. In dimension one the same procedure is ordinary interval bisection until width less than the simplex bound. The ellipsoid volume parameter has polynomial encoding length, and the finite-precision algorithm uses polynomial-bit rational centers and polynomially many oracle calls. This establishes the claimed one-sided trial procedure.

## 4. Selecting the trials without knowing the optimum

A positive feasible witness requires a connected component of size at least $s$. Indeed testing component indicators in (1) forbids all cross-component demand, and every positive row needs at least $\lceil s\rceil$ supported entries by the spread constraint. Conversely such a component is an integral witness with zero boundary. Thus positive feasibility is decided just by components, regardless of whether (2) is included.

Assume this test passes. Let $c_-$ be the minimum positive edge capacity in the graph, and set $L=c_-/n^2$. The component witness has gap at least $L$ by the path estimate for a centered unit vector, and has $H_x=0$. Every feasible $\lambda$ is at most $2\Delta$ by (4) and the spread bound. The optimum exists by the normalized compact formulation (with objective bounded by $2\Delta$ and positive feasibility as above).

Use the dyadic trial values $2\Delta,\,\Delta,\,\Delta/2,\dots$ ending at the first value at most $L/2$. Independently use the dyadic caps $b=\Delta,\,\Delta/2,\dots$ ending at the first value at most $L$. For every pair of trial and cap, run §3 with $\varepsilon=\lambda/(1024n)$. On success run §2 on its rational output. Keep the overall largest recorded quotient and its set. The grids have polynomial cardinality and polynomial bit lengths since $\log(\Delta/L)$ is bounded by the input size up to polynomial factors. No evaluation of the exponential guarantee is required.

Fix any real feasible witness with objective $\lambda_*\ge L$ and normalized slack $H_*$. For some trial $\lambda_*/2\le\lambda\le\lambda_*$ and cap $H_*\le b\le2\max(H_*,L)$ this witness is exactly feasible: decreasing the objective weakens both (4) and the matrix test. Hence that pair must give a rational success, with slack at most $b$. Its rounding guarantee implies (3) for the original witness after adjusting absolute constants, since
$$
 \sqrt{b/\lambda}\le2\max(\sqrt{H_*/\lambda_*},1).
$$
For $\lambda_*<L$, the component witness at objective $L$ and slack zero gives a stronger bound. The chosen quotient cannot be smaller than the one for any successful pair, and its actual gap is at least half that quotient. This proves the simultaneous comparison. In particular the algorithm need not decide whether an approximate successful trial was exactly feasible.
