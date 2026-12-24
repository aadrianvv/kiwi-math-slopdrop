# Almost periodic exponential bases after moving one piece: a planar two-versus-three threshold

A Bohr almost periodic (AP) set here is uniformly discrete with its unit counting measure almost periodic: convolution with each compactly supported smooth function is a uniform limit of trigonometric polynomials. Frequencies are real. The unrestricted existence of exponential Riesz bases on all finite unions of axis-parallel rectangles is due to [Kozma–Nitzan](https://arxiv.org/abs/1501.05257). Our question is existence with **AP frequencies**.

**Planar consequence.** For each $r\ge1$, almost every configuration of $r$ disjoint positive axis-parallel rectangles admits an AP exponential Riesz basis if $r\le2$, and admits **none** if $r\ge3$. Here configuration uses ordinary Lebesgue measure in the lower corner coordinates and two side lengths of every rectangle, restricted to interior-disjoint configurations. The same statements hold for common affine images. The negative conclusion does not exclude arbitrary spectra.

The positive result is an all-dimensional two-piece perturbation theorem. The negative result uses the deformed strip identity from [the zonogon obstruction](riesz-ap-zonogons.md). Both use Lebesgue measure, not boundary measure.

## 1. Moving one piece of a lattice tile

Let $L$ be a full lattice in $\mathbb R^d$, with dual $L^*$ and a bounded measurable fundamental domain $D=X\sqcup Y$ modulo null sets. Assume the images of $X,Y$ in the torus $G=\mathbb R^d/L$ are Jordan measurable (null boundary), both have positive measure, and
\[
                     |X|\ne |Y|.
\]
Let $t$ act by an ergodic translation on $G$, equivalently $m\cdot t\notin\mathbb Z$ for all nonzero $m\in L^*$. Suppose $X$ and $Y+t$ are disjoint modulo null sets in Euclidean space, and put $\Omega=X\sqcup(Y+t)$. Then for a vector $v\in\mathbb R^d$, $0<q<1$ and **all sufficiently small real $\epsilon\ne0$**, the frequencies
\[
 \lambda_m=m+\epsilon v\,p_q(m\cdot t),\quad m\in L^*,\qquad
 p_q(\theta)=\sum_{j\in\mathbb Z} q^{|j|} e^{2\pi i j\theta}
          =\frac{1-q^2}{1-2q\cos(2\pi\theta)+q^2}
 \tag{1}
\]
give a Bohr AP exponential Riesz basis on $\Omega$. In particular arbitrarily small AP displacements of the dual lattice suffice. Constants in the Riesz bounds may depend on $\epsilon$.

Indeed, separation for small $\epsilon$ follows from bounded displacement. For any smooth compactly supported $\rho$, the convolution of the counting measure with $\rho$ is the pullback along $x\mapsto(x,t\cdot x)$ of
\[
 (x,\theta)\longmapsto
 \sum_{m\in L^*}\rho\big(x-m-\epsilon v\,p_q(\theta-t\cdot(x-m))\big)
\]
on $(\mathbb R^d/L^*)\times\mathbb T$: reindexing proves periodicity. It is continuous by local finiteness, giving the required uniform approximation by torus trigonometric polynomials.

In the proof below, use Haar probability on $G$ and normalized Lebesgue measure on $\Omega$; normalization by a fixed factor never affects the assertion. Write $X,Y$ also for their images in $G$. Representatives $r(z)\in D$ are unique for almost every $z\in G$. The unitary identification of $L^2(\Omega)$ with $L^2(G)$ uses
\[
                     x(z)=r(z)+\mathbf1_Y(z)t.
\]
Write $P_E$ for coordinate multiplication by $\mathbf1_E$, $T f(z)=f(z+t)$ and
\[
   A=P_X+P_Y T,\qquad
   K=\sum_{j\in\mathbb Z}q^{|j|}T^j,\qquad h(z)=v\cdot x(z).
\]
The exponentials at $L^*$ give the usual orthonormal basis of $L^2(G)$. With this Fourier synthesis already performed on the input side, the synthesis into the identified output is
\[
              S_\epsilon=\sum_{j\ge0}
     \frac{(2\pi i\epsilon)^j}{j!}\, M_h^j A K^j.                 \tag{2}
\]
This follows first on individual characters, on which $K$ has eigenvalue $p_q(m\cdot t)$. The series converges in operator norm, since $K,A$ and multiplication $M_h$ are bounded. This also justifies norm differentiation without any truncation of the lattice.

## 2. The first-order operator

Write
\[
 H=Y\cap(X+t),\qquad B=X\cap(Y+t),\qquad M=H\sqcup B
\]
in $G$. Thus $H$ consists of holes and $B$ of double hits for the unperturbed identification. In fact
$A^*A=P_X+P_{Y+t}$, hence $\ker A=L^2(H)$ and $A$ has closed range, bounded below by one on the orthogonal complement of its kernel. At $z\in B$ the output coordinates $z,z-t$ both receive the same input $f(z)$, and all other output coordinates have no such constraint. Thus the cokernel, meaning $(\operatorname{ran} A)^\perp$, is identified isometrically with $L^2(B)$ by the difference of those two output coordinates divided by $\sqrt2$. This map on the full output is the coisometry onto the cokernel, since the paired coordinates on $B$ and $B-t$ are disjoint and the kernel of the difference map is exactly $\operatorname{ran} A$.

By (2) the derivative from kernel to cokernel is therefore
\[
       \frac{2\pi i}{\sqrt2}
       M_{h(z)-h(z-t)}\ P_B K\big|_{L^2(H)}.                  \tag{3}
\]
For $z\in B$ the vector $r(z)-r(z-t)-t$ lies in $L$ and takes finitely many values by boundedness. It is nonzero almost everywhere by disjointness of the moved pieces in $\mathbb R^d$. Choose $v$ avoiding the finitely many perpendicular hyperplanes of the nonzero values. Then the multiplication in (3) is boundedly invertible.

It suffices to show that the remaining cross operator in (3) is boundedly invertible. Indeed in the input splitting $(\ker A)^\perp\oplus\ker A$ and output splitting $\operatorname{ran} A\oplus(\operatorname{ran} A)^\perp$, the upper left block of $S_\epsilon$ stays invertible for small $\epsilon$. The off-diagonal blocks are $O(\epsilon)$; the lower right Schur complement is $\epsilon$ times (3) plus $O(\epsilon^2)$ in norm. This proves invertibility for all sufficiently small $\epsilon\ne0$ once (3) is invertible.

## 3. Alternating transitions and the inverse cross operator

Along a translation orbit, $B$ marks the first $X$ of a run of $X$'s and $H$ the first $Y$ of a run of $Y$'s. These marks alternate. All runs have a common finite upper bound, and the two symbol frequencies are uniformly their Haar measures on every sufficiently long orbit interval, up to arbitrarily small error. Indeed for continuous functions the ergodic averages converge uniformly to the Haar integral by checking characters and using uniform approximation. Jordan measurability then allows continuous upper and lower bounds with arbitrarily close integrals. Null exceptional sets, including all translates of any ambiguity in the representatives or partition, can be discarded once and for all. Since the symbols have positive measure this proves the run bound as well.

Let $Rz=z+k(z)t$ be the first return on $M$, where $k(z)\ge1$ is exactly the length of the run starting at $z$. It is an invertible measure-preserving map: on the sets of each fixed return time it is a translation, and the previous mark is a unique inverse. Write $U_R g=g\circ R$ on $L^2(M)$ and $W=M_{q^k}U_R$, of norm at most $q$. Then
\[
 C=P_M K|_{L^2(M)}
   = I+\sum_{j\ge1}W^j+\sum_{j\ge1}(W^*)^j
   =(I-W)^{-1}(I-WW^*)(I-W^*)^{-1}.                            \tag{4}
\]
For the first equality after the definition, regroup forward and backward translations by successive mark visits: the exponent of $q$ is the sum of the intervening run lengths. This gives the identity on bounded functions by absolute convergence, and then by operator norm convergence of both series. The last equality follows by multiplication. Thus $C$ is positive and boundedly invertible, with
\[
 C^{-1}=(I-W^*)\, M_{1/(1-q^{2k})}\,(I-W).
\]
In $L^2(B)\oplus L^2(H)$ the $BH$ cross block of $C$ is invertible from $L^2(H)$ to $L^2(B)$ if and only if the $BH$ cross block of $C^{-1}$ is. Indeed $C_{BB}$ is positive bounded below, as is the Schur complement $S=C_{HH}-C_{HB}C_{BB}^{-1}C_{BH}$ by minimizing the form of $C$ over its $B$ coordinate. Then $(C^{-1})_{BH}=-C_{BB}^{-1} C_{BH} S^{-1}$.

Since $R$ interchanges $B,H$, the desired block of $C^{-1}$, applied to $g\in L^2(H)$ and evaluated at $z\in B$, is
\[
       -c(z)g(Rz)-c(R^{-1}z)g(R^{-1}z),\qquad
       c(z)=\frac{q^{k(z)}}{1-q^{2k(z)}}.
\]
Here the diagonal terms of the expansion contribute nothing. The positive function $c$ and its reciprocal are bounded by the run bound. Removing the invertible factors of multiplication by $-c$ and $g\mapsto g\circ R$ from $H$ to $B$, we need invertibility of $I+J$ on $L^2(B)$, where
\[
      J f(z)=\frac{c(R^{-1}z)}{c(z)}f(R^{-2}z).
\]

The weight of $J^n$ at $z$ is the product of $n$ ratios of the weights of a $Y$ run to the following $X$ run. These are the consecutive full runs starting at $R^{-(2n-1)}z$ through the run starting at $z$, ending just before $Rz$. Let $L_Y,L_X$ be the corresponding symbol counts. Put $\eta=|\mu(Y)-\mu(X)|>0$, with $\mu$ Haar probability. By the uniform averages above, for all sufficiently large $n$ this interval of length $L_X+L_Y\ge2n$ has
\[
   \operatorname{sgn}(\mu(Y)-\mu(X))(L_Y-L_X)
                         \ \ge\ (\eta/2)(L_X+L_Y)\ \ge\ \eta n .
\]
If $\mu(Y)>\mu(X)$, the product is bounded by $(q^\eta/(1-q^2))^n$; if $\mu(X)>\mu(Y)$ its reciprocal is so bounded. Choose $q$ small enough that $q^\eta/(1-q^2)<1$. Thus either $\|J^n\|$ or $\|J^{-n}\|$ decays geometrically (the latter uses the reciprocal weights composed with the inverse iterate). The Neumann series for $I+J$ or for $I+J^{-1}$ completes the proof.

## 4. Two rectangles

Up to translation, relabeling and null sets, put the taller rectangle at $X=[0,a)\times[0,b)$ and write the other as $Y+t$ with $Y=[a,a+c)\times[0,d)$, $b\ge d$. The auxiliary $D=X\sqcup Y$ is a fundamental domain for
\[
                 L=\langle(a,d),\,(-c,b)\rangle_{\mathbb Z}.
\]
Indeed the covolume equals $ab+cd=|D|$. A nonzero lattice vector $m(a,d)+n(-c,b)$ cannot connect two interior points of $D$: for $mn<0$ its horizontal displacement is at least $a+c$ in magnitude, for $mn\ge0$ with $n\ne0$ the vertical displacement has magnitude at least $b$. If $n=0$ we may take $m>0$; the destination has horizontal coordinate at least $a$ and vertical coordinate at least $d$, impossible. Packing and the volume identity give the tiling.

For fixed lengths with $ab\ne cd$, almost every relative translation $t$ is ergodic on $G$, since the forbidden set is countably many lines. The pieces have null toral boundary (their bounded closures meet only finitely many translates of a lattice cell). Thus §§1–3 apply to almost every disjoint placement. The equal-area condition has parameter measure zero, and one rectangle has its usual lattice basis. This proves the positive half of the planar consequence.

## 5. The formal area tensor

For any finite union of interior-disjoint axis-parallel rectangles in the plane, write $(a_i,b_i)$ for their positive widths and heights. A necessary condition for an AP exponential Riesz basis is
\[
                \operatorname{rank}_{\mathbb Q}
                \left(\sum_i a_i\otimes_{\mathbb Q} b_i\right)
                   \ \le\ 2,                                    \tag{5}
\]
where the tensor is in $\mathbb R\otimes_{\mathbb Q}\mathbb R$ and rank means ordinary matrix rank on finite-dimensional rational spans. In particular this invariant is additive under axis-parallel cuts.

We give the specific change from [the zonogon proof, §§1–4](riesz-ap-zonogons.md). Take the same strip data $V,P_i$ and decomposable degree bivector $u\wedge v\in\bigwedge^2\mathbb Q^n$ supplied there by the compact smooth transverse realization. Let $E_x,E_y\subset\mathbb R$ be the finite-dimensional rational spans of all horizontal, respectively vertical, endpoint coordinates and the entries of the corresponding row of $V$. Use **independent** rational-linear maps
\[
       \tau_x:E_x\to\mathbb R,\qquad \tau_y:E_y\to\mathbb R
\]
near the inclusions, deforming all coordinates including the two rows of $V$ by their respective maps. The rectangles keep the order of their endpoints with all coincidences preserved, so have pairwise disjoint interiors and areas $\tau_x(a_i)\tau_y(b_i)$. In the finite-pattern test of §2 there, all translated sides are coordinate lines; strict sign feasibility is simply comparison of horizontal endpoints with one another and vertical endpoints with one another. The differences are $\tau_x(c)$ or $\tau_y(c')$ for fixed elements of their respective spans. Thus the same sign stabilization and closure-by-interpolation hold for each finite list. In particular coincident seams of a dissection are harmless.

The two-sided finite-range transfer of §3 there uses only this finite-pattern fact, boundedness of the deformed sets, and persistence of the combined real inverse bounds. The trace in §4 then gives on an open neighborhood
\[
       \sum_i \tau_x(a_i)\tau_y(b_i)
       =\det(V^\tau u,V^\tau v)
       =\tau_x((Vu)_1)\tau_y((Vv)_2)
          -\tau_x((Vv)_1)\tau_y((Vu)_2),
\]
where $V^\tau$ is the deformed matrix. Equality of these bilinear polynomials on an open set implies equality of the corresponding rational tensors: take rational bases and compare coefficients. The right side has rank at most two. This proves (5).

For almost every configuration of $r$ rectangles, the widths are rationally independent, as are the heights, by exclusion of countably many proper hyperplanes. In this case (5)'s tensor has rank $r$. The negative half now follows. Invertible affine changes preserve the basis question and Bohr almost periodicity by the corresponding contragredient frequency change.

## Scope

The construction uses a genuinely unequal split and an ergodic translation, not every two-piece rearrangement. The tensor test is only necessary, not asserted sufficient. The negative result does not assert a failure of the unrestricted Kozma–Nitzan theorem. The two-piece proof applies as well when the pieces are not polytopes. Neither argument requires a priority claim over earlier constructions for special cases.
