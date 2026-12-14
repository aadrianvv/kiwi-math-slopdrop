# Blaschke products decide uniform boundedness for the full dual of $H^\infty$

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r263.md)

**Theorem.** Let $H^\infty=H^\infty(\mathbb D)$ with its supremum norm. If $\mathcal L\subset (H^\infty)^*$ satisfies
$$
 \sup_{\Lambda\in\mathcal L}|\Lambda(B)|<\infty
 \qquad\text{for every Blaschke product }B,
$$
then $\sup_{\Lambda\in\mathcal L}\|\Lambda\|<\infty$. In particular, the same is true with all inner functions as tests.

We allow unimodular factors in Blaschke products. This convention is immaterial by linearity. Constants may equally be omitted: the Baire step below can take place entirely over nonconstant inner functions.

This answers the norm-topology question of [Fernández, Hui and Shapiro, *Unimodular functions and uniform boundedness* (1989), p. 139](https://mat.uab.cat/pubmat/fitxers/download/FileType%3Apdf/FolderName%3Av33%281%29/FileName%3A33189_11.pdf), also [Hayman–Lingham, Problem 7.81](https://arxiv.org/pdf/1809.07200#page=187). The weak-star version for the predual is classical and does not cover arbitrary bounded linear functionals. In the terminology of [Nygaard, Question 6.3, first part](https://arxiv.org/pdf/math/0009034#page=13) and [*Thick sets in Banach spaces and their properties*, Problem 4.1](https://home.uia.no/olavn/questmathpaper.pdf#page=12), the Blaschke products and the inner functions are both thick subsets of $H^\infty$. A [separate proof](PROOF.md) gives the stronger interpolating-only result. This shorter argument avoids its factorization step.

The idea is to build one inner function $\phi$ divisible by a countable list of tests that detect the putative failure of uniform boundedness. This lets us use a single norm-continuous family of inner functions. A Fourier coefficient on a Baire ball and a quantitative three-circles estimate then recover all the tests with a fixed power saving relative to the functional norms.

## 1. Encoding large values in divisors

Suppose the conclusion fails. Choose $\Lambda_j\in\mathcal L$ with $M_j=\|\Lambda_j\|\ge \exp(j^2)$ and $M_j\ge2|\Lambda_j(1)|$. When constants are not tests, if the latter choice is unavailable one can instead add the following preliminary observation. For each fixed $0<r<1$ the nonconstant Blaschke products
$$
 \frac{r+e^{it}z}{1+r e^{it}z}
$$
depend analytically on $e^{it}$ in a disk larger than the closed unit disk, with constant Fourier coefficient $r$. For any sequence $M_j\to\infty$, the normalized evaluations by $\Lambda_j/M_j$ tend to zero pointwise in $t$ by the hypothesis, and are bounded by one. Dominated convergence gives $|\Lambda_j(1)|/M_j\to0$. Thus the choice is always possible.

By [Marshall's theorem](https://home.uia.no/olavn/questmathpaper.pdf#page=12) the closed convex hull of the Blaschke products is the closed unit ball. There is a norm-one inner function $f_j$ with $f_j(0)=0$ and
$$
 |\Lambda_j(f_j)|\ge M_j/8.
$$
Indeed, writing $z$ for the coordinate function, the norm of $g\mapsto\Lambda_j(zg)$ is at least $(M_j-|\Lambda_j(1)|)/2$, since $\|(f-f(0))/z\|_\infty\le2$ for $\|f\|_\infty\le1$. Apply Marshall's theorem to this functional and take $f_j=zg_j$ with $g_j$ a Blaschke product.

Let $r_j=1-(j+1)^{-2}$. The inner functions
$$
 b_{j,t}=\frac{r_j+e^{it} f_j}{1+r_j e^{it} f_j}
$$
have $b_{j,t}(0)=r_j$. Their first Fourier coefficient in $t$ is $(1-r_j^2)f_j$ by the norm-convergent geometric expansion. Choose a phase giving $b_j=b_{j,t}$ with
$$
 |\Lambda_j(b_j)|\ge (1-r_j^2)M_j/8\ge M_j/(8(j+1)^2). \tag{1}
$$

There is a common inner multiple
$$
 \phi=z\prod_{j=1}^\infty b_j .
$$
Indeed, partial products without $z$ are Cauchy in $H^2$: the squared norm of their difference for indices $k<l$ is $2(1-\prod_{j=k+1}^l r_j)$, by the inner isometry and the value of the tail product at zero. Thus their limit is inner, since convergence in $H^2$ implies convergence locally uniformly and along a subsequence almost everywhere on the circle. Omitting the $j$th factor similarly proves $\phi/b_j$ inner for every $j$. The extra $z$ ensures $\phi(0)=0$.

## 2. A Baire ball of bounded evaluations

Use the usual isometric copy of $H^\infty$ in $L^\infty$ of the unit circle via boundary values. Put
$$
 E=\{h\in H^\infty:\widetilde h:=\phi\overline h\in H^\infty\}.
$$
This is a closed complex subspace, and $h\mapsto\widetilde h$ is a conjugate-linear isometric involution on $E$ since $\phi$ is inner. Both $1$ and every $b_j$ belong to $E$. On the open ball $U=\{h\in E:\|h\|_\infty<1/4\}$, consider
$$
 \Psi(h)=\frac{\phi+h}{1+\widetilde h}.
$$
This depends norm-continuously on $h$, is analytic in the disk, and has unimodular boundary values since $\phi+h=\phi\overline{(1+\widetilde h)}$ there. It is nonconstant because $|\Psi(h)(0)|\le1/3$.

The set of $h\in U$ for which $\Psi(h)$ is a Blaschke product is a dense $G_\delta$ in $U$. The $G_\delta$ assertion follows by continuity from Fernández–Hui–Shapiro, Theorem 3 (the weak-star $G_\delta$ assertion suffices). For density use [Frostman's theorem](https://mat.uab.cat/~artur/data/Frostmanshiftsofinnerfunctions2004.pdf#page=3): for arbitrarily small $w\in\mathbb D$,
$$
 \frac{\Psi(h)+w}{1+\overline w\Psi(h)}
$$
is a Blaschke product. This is exactly $\Psi(h')$ with $h'=h+w(1+\widetilde h)$, since $\widetilde{h'}=\widetilde h+\overline w(\phi+h)$. These parameters lie in $U$ for small $w$ and tend to $h$.

Consequently the relatively closed sets
$$
 \{h\in U:\ |\Lambda_j(\Psi(h))|\le N\text{ for all }j\},\qquad N=1,2,\ldots ,
$$
cover a comeager subset of $U$. As $U$ is Baire, for some $N$ there is an open ball about $h_0\in U$ on which this estimate holds. Only norm continuity of the $\Lambda_j$ was used.

## 3. Recovering each divisor

Fix $0<\rho<1$ and $t>0$ sufficiently small that
$$
 h=\overline s\, h_0+t e^{i\theta} b_j
$$
lies in the preceding ball for every $|s-1|\le\rho$, every $\theta$ and every $j$. We have
$$
 \Psi(h)=\frac{\phi+\overline s h_0+t e^{i\theta} b_j}
 {1+s\widetilde h_0+t e^{-i\theta}\widetilde b_j}.
$$
The reciprocal denominator expands in nonpositive frequencies in $\theta$ with constant coefficient $(1+s\widetilde h_0)^{-1}$, by a norm-convergent series since $|s|\|h_0\|_\infty+t<1$ for small $t$. The positive first Fourier coefficient of the quotient is therefore exactly $t b_j/(1+s\widetilde h_0)$. Applying $\Lambda_j$ and integrating gives
$$
 |F_j(s)|\le N/t\quad (|s-1|\le\rho),\qquad
 F_j(s)=\Lambda_j\left(\frac{b_j}{1+s\widetilde h_0}\right).
$$

The functions $F_j$ are holomorphic on a neighborhood of $|s-1|\le2$, with $|F_j|\le 4M_j$ there, since $|s|\le3$ and $\|h_0\|_\infty<1/4$. Hadamard's three-circles theorem at center $1$ with radii $\rho,1,2$ yields
$$
 |\Lambda_j(b_j)|=|F_j(0)|\le
 (N/t)^\alpha(4 M_j)^{1-\alpha},\qquad
 \alpha=\frac{\log 2}{\log(2/\rho)}>0.
$$
Together with (1) this would imply $M_j^\alpha\le C(j+1)^2$, contrary to $M_j\ge\exp(j^2)$. This proves the theorem.
