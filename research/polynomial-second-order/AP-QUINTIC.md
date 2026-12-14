# Finite branching of all solutions in the normalized quintic family

Research draft. [The single-solution result](PROOF.md) assumes a globally algebroid solution of genuine order two. The theorem here has **neither** assumption. Instead it concerns **all** local solutions, with the quantifiers of [Halburd, Definition 1.1](https://arxiv.org/pdf/2502.15103#page=3). Its proof is independent.

## 1. The residual family

Let $\Omega$ be a complex disk, $a$ affine, $c=a^2/4+\gamma$ with constant $\gamma$, and $b,d$ analytic on $\Omega$. Consider
$$
 y''=\tfrac34 y^5+a(z)y^3+b(z)y^2+c(z)y+d(z).
 \tag{1}
$$
This is the normalized polynomial quintic family in [Halburd, Theorem 4.4, case (37c), and the proof on p. 29](https://arxiv.org/pdf/2502.15103#page=23), with the inverse-power term absent and the two constants in the compatibility conditions independent. We take the conditions $a''=0,\ c'=aa'/2$ as **hypotheses**. See also the discussion of the two-sheet limitation after Theorem 4.6 there and [Halburd–Kecker (2014), Theorem 1.2](https://pure.port.ac.uk/ws/files/2953593/IL70_Article_Halburd_Kecker.pdf#page=3). No inverse-power classification is claimed here.

**Theorem.** Every solution germ at every $z_0\in\Omega$ takes only finitely many values at $z_0$ on analytic continuation around closed curves in $\Omega$ if and only if $b=d=0$ identically.

The bound on the number of values in the hypothesis need not be uniform, even locally in the initial data. This distinction matters: a nontrivial return map arbitrarily close to the identity need not by itself contradict pointwise finite branching.

Sufficiency is classical. If $b=d=0$, the square $u=y^2$ satisfies
$$
 u''=(u')^2/(2u)+\tfrac32u^3+2au^2+2cu .
$$
If $a'\ne0$ this is a rescaled fourth Painlevé equation with inverse-linear coefficient zero, whose solutions are meromorphic. For $a$ constant there is a first integral $(u')^2=u^4+2a u^3+4cu^2+C u$, again giving meromorphic solutions by elliptic integration or its degenerations. The identically zero case is immediate. Here we use only the classical Painlevé property of IV; see e.g. the references in [Halburd–Kecker, §2](https://pure.port.ac.uk/ws/files/2953593/IL70_Article_Halburd_Kecker.pdf#page=5).

Assume henceforth the stated finiteness, and suppose $b,d$ are not both identically zero. At a fixed $z_0$ we work either with $b(z_0)\ne0$, or with $b\equiv0$ and $d(z_0)\ne0$. We suppress the argument $z_0$ in coefficients of asymptotic formulas.

## 2. The periods used in the proof

On the compact genus-two curve
$$
 C:\quad V^2=1+U^6/4,\qquad \omega=dU/V
$$
put $\iota(U,V)=(-U,-V)$. We use integral cycles $\Gamma$ anti-invariant in homology under $\iota$, and write
$$
 P_j(\Gamma)=\oint_\Gamma U^j\,\omega,\qquad
 J_j(\Gamma)=\oint_\Gamma U^j\,dU/V^3.
$$
We will use $P_1,P_3,J_1,J_3,J_5,J_7$, all with zero residues, and
$$
 J_1=P_1/3,\qquad J_3=-P_3/3,\qquad J_5=0,\qquad J_7=8P_1/3.
 \tag{2}
$$
Indeed $3U^j dU/V^3=d(U^{j+1}/V)+(2-j)U^j\omega$, and $U^7=4U(V^2-1)$. At the two infinities use $w=1/U$ and $V\sim\sigma U^3/2$ with $\sigma=\pm1$.

We need two nonzero constants $C_1,\kappa$:
$$
 \overline{P_3}=C_1P_1,\qquad
 dR=U^4\omega-\kappa\overline{\omega}
 \tag{3}
$$
with $R$ a single-valued smooth complex function off the infinities. To verify these formulas, the automorphism $(U,V)\mapsto(\xi U,V)$, $\xi=\exp(2\pi i/6)$, has the four simple eigenvalues $\xi,\xi^2,\xi^{-1},\xi^{-2}$ on complex cohomology, from the holomorphic basis $\omega,U\omega$ and its conjugate. The residue-free forms $U^3\omega,U^4\omega$ represent nonzero classes: a primitive would have poles only at infinity of order at most one or two respectively and would be polynomial in $U$ alone. Indeed a regular function on the affine curve is $F(U)+G(U)V$ with polynomials $F,G$, and the pole bound at **both** infinities rules out $G\ne0$. The derivatives of such polynomials cannot give the indicated forms. The two eigenvalues are $\xi^{-2},\xi^{-1}$, proving (3) by periods. In particular $R-\sigma U^2$ extends smoothly at each corresponding infinity, since $U^4\omega-d(\sigma U^2)$ is regular there. For the free choice of additive constant we can and do arrange
$$
 R(\xi U,\xi^3 V)=\xi^2 R(U,V)
$$
by averaging, since the differential has this transformation law.

The periods $P_1$ on anti-invariant integral cycles span the real plane, since $U\omega$ is nonzero holomorphic and anti-invariant. Indeed its full periods cannot lie on one real line by the harmonic maximum principle applied to a real part of a primitive after rotation, and the differences of cycles and their $\iota$-images double these periods. By (3) the same spanning holds for $P_3$. Fix two anti-invariant cycles giving independent $P_1$ values, together with their negatives and doubles. Represent them by based paths on $C$ starting at a common finite point with $U V\ne0$, missing the infinities and the zeros of $V$, using connecting paths out and back as necessary.

## 3. Scaling and the energy at infinity

Write $v=y'$, and
$$
 E=v^2-y^6/4-a y^4/2-2b y^3/3-c y^2-2d y.
$$
This is an instantaneous energy, not generally a first integral. For $s\in\mathbb C^\times$ small put
$$
 z=z_0+s^2 X,\quad U=s y,\quad V=s^3 v,\quad k=s^6 E .
$$
Then $dU/dX=V$,
$$
 V^2=k+U^6/4+s^2a U^4/2+2s^3 b U^3/3+s^4 c U^2+2s^5 d U,
 \tag{4}
$$
$$
 \frac{dk}{dX}=-s^4 a' U^4/2-2s^5 b' U^3/3-s^6 c' U^2-2s^7 d' U ,
 \tag{5}
$$
where the coefficients are at $z_0+s^2X$ and primes always mean original-time derivatives.

Near infinity, with sign $\sigma$ as above, use $w=1/U$ and
$$
 k_\sigma=k+\sigma(s^4 a'U^2/2+4s^5 b'U/3).
$$
Here $X,k_\sigma$ solve a regular analytic system in $w$. In fact
$$
 X_w=-1/(w^2V),\qquad
 \frac{d k_\sigma}{dX}
 =\sigma s^4 a' U(V-\sigma U^3/2)
 +\tfrac43\sigma s^5 b'(V-\sigma U^3/2)
 +s^6(\sigma a''/2-c')U^2+s^7(4\sigma b''/3-2d')U.
 \tag{6}
$$
Equation (4) in this chart gives $V=\sigma(U^3/2+s^2a U/2+2s^3 b/3)+O(1/U)$ for bounded $k_\sigma,X$. The quadratic growth in (6) cancels by $a''=0,\ c'=aa'/2$, and $X_w=-2\sigma w(1+O(w^2))$. Multiplying by $X_w$ therefore yields an analytic equation at $w=0$, uniformly for bounded data and small $s$. The time projection has a simple critical point there.

We describe how to normalize arbitrary large phase data at $z_0$. Choose smooth cutoffs $\chi_\sigma$ on the complex plane equal to one close to $\sigma/2$ and supported in disjoint small disks about these points. With the arguments of the cutoffs understood to be $v/y^3=V/U^3$, set
$$
 \widetilde E=E+\sum_{\sigma=\pm1}\chi_\sigma\,\sigma(a' y^2/2+4b' y/3).
 \tag{7}
$$
Take the cutoffs zero if $y=0$. Whenever $|\widetilde E|$ tends to infinity choose $s^6=1/\widetilde E$. Then every sequence has a subsequence with normalized phases tending to a point of $C$ in the following charts:

* If $U$ is bounded, $V$ is bounded by (4), $k=1+O(|s|^4)$, and $(U,V)$ approaches the affine curve. Use $U,k$ as coordinates when $V\ne0$ at the limit, or $V,k$ when $V=0$ (then $U\ne0$).
* If $|U|\to\infty$, divide (4) by $U^6$, using (7), to see $V/U^3\to\sigma/2$ after passage to a subsequence; there $k_\sigma=1$ and $w\to0$.

Here and in the sequel, estimates in powers of complex $s$ are in modulus.

## 4. Period loops with a fixed phase coordinate

Start at $X=0$ with any such sequence converging in a chart. Denote the phase coordinate by $u$ ($U$, $V$ or $w$), and the chart energy by $K_0$ ($k$ or $k_\sigma$). Transport the initial point to the fixed section $U=U_{\rm base}$ of §2, traverse one specified cycle there, and transport back to the **same phase coordinate** $u$, not yet the same time. Write $\delta X,\delta K_0$ for the changes. All times $X$ used are bounded. The following asymptotics hold, with the periods of §2:
$$
\begin{array}{ll}
 b\ne0:& \delta X= -s^3 b J_3/3+o(|s|^3),\\
 b\equiv0,\ d\ne0:&\delta X=-s^5 d J_1+o(|s|^5).
\end{array}
\tag{8}
$$
For the energy they are
$$
\begin{array}{ll}
 b\ne0:&
 \delta K_0=-2s^5 b'P_3/3+o(|s|^5),\\
 b\text{ constant nonzero}:&
 \delta K_0=s^7(a'b J_7/6-2d'P_1)+o(|s|^7),\\
 b\equiv0,\ d\ne0:&
 \delta K_0=-2s^7d'P_1+o(|s|^7),\\
 b\equiv0,\ d\text{ constant nonzero}:&
 \delta K_0=s^9 a'd J_5/2+o(|s|^9)=o(|s|^9).
\end{array}
\tag{9}
$$
The second and fourth lines refine the preceding lines in the indicated cases.

Here are details justifying the transports and expansions. Use a path from the limiting point on $C$ to the base section, avoiding the special points except possibly at its start. Follow the same coordinate paths for nearby data, with a short variable segment at the beginning. One may integrate with $U$ as variable by $dX=dU/V$ and (5); where $V=0$ use $V$ as variable by the nonvanishing of $dV/dX$ there at $s=0$. At infinity use (6). Analytic ODE dependence along finitely many compact arcs gives analytic transports in $(X,K_0,s)$ near the limiting data, and the reverse transport is the inverse. If starting near $w=0$, paths in its chart can be taken to avoid $w=0$ by detours, without changing the analytic transports, since the $w$-system itself is regular. On paths avoiding $w=0$ these are ordinary analytic continuations in time, by nonvanishing of the respective time derivatives. The scaled time ranges stay bounded by compactness and continuity. At $s=0$ energy is constant and time is translated by an amount depending on energy. Through order $s^4$ the energy change in either transport is independent of the starting time: it starts at order $s^4$, with leading contribution from the constant $a'$ and the unperturbed curve alone. This follows also in the $w$ chart from (6) and its transition to $k$. Thus for the inverse transport the energy derivative with respect to starting time is $O(|s|^5)$ and with respect to energy is $1+o(1)$, while the time derivative with respect to starting time is $1+o(1)$. The time derivative with respect to energy is bounded. Consequently it suffices to establish (8)–(9) at the fixed section: an $O(|s|^5)$ multiple of (8) is smaller than every corresponding retained order in (9).

On the cycle based at this section integrate along its $U$-projection, using the lift in (4) close to the chosen path. At entry write the energy as $\lambda=1+O(|s|^4)$. Along the path $k=\lambda+O(|s|^4)$, and to order three,
$$
 dX=\left(\frac1{V_\lambda}
          -\frac{s^2 a U^4}{4 V_\lambda^3}
          -\frac{s^3 b U^3}{3 V_\lambda^3}
          +O(|s|^4)\right)dU,\qquad V_\lambda^2=\lambda+U^6/4.
 \tag{10}
$$
We can compare with the **exact** motion for $b=d=0$ at the same starting time and energy. Its time and energy return changes on the cycle vanish. Indeed at $s=0$ the time period is zero by anti-invariance, and for small $s$ the final time is close to the starting time. In the even-potential comparison the square of the solution is meromorphic by §1 and has the same value at both ends, in a uniform disk of univalence at the starting time by $U_{\rm base}V_{\rm base}\ne0$ and analytic dependence. Thus the times agree, and so do $V$ and $k$. This comparison avoids needing any homology assertion about higher perturbation terms with possible residues.

For $b\ne0$ subtraction of the even-potential comparison in (10) gives the first line of (8). In the energy equation (5) the explicit $b'$ term gives the first line of (9). When $b$ is constant, the first difference in the $a'$ term comes from the order-three difference of $dX$ in (10); the explicit $d'$ term contributes at the same order seven. This gives the second line of (9). For example, a change in $c'(z_0+s^2X)$ from the time difference $O(|s|^3)$ along the two paths is $O(|s|^5)$ before its multiplier $s^6$, hence harmless.

For $b\equiv0$ the first change from comparison is at order five in $dX$, namely $-s^5 d(z_0)\,U\,dU/V_\lambda^3$. Indeed the systems first differ at order five in (4), order seven in (5); by analytic dependence the time difference along the paths is $O(|s|^5)$ and the energy difference is $O(|s|^7)$. This gives the second line of (8) and the third of (9). For constant $d$ the only change through order nine in (5) integrated on the cycle is again from the $a'$ term times the difference of $dX$. This proves the last line. All periods in these leading differences converge to those at $\lambda=1$.

## 5. Returning to the original time

It is important that phase displacements not corrupt the energy comparison at order seven or nine. We now use (3) to correct the energy. On $C$ define the smooth bounded function
$$
 R_\chi=R-\sum_\sigma\chi_\sigma\,\sigma U^2.
$$
Extend it smoothly to a neighborhood of the finite part of $C$ in the ambient $(U,V)$, using near infinity the smooth function of $w$ alone from §2 on each sign chart. Such an extension follows from local smooth coordinates and a partition of unity, and can be made equivariant under $(U,V)\mapsto(\xi U,\xi^3V)$ by averaging. Define at $z_0$
$$
 \mathcal H=\widetilde E+s^{-2}(a'/2) R_\chi(s y,s^3 v),
 \qquad s^6=1/\widetilde E .
 \tag{11}
$$
This is independent of the chosen root by equivariance. The definition applies for all sufficiently large $|\widetilde E|$ by the compactness in §3. Elsewhere assign it zero. We only need its large-energy behavior.

Write $\nu=3$ if $b\ne0$ and $\nu=5$ if $b\equiv0$ and $d\ne0$. After the return of §4 continue from $X=\delta X$ to $X=0$. For a finite limiting phase this uses an ordinary short flow, with
$$
 \Delta U=-V\delta X+o(|s|^\nu)
 \tag{12}
$$
for this last step. At infinity, use the $w$ chart. A regular return can be made unless the time $X=0$ is the critical value in the chart. When regular we can choose the terminal $w_1$ close to the starting $w_0$ and a short path avoiding zero such that
$$
 \int |dw|=O(|s|^{\nu/2}),\qquad
 \int |w|\,|dw|=O(|s|^\nu).
 \tag{13}
$$
Indeed $X(w)=X(0)+\psi(w)^2$ with a uniformly bi-Lipschitz analytic coordinate $\psi(0)=0$ by (6). Lift the change $-\delta X$ by choosing the nearer square root. In that coordinate the root displacement is $O(\sqrt{|\delta X|})$ and its product with the larger root modulus is $O(|\delta X|)$ by the difference of squares. A line segment with a small detour if necessary proves (13).

If a cycle gives a critical return, its double gives a regular one for all sufficiently small $s$ along the sequence (i.e. the two cannot both be critical). In fact the critical time as a function of the initial $(X,K_0)$ at fixed $w_0$ is analytic with derivative in $X$ tending to one and bounded derivative in energy, by (6) as $w_0\to0$. The two critical times therefore differ by the leading nonzero term of (8), since (9) is of smaller order. We only use the cycles of §2 with nonzero $P_1,P_3$.

Denote the full change from initial phase to this regular return at $z_0$ by $\Delta$, keeping the original $s$ fixed in front of the difference. We claim
$$
\begin{aligned}
 s^6\Delta\mathcal H&=\delta K_0+o(|s|^{\nu+2}),\\
 s^6\Delta\mathcal H&=\delta K_0+
       s^4(a'/2)\kappa\,\overline{\delta X}
       +o(|s|^{\nu+4})
\end{aligned}
\tag{14}
$$
where the second, sharper line is for $b$ constant nonzero, or $b\equiv0$ and $d$ constant nonzero, respectively.

Here are details including uniformity as the phase approaches infinity. First compute the correction term in (11) at the fixed scale $s$ at both endpoints. During the same-coordinate return of §4, the change of $s^6\widetilde E$ is $\delta K_0$ up to errors of order $O(|s|^4|\delta K_0|+|s|^6|\delta X|)$. In making this estimate extend (7) along the small return by evaluating the coefficients at the current time. It follows by smoothness at a finite limiting phase, while at infinity $s^6\widetilde E=k_\sigma$ exactly. The extra term $s^4(a'/2)R_\chi$ has changes of the same error size or smaller, since $a'$ is constant and the chart coordinate is unchanged.

On the short final step, at a finite limiting phase the change in $s^6\widetilde E$ is $O(|s|^{\nu+4})$. To order $\nu+4$, its differential is
$$
 -s^4(a'/2)\left[U^4\omega-d\!\left(\sum_\sigma\chi_\sigma\sigma U^2\right)\right]
$$
on the limiting curve, since $dX$ tends to $\omega$ there. In this statement one uses the chart coordinate $U$ or $V$ to identify nearby curves; the coefficients of the differentials after the factor $s^4$ converge uniformly, and the path length is $O(|s|^\nu)$. This includes $V=0$, since $\omega$ is regular and nonvanishing there. Adding the differential of $s^4(a'/2)R_\chi$ leaves $-s^4(a'/2)\kappa\overline{\omega}$ by (3). Its integral is $s^4(a'/2)\kappa\overline{\delta X}+o(|s|^{\nu+4})$.

At infinity put $\omega_0=-2\sigma w(1+4w^6)^{-1/2}dw$, the form $\omega$ in that chart. The short-step system has
$$
 dX=\omega_0+O(|s|^2|w|)\,dw.
$$
In the sharper cases of (14) it has
$$
 dk_\sigma=-s^4(a'/2)\big[U^4\omega_0-d(\sigma U^2)\big]
              +O(|s|^6|w|+|s|^7)\,dw .
 \tag{15}
$$
For verification the energy stays $1+O(|s|^4)$ by (6). In the square root for $2\sigma w^3V$, the expression under the root is
$$
 1+4w^6+2s^2 a w^2+O(|s|^3|w|^3).
$$
Thus in $-s^4(a'/2)U^4(dX-\omega_0)$ the possible order $s^6/w$ term is $-\sigma s^6a'a/w$ times $dw$, canceled by $-s^6c'U^2dX$ since $2c'=aa'$. The factors $(1+4w^6)^{-1/2}$ and $(1+4w^6)^{-3/2}$ in this cancellation differ by $O(|w|^6)$, leaving the asserted remainder. Here $a,c'$ in this expansion are at the current time. When $b'$ is present the extra combined terms of (6) after multiplication by $X_w$ are $O(|s|^5)$, and the term involving $d'$ is $O(|s|^7)$. Thus the first line of (14) follows also at infinity from (13): even $O(|s|^4)$ times the short length is $o(|s|^{\nu+2})$ for $\nu=3$; for $\nu=5$ one has $b\equiv0$ and uses (15) with the additional $d'$ term and $U^4\omega_0-d(\sigma U^2)=O(w^3)\,dw$. For the sharper line, the remainder of (15) integrates to
$$
 O(|s|^{6+\nu}+|s|^{7+\nu/2})=o(|s|^{\nu+4}).
$$
Adding $s^4(a'/2)dR_\chi$ again leaves $-s^4(a'/2)\kappa\overline{\omega_0}$ to the required accuracy.

Finally the actual correction in (11) at the endpoint uses a new scale $s_1$. The estimates just given for (7) show $s_1/s=1+O(|s|^{\nu+2})$ for the nearby choice of root. Changing to $s_1$ in the correction after multiplication by $s^6$ costs $O(|s|^{\nu+6})$ by smoothness in the bounded charts, using $w$ at infinity. This proves (14). All constructed continuations have bounded scaled times, so they lie in $\Omega$ for sufficiently small $|s|$.

## 6. Finiteness forces constant coefficients in the asymmetric cases

First, at the chosen $z_0$ the orbit of any germ under continuations returning as regular germs is finite as a set of **pairs** $(y,v)$. Otherwise there are infinitely many different derivatives for one fixed value of $y$. If a subsequence is bounded, the local analytic initial value theorem gives a common disk of solution for that subsequence. At a point of the disk outside the countable union of pairwise coincidence sets the branches then take infinitely many values. They are continuations of one germ there by conjugating the original loops with short paths, a contradiction. If instead $|v|\to\infty$, then $|\widetilde E|\to\infty$ and after subselection $U\to0,V\to\pm1$. In §4 the phase coordinate $U$ returns exactly, and (8), (12) give a nonzero change of $y$ tending to zero (order $|s|^{\nu-1}$). These new values in the same orbit also contradict finiteness. Thus no a priori uniform branching bound is needed.

Use (14) as follows. In each indicated case the leading expression for $s^6\Delta\mathcal H$ is:
$$
\begin{array}{ll}
 b\ne0,\ b'\ne0:
   & -2s^5 b'P_3/3,\\[1mm]
 b\text{ constant nonzero}:
   & s^7\left(\dfrac{4a'b}{9}-2d'
        +\dfrac{\kappa C_1 a'\bar b}{18}(\bar s/s)^3\right)P_1,\\[1mm]
 b\equiv0,\ d\ne0,\ d'\ne0:
   & -2s^7 d'P_1,\\[1mm]
 b\equiv0,\ d\text{ constant nonzero}:
   & -s^4\bar s^5\,\kappa a'\bar d\,\overline{P_1}/6 .
\end{array}
\tag{16}
$$
This follows from (2), (3), (8), (9). The errors are little-o of the corresponding powers in modulus. In the second line $(\bar s/s)^3=\widetilde E/|\widetilde E|$. Unless $a'=d'=0$, the coefficient in parentheses can vanish in at most one direction of $\widetilde E$.

Here is the maximum argument for any line of (16) with nonvanishing coefficients, avoiding that one direction where necessary. Take a unit complex number $\eta$ so the closed arc $\operatorname{Re}(\bar\eta u)\ge1/2$ on the unit circle avoids that direction. Consider
$$
 B(H)=\operatorname{Re}(\bar\eta H)-|H|/2.
$$
Start orbits at $y=0$ with $v^2\to\infty$ on the ray $\eta$. Then $\widetilde E=v^2$ and $\mathcal H/\widetilde E\to1$, so $B(\mathcal H)\to+\infty$. In each finite orbit take a maximizing pair. At these pairs $|\widetilde E|\to\infty$ by (11) and the boundedness of the extended correction on the normalized charts. Pass to a subsequence with $\widetilde E/|\widetilde E|$ converging to a direction on the chosen arc, $s/|s|$ convergent, and the normalized phases converging in one of the charts.

The real differential of $B$ at these energies tends to a nonzero linear functional, of norm at least $1/2$. After division by the appropriate positive scale $|s|^{j-6}$, $j=5,7$ or $9$ according to (16), the leading changes in $\mathcal H$ span the plane over $\mathbb R$ and come in opposite pairs by §2 and (16). Thus one cycle and its double both give strictly positive limiting differential applied to their normalized changes. At least one has regular return by §5. The actual change in $B$ is positive for large indices, since $|\Delta\mathcal H|/|\mathcal H|\to0$ and the errors are little-o of the scale. This contradicts maximality.

If $b$ is not identically zero, the first line forces $b'=0$ wherever $b\ne0$, hence $b$ is constant. The second line then forces $a'=d'=0$. If $b\equiv0$ and $d$ is not identically zero, the third and fourth lines force $d'=0$ and $a'=0$. In either asymmetric case all coefficients are constant.

## 7. The autonomous obstruction on a bounded time disk

Take $s>0$ small, $k=1$ in (4). The energy curve $C_s$ is smooth of genus two by continuity. Its time form $dU/V$ has two periods $p_s,q_s$ independent over $\mathbb R$, by continuously transporting two such cycles on $C$ chosen away from the infinities and zeros of $V$. Choose also one of the cycles of §2 with nonzero $P_1,P_3$ and denote its transported period by $h_s$. All cycles may be based at the same section and have uniformly bounded time excursions. By (8), $h_s\to0$ but $h_s\ne0$ for all sufficiently small $s$.

For every sufficiently small $s$ the two real coordinates of $h_s$ in the basis $(p_s,q_s)$ would have to be rational. Indeed otherwise the multiples of $h_s$ modulo the lattice of $p_s,q_s$ give infinitely many distinct points, with a subsequence tending to zero modulo the lattice (by the pigeonhole principle). Travel the $h_s$ cycle repeatedly, at each stage following appropriate signed $p_s,q_s$ cycles to put the accumulated time back into the centered fundamental parallelogram. The number of corrections per stage is uniformly bounded since the bases remain nondegenerate and all periods are bounded. Thus all **partial** time excursions are uniformly bounded too, irrespective of the number of stages. Each cycle returns to the same point on the energy curve. At the subsequence of distinct times tending to zero, close the path in time by a short segment back to zero. The resulting solution values are distinct for sufficiently small return times by local univalence at the chosen point ($V_{\rm base}\ne0$) and autonomy. The original excursions are scaled by $s^2$, so these are legitimate loops inside $\Omega$. This contradicts finiteness.

The two rational coordinates are continuous in $s$ on an interval, hence constant. Their limits at zero are both zero, contradicting $h_s\ne0$. This excludes the autonomous asymmetric cases and completes the proof. $\square$
