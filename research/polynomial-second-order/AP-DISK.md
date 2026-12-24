# Finite branching on a disk: closing the polynomial classification by return maps

Research draft. This companion to [AP-GLOBAL](AP-GLOBAL.md) and [AP-QUINTIC](AP-QUINTIC.md) treats **arbitrary analytic coefficients on a disk**. The polynomial degree restriction is already stated in [Halburd, Theorems 4.3–4.4](https://arxiv.org/pdf/2502.15103#page=22). Here we supply a proof for the pointwise finite-branching quantifiers, without transferring finite branching to a scaling limit. The additional restriction in degree five is proved in AP-QUINTIC. There is **no** inverse-power term in this result.

## 1. Statement and reduction

The property AP says that for each regular solution germ at each base time, analytic continuation around closed paths in the domain gives only finitely many values at that time. There is no uniform bound on the number, even locally in the initial data.

**Theorem.** Consider on a complex disk
$$
 y''=L y^n+\sum_{j=0}^{n-2} a_j(z)y^j,\qquad n\ge 2,
 \tag{1}
$$
with $L\ne0$ constant and the $a_j$ analytic. Normalize $L$ to $6,2,3/4$ in degrees $2,3,5$ respectively by constant scaling. AP holds exactly for the following right sides, where $a$ is affine and $\gamma$ is constant:
$$
 6y^2+a,\qquad 2y^3+ay+\gamma,\qquad
 \tfrac34y^5+a y^3+(a^2/4+\gamma)y .
 \tag{2}
$$

Equivalently, for $y''=\sum_{j=0}^n A_j(z)y^j$ on a disk, $A_n$ nowhere zero, use
$$
 y=\phi(z)Y(t)+B(z),\qquad t'=\phi^{-2},\qquad
 A_n\phi^{n+3}=L,
$$
where $B=-A_{n-1}/(n A_n)$ for $n\ge3$, and $B=(\phi''/\phi-A_1)/(2A_2)$ for $n=2$. Indeed $y''=\phi^{-3}Y_{tt}+\phi''Y+B''$, so the transformed equation is locally (1). The transformation exists on the disk and AP passes to each small inverse chart. Necessity of the same constants in (2) throughout then follows by analytic continuation of the coefficient identities in $z$. Conversely the equations (2) have solutions meromorphic or square roots of meromorphic functions on the entire $t$-plane as recalled in the companions. Pullback gives AP without requiring $t$ to be globally one-to-one.

It remains to exclude
$$
 n\ge4,\qquad n\ne5 .
$$
We assume AP. Use the notation
$$
 M=n+1,\quad p=2/\gcd(2,n-1),\quad e=p(n-1)/2,\quad
 m=p+e,\quad D=2m=pM,\quad C=2L/M,\quad b_j=2a_j/(j+1).
$$
In particular $e>p$, $m>2p$ and $4e>D$. The energy is
$$
 E=v^2-Cy^M-\sum b_j y^{j+1},\qquad v=y',\qquad
 dE/dz=-\sum b_j' y^{j+1}.
 \tag{3}
$$

We use two consequences of [AP-GLOBAL, §§2–5](AP-GLOBAL.md).

* Both inverse-chart residues vanish. In particular $b_{n-2}''=0$: the correction $P$ there has coefficient $p b_{n-2}'/(e\sigma\sqrt C)$ at $u^{-e}$, contributing $-p^2 b_{n-2}''/(e C)$ at $u^{-1}$ through $P_z z_u$. The remaining possible contribution changes sign with $\sigma$, or vanishes by parity when $p=2$. Also if $j$ is the highest index with nonconstant coefficient, $j+1=e/p$ is impossible: the direct residue is then $p b_j'/(\sigma\sqrt C)$ and there are no more singular terms to correct.
* Every solution is algebroid on the disk. The argument of §5 there only uses bounds on compact time sets and continuation within the domain. More explicitly the extended modified energy obeys $|d\mathscr H|\le C_0(1+|\mathscr H|)|dz|$ on such sets, giving convergent Puiseux poles at all finite-length obstructions in the disk. The countable-exceptional-set and finite-sheet argument of that section then applies verbatim within the disk. In particular for any one nonzero solution there are only finitely many pairs $(z,v)$ on its continuations with $z$ in a given compact subdisk and $y=0$. Locally this follows from finitely many regular or Puiseux germs, none identically zero.

## 2. Return maps to the zero section

Let $S$ be the smooth compactification of
$$
 V^2=1+C U^M,\qquad \omega=dU/V.
$$
Use closed cycles $\Gamma$ based at $(0,1)$ avoiding infinity and the zeros of $V$, and set
$$
 P_\Gamma=\oint_\Gamma\omega,\qquad
 Q_{\Gamma,j}=\oint_\Gamma U^{j+1}\omega .
$$
For any $j$ as in the first bullet, the second form is residue-free: at infinity its powers in a coordinate $w=U^{-1/p}$ start at $e-1-p(j+1)$ and increase by $D$. Its class is nonzero. Otherwise its primitive would be meromorphic without affine poles; taking the odd part under $V\mapsto -V$ gives $V H(U)$ for a polynomial $H$. This is impossible since $V\,d(VH)/dU$ has degree $M-1+\deg H$ for $H\ne0$, whereas $j+1\le M-2$.

Under $U\mapsto\xi U$, $V\mapsto V$, $\xi=\exp(2\pi i/M)$, the two forms have characters $\xi,\xi^{j+2}$. The holomorphic basis $U^l\omega$, $0\le l<\lfloor (M-1)/2\rfloor$, and its complex conjugate give all the cohomology with distinct characters. Hence
$$
 Q_{\Gamma,n-2}=\kappa\,\overline{P_\Gamma},\qquad\kappa\ne0;
 \tag{4}
$$
for $j<n-2$ as in the first bullet, the pairs $(P_\Gamma,Q_{\Gamma,j})$ span $\mathbb C^2$ over $\mathbb R$. Indeed the two classes and their conjugates are then independent. The periods $P_\Gamma$ themselves span $\mathbb C$ over $\mathbb R$.

Fix a small time neighborhood. For initial data $(z,s)$ put $y=0$, $v=s^{-m}$, and follow the prescribed cycle in scaled variables
$$
 \text{time}=z+s^e X,\qquad U=s^p y,\quad V=s^m v,\quad k=s^D E .
$$
Here $s$ is fixed throughout the single transport; initially $X=0,k=1$. The equations are
$$
 V^2=k+C U^M+\sum s^{p(n-j)}b_j(z+s^eX)U^{j+1},
\quad dX=dU/V,\quad
 dk=-\sum s^{e+p(n-j)} b_j'(z+s^e X) U^{j+1}dX .
$$
Integration along the $U$-projection near the prescribed lift gives an analytic map $T_\Gamma$ to the final time and parameter $(z',s')$, where $y=0$ again and $s'=s k_{\rm end}^{-1/D}$ with the root near one, so $v_{\rm end}=(s')^{-m}$. These are actual analytic continuations for $s\ne0$; all time excursions are $O(|s|^e)$. Existence and analytic dependence follow by the regular analytic ODE theorem along finitely many compact arcs, since $V$ stays nonzero. When $j$ is the highest nonconstant index and $d=p(n-j)$,
$$
 z'=z+P_\Gamma s^e+O(s^{e+2p}),\qquad
 s'=s+D^{-1} b_j'(z)Q_{\Gamma,j}s^{e+d+1}+O(s^{e+d+2}).
 \tag{5}
$$
For constant coefficients $s'=s$ exactly. Throughout, orders in $s$ are locally uniform in $z$.

Each map preserves the meromorphic area form
$$
 \Omega=s^{-D-1}dz\wedge ds .
 \tag{6}
$$
Indeed in the independent coordinate $y$ the system for time and velocity is $dz/dy=1/v$, $dv/dy=(Ly^n+\sum a_j y^j)/v$. Its vector field has divergence zero relative to $v\,dz\wedge dv$, whose restriction on the section is $-m\Omega$. Although the paths in $y$ were scaled with $s$, for nearby starting data one may keep the $y$-path fixed: small deformations with the same endpoints preserve the transport by uniqueness of analytic continuation along the chain of regular disks. This proves (6) off $s=0$, hence meromorphically. Inverses likewise represent continuation backwards. For $\zeta^m=1$ conjugating by $(z,s)\mapsto(z,\zeta s)$ rotates the cycles by a power of $\xi$, since the unscaled initial data are unchanged and the $U$ coordinate scales by $\zeta^p$.

Take finitely many cycles, including all their rotations and at least one nonzero $P_\Gamma$, enlarging the list whenever necessary below. They give tangent-to-identity analytic germs at $(z_*,0)$ for any interior time $z_*$. In a sufficiently small bidisk **every local orbit is finite**. In fact points with $s=0$ are fixed. Any concatenation of the generators and inverses staying in the bidisk for $s\ne0$ gives pairs from the same solution on a fixed compact subdisk of times, with at most $m$ lifts of each pair. Apply the second bullet of §1. There is no common cardinality bound in this reasoning.

## 3. Two elementary controls

We record details for using words with arbitrarily many letters. A fixed word and its inverse are defined on a sufficiently small neighborhood of $(z_*,0)$ with intermediate points in the original bidisk. When using finitely many fixed words repeatedly we work in a smaller neighborhood of this kind. Centers in the $z$ variable may also be moved slightly.

**Horizontal reset.** Suppose two available words have displacements
$$
 \Delta z=A_i s^h+O(s^{h+1}),\qquad
 \Delta s=O(s^{h+1+\ell}),\qquad i=1,2,
 \tag{7}
$$
where $h\ge e,\ \ell>0$ and $A_1,A_2$ are real-linearly independent constants. From $|z-z_*|\le B|s|^e$ one can reach $|z-z_*|\le A |s|^h$ (using the final $s$) in $O_B(|s|^{e-h})$ steps at cost $O_B(|s|^{e+1+\ell})$ in total $s$-variation, with $A$ independent of $B$. Indeed at each step use one of the two signed words or inverses whose leading projection toward the center is at least $c|s|^h$ for a fixed $c>0$. Until the target is reached this decreases the distance by at least $c|s|^h/2$ for $A$ sufficiently large, by squaring distances. For a sufficiently large fixed multiple of the indicated step bound, the variation estimate keeps $|s|$ within a factor $1+o(1)$ of its initial magnitude by induction, justifying the step bound. In particular (5) permits resets with $h=e$, $\ell=d$.

**No vertical leading word.** If the basic maps satisfy (5), there is no fixed word with
$$
 \Delta z=O(s^q),\qquad
 \Delta s=b(z)s^{q+1}+O(s^{q+2}),\quad q>e,\quad b\not\equiv0 .
 \tag{8}
$$
Choose $z_*$ with $b_*=b(z_*)\ne0$ and restrict to $|b/b_*-1|<1/4$. Start at $z_*$ with $W=-s^{-q}/(q b_*)$ large positive. One application increases $W$ by $b/b_*+O(s)$. At each stage, starting within $A|s|^e$ of the center, take $N=\lfloor |s|^{e-q}\rfloor$ applications, then perform a basic reset. During the block $s$ changes relatively by $O(|s|^e)$, and $z$ by $O(|s|^e)$, directly by (8) and induction. The reset costs $O(|s|^{e+d-q})=o(N)$ in $W$, by (7). Thus the real part of $W$ increases by at least $N/2$ per stage. These estimates keep the entire construction local starting sufficiently far out, and $|s|\to0$, contradicting finite orbits.

## 4. Lower coefficients and the autonomous case

If the highest nonconstant index is $j<n-2$, choose cycles realizing the full real span in §2, and a center with $b_j'(z_*)\ne0$. Fixed words have additive leading coefficients in (5). By rounding a real linear combination of the chosen cycles, one can realize words with $|P|\le B_0$ and $Q$ within $B_0$ of each of $R,-R,iR,-iR$, with $B_0$ independent of $R$. Indeed first realize $(0,Q)$ over the reals and round each multiplier to the nearest integer, using inverses for negative integers.

Start within $A|s|^e$ of the center. For fixed large $R$ choose one of these words to decrease $|s|$ by at least $cR|s|^{e+d+1}$ using (5), with $c>0$ independent of $R$, for $|s|$ sufficiently small depending on $R$. This keeps $|z-z_*|\le (A+B_0+2)|s|^e$ in the final scale. A basic reset costs at most $C_1|s|^{e+d+1}$ with $C_1$ independent of $R$. Fix $R$ large enough that a strict decrease by a fixed positive multiple of $|s|^{e+d+1}$ survives the reset. Repeating gives an infinite local orbit.

If all coefficients are constant, each basic map is a translation in $z$ by $s^e P_\Gamma(s)$, keeping $s$ fixed, with $P_\Gamma(s)$ continuous at zero and $P_\Gamma(0)=P_\Gamma$. Choose two real-independent limiting periods. For every small real $s>0$ every other listed period must have rational coordinates in the corresponding moving real basis. Otherwise adding that period repeatedly, correcting by the two basis translations to stay in a centered fundamental parallelogram after each addition, gives infinitely many different points. The number of corrections per addition is uniformly bounded by boundedness of all periods and nondegeneracy of the bases, so these are local orbits. The rational coordinates are continuous in $s$ and hence constant. Thus the limiting periods have rational rank at most two. But the rotations of a nonzero period alone have rank $[\mathbb Q(\xi):\mathbb Q]>2$ since $M\ge5$, $M\ne6$. This is a contradiction.

## 5. The top affine case: solvability forces commutation

It remains that $j=n-2$, with $b_j'$ a nonzero constant by §1. Write
$$
 c=\kappa b_j'/D\ne0,\qquad d=2p.
$$
The two leading coefficients in (5) are $P_\Gamma$ and $c\overline{P_\Gamma}$. They no longer give a real four-dimensional span. We will use the symplectic structure and the energy deck symmetry instead.

Let $G$ be the group of germs generated by the chosen cycles. By [J. Ribón, *Recurrent orbits of subgroups of local complex analytic diffeomorphisms*, Theorem 1(1)](https://arxiv.org/pdf/1509.01153#page=2) it is solvable. Indeed its linear parts are identities. If it were nonsolvable, some finite subset, in every representative pseudogroup, would yield nonidentity maps converging uniformly to the identity on a common neighborhood. Represent that subset by fixed words on a small neighborhood where the original partial words stay in the bidisk. The resulting pseudogroup has finite orbits by §2, whereas outside a countable union of proper analytic sets the sequence contradicts finiteness.

Here are the formal conventions. The logarithm of each substitution is a vector field $X=X_z\partial_z+X_s\partial_s$ with coefficients formal in $s$, analytic germs in $z$ coefficientwise. Say its order is at least $q$ if
$$
 X_z=O(s^q),\qquad X_s=O(s^{q+1}).
$$
The same convention applies to displacements of maps. The substitution minus identity raises the $s$-adic filtration by at least its order, so logarithms and exponentials are well-defined and have the same leading displacement. For clarity, the binomial series for the $t$-th substitution power is polynomial in $t$ at each order. Multiplicativity and preservation of (6) hold at nonnegative integers, hence formally for all $t$; differentiating at zero gives the logarithmic derivation and
$$
 \partial_z X_z+\partial_s X_s-(D+1)X_s/s=0.
 \tag{9}
$$
The vector field description follows also by differentiating the ordinary Taylor substitution on coordinates. Commuting maps have commuting logs. Brackets of orders $q,h$ have order at least $q+h$ and group commutators have the same estimate. If the bracket starts later, the first nonzero term of the commutator is still that of the bracket up to choice of sign: the additional nested brackets in the formal commutator series all increase its order.

For a generator log $X_i$ we have
$$
 (X_i)_z=P_i s^e+O(s^{e+2p}),\qquad
 (X_i)_s=c\overline{P_i}s^{e+2p+1}+O(s^{e+2p+2}),
 \qquad \partial_z (X_i)_z=e c\overline{P_i}s^{e+2p}+O(s^{e+2p+1}).
 \tag{10}
$$
The first two follow by (5), since $P_i$ is constant; the third follows from (9).

Suppose that $G$ is nonabelian. Its last nontrivial derived group $H$ is abelian, normal and invariant under the deck rotation of §2. Every nonidentity member has log $Y$ of some order $q\ge2e$, with
$$
 \operatorname{ord}_s Y_z=q,\qquad \operatorname{ord}_s Y_s\ge q+2
$$
by the exclusion (8). All these logs are collinear over the formal fraction field: for any two of them $\Omega(Y_1,Y_2)$ is constant, since they commute and preserve $\Omega$ (differentiate the contraction, or use Cartan's identity). Its order is at least $4e-D>0$, so it is zero. The common ratio $r=Y_s/Y_z$, viewed as a series over meromorphic germs in $z$, therefore satisfies $r(z,\zeta s)=\zeta r(z,s)$ for all $\zeta^m=1$. Since $r=O(s^2)$ this forces $r=O(s^{m+1})$. Consequently (9) gives
$$
 Y_s=O(s^{q+m+1}),\qquad
 \partial_z Y_z=O(s^{q+m}),\qquad
 Y_z=A_0s^q+O(s^{q+1}),\quad A_0\in\mathbb C^\times .
 \tag{11}
$$

Take commutators with two generators having real-independent $P_i$. By (10)–(11), using $m>2p$, the horizontal component of $[X_i,Y]$ begins with
$$
 (q-e)A_0 c\overline{P_i}s^{h},\qquad h=q+e+2p ,
$$
and its vertical component has order at least $h+1$. For the horizontal term, $(X_i)_s\partial_s Y_z$ contributes $q$ times the common coefficient, and $-Y_z\partial_z(X_i)_z$ contributes $-e$ times it. Therefore the two commutator words in $H$ have independent horizontal leading terms of order $h$ and, by (11) applied to their own logs, vertical displacements $O(s^{h+m+1})$. They give the reset (7) with $\ell=m$.

At a point within $A|s|^h$ of the center, choose one of the two original generators or its inverse to decrease $|s|$ by at least $c_0|s|^{e+2p+1}$ for fixed $c_0>0$, using (10) or (5). This moves $z$ by $O(|s|^e)$. Reset by the commutator words. The reset costs $O(|s|^{e+m+1})=o(|s|^{e+2p+1})$ in $s$, so iteration again contradicts finite orbits. This proves that $G$ is abelian.

## 6. The abelian case: formal small times realized on a fixed bidisk

Two logs in (10) with real-independent $P_i$ are independent over the formal fraction field by their determinant. Every other log is a **constant** linear combination of them: write it first over that field and commute with both basis fields. Both coefficients are annihilated by both fields, hence by both partial derivatives, so are constants. Comparing the two leading components in (10) shows that the coefficients are exactly the **real** coordinates of $P_i$ in the corresponding real period basis.

Enumerate rotations of one chosen cycle by $j\pmod M$, with periods $\xi^j P$, $P\ne0$, maps $g_j$ and logs $X_j$. There exist integers $b_l^*$ such that
$$
 0<\lambda=\sum_{l=0}^{M-1} b_l^* \xi^l<1,\qquad \lambda\in\mathbb R.
$$
Indeed take the fractional part of $\xi+\xi^{-1}$, irrational since $\xi$ has degree greater than two. Thus $\sum_l b_l^* X_{j+l}=\lambda X_j$. Recursively define words
$$
 g_{j,0}=g_j,\qquad g_{j,k+1}=\prod_l g_{j+l,k}^{\,b_l^*}.
$$
Use a fixed order, and inverse words for the negatives. By commutativity their formal expansions are $\exp(\lambda^k X_j)$. It is important that this identity alone does not guarantee a common domain for the words.

We prove a common-domain estimate. Translate the center to zero and rescale both coordinates by a small common factor, so the original bidisk contains the closed polydisk of radius three in the new coordinates. Write $B_r$ for open polydisks. Fix $\lambda^{1/5}<\rho<1$, and set $r_k=1+\rho^k$. For some small $\eta>0$ we claim, after sufficient rescaling,
$$
 \|g_{j,k}^{\pm1}-{\rm id}\|_{B_{r_k}}\le\eta\rho^k
 \tag{12}
$$
in supremum norm, with every intermediate letter defined and staying in the original bidisk.

Suppose (12) is known up to level $k-1$, and put $r_*=(r_{k-1}+r_k)/2$. Level $k$ words and inverses are defined on $B_{r_*}$ and have displacement at most $C_2\eta$ there, provided $\eta$ is sufficiently small: they use at most $\sum |b_l^*|$ words of level $k-1$. The same bound holds for all formal times
$$
 t=\sum_{i=0}^{k-1} d_i\lambda^i\in[0,1],
 \qquad d_i\in\{0,\ldots,\lceil1/\lambda\rceil\},
 \tag{13}
$$
of each of the fields $\pm X_j$, realized by words using those digits and applying higher indices first. In fact the accumulated displacement down through level $i$ is at most $\lceil1/\lambda\rceil\eta\rho^i/(1-\rho)$, which fits in $r_i-r_*\ge (1-\rho)\rho^i/2$. These constructions keep all intermediate letters admissible by the inductive assertion. The constant $C_2$ depends only on the fixed recursion and $\rho$. By greedy expansion the times (13) include zero and one and form a mesh of gaps at most $\lambda^{k-1}$.

For a component of the formal displacement of $\exp(\pm t X_j)$, a coefficient $a_N(t)$ of any particular monomial of total degree $N$ is polynomial of degree at most $N$ in $t$ and vanishes at zero, since the fields are tangent to identity in the sense of having no terms below degree two. At each mesh point and at $t=\lambda^k$ we have $|a_N(t)|\le C_2\eta r_*^{-N}$ by Cauchy's estimate for the realized words. By Markov's polynomial inequality on $[0,1]$, $\|a_N'\|\le 2N^2\|a_N\|$ there (apply the real inequality after a phase rotation). If $2N^2\lambda^{k-1}\le1/2$, the supremum is thus at most twice the mesh bound, giving
$$
 |a_N(\lambda^k)|\le C_3\eta N^2\lambda^k r_*^{-N}.
$$
The same estimate, increasing $C_3$, follows directly from the Cauchy bound at $\lambda^k$ when $2N^2\lambda^{k-1}>1/2$. Summing over $N$ and the $N+1$ monomials of each degree gives displacement on $B_{r_k}$ at most
$$
 C_4\eta\lambda^k(1-r_k/r_*)^{-4}\le C_5\eta(\lambda\rho^{-4})^k .
$$
This is at most $\eta\rho^k$ for all $k$ beyond a fixed threshold since $\lambda<\rho^5$. The finitely many initial levels, including all necessary partial words, satisfy (12) under sufficient initial rescaling because all the basic maps are tangent to the identity. This completes the induction.

For fixed $j$ the words $g_{j,k}$ are nonidentity germs by their leading periods, but converge to the identity on $B_1$. At a point outside the countably many proper analytic fixed sets their values cannot belong to a finite orbit. This final contradiction proves the degree exclusion, and therefore the theorem. $\square$
