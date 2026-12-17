# Four colors for a Bohr-dense set and a negative answer to Griesmer’s Problem 6.1

This is a proof draft. It **uses** the finite rotation theorem, Proposition 4 of [Hexagon 2612.02592v1](https://hexagonmath.org/2612.02592v1) (submitted by R. Alweiss, 16 December 2026; explicitly credited there to Codex). That preprint announces the sharp four colors for **Bohr recurrence**; the earlier [Hexagon 2612.01885v1](https://hexagonmath.org/2612.01885v1) announces the negative resolution of Katznelson's question with 2304 colors. Neither those resolutions nor their finite and equivariant inputs are claimed anew here. Our point is to hit neighborhoods of **every** integer, not only zero, while keeping four colors. We also obtain the negative answer to [Griesmer, Problem 6.1](https://arxiv.org/pdf/2108.02190#page=17) by keeping the allowed distances inside an arbitrary prescribed Bohr-dense set. For comparison, [Griesmer, Separating Bohr denseness from measurable recurrence](https://arxiv.org/abs/2002.06994) obtains density close to one half with no Bohr translate in the difference set, without syndeticity. Griesmer also proves the full relative all-translates statement with **measurable** nonrecurrence. We obtain **chromatic** nonrecurrence in its place. See also [Griesmer, Special cases and equivalent forms of Katznelson's problem on recurrence](https://arxiv.org/abs/2108.02190). The syndetic consequence strengthens the negative direction of [Boshernitzan and Glasner’s 2009 Problem (A′)](https://arxiv.org/abs/0902.3931): we exclude all Bohr translates at a density arbitrarily close to one half, not only neighborhoods of zero. [Goswami and Nagar, Theorem 3.9](https://arxiv.org/abs/2612.16640) proves a different, compatible statement about the **Bohr closure** of the difference set. Priority beyond these comparisons remains provisional.

## 1. Statements

Put \(\mathbb T=\mathbb R/\mathbb Z\). We call \(S\subset\mathbb Z\) Bohr dense if for all \(r\in\mathbb Z,\ d\ge1,\ \alpha\in\mathbb T^d,\ \eta>0\) there is \(s\in S\) with
\[
  \|(s-r)\alpha\|_\infty<\eta,
\]
where the norm is distance to the nearest integer in each coordinate, then the maximum.

**Theorem.** There is a Bohr-dense set \(S_+\subset\mathbb N_{>0}\) such that, for \(S=S_+\cup(-S_+)\),
\[
 \chi(\operatorname{Cay}(\mathbb Z,S))=4.
\]
There are unit vectors \(v_x\in\mathbb R^3,\ x\in\mathbb Z\), with
\[
 \sup_x|v_{x+s}+v_x|<1/10\quad(s\in S),
 \qquad
 \sup_x|v_{x+s}+v_x|\longrightarrow0
 \quad(|s|\to\infty,\ s\in S).
\]

**Relative theorem (Griesmer's Problem 6.1).** Every Bohr-dense \(B\subset\mathbb Z\) has a Bohr-dense subset \(B'\) with \(0\notin B'\) and \(\chi(\operatorname{Cay}(\mathbb Z,B'\cup(-B')))=4\), with the same asymptotic sphere property. In particular there is **no** Bohr-dense \(B\) for which every Bohr-dense subset has every translate chromatically recurrent. The translate by zero already suffices to refute that condition.

**Simultaneous strengthening.** The same \(B'\) can be required to have \((B'-a)\setminus\{0\}\) non-chromatically recurrent for **every** \(a\in\mathbb Z\). For each \(a\), a cofinite subset of this distance set admits four colors and the asymptotic sphere property. Four colors are asserted for the whole distance set at \(a=0\), not necessarily on the entire translate when \(a\ne0\).

**Consequence.** For every \(\varepsilon>0\) there is a syndetic \(A\subset\mathbb Z\) of ordinary two-sided asymptotic density \(>1/2-\varepsilon\) such that \(A-A\) contains no nonempty Bohr open set. Equivalently, it contains no translate of any Bohr neighborhood of zero.

The new step is a twisted induction. With integer periods, a later distance can be chosen to be any prescribed \(r\) modulo the whole earlier period. It then shifts the earlier coloring by \(r\), which would break an ordinary product construction. Instead, choose a **family** of earlier colorings on which the later rotation acts by exactly the compensating shift and quarter-turn. To iterate, the translation and phase loops in the space of admissible colorings must remain torsion. This is obtained by a relative disk extension, separate from the cyclic inflation used in the absolute extension.

## 2. A topological lemma

Throughout, spheres \(S^{2a-1}\) in \(\mathbb C^a\) carry simultaneous scalar multiplication, and \(\zeta_m=\exp(2\pi i/m)\).

**Lemma.** Let \(M\) be a connected, locally contractible metric space with a continuous two-torus action. Suppose that at a base point the two fundamental circle orbit loops become null after some powers of two. Let \(g\) be any element of 2-power order in the acting torus. Then for some power of two \(m\ge4\) there is a continuous map
\[
 \Phi:S^{15}\longrightarrow M,\qquad \Phi(\zeta_m z)=g\Phi(z)
 \tag{1}
\]
such that for each fundamental circle action \(L_t\), \(t\in\mathbb R/\mathbb Z\), some power of two \(h\) makes the loop \(t\mapsto L_{ht}\Phi\) null in the space of such equivariant maps. Here null means that its boundary values extend continuously to a disk of maps satisfying (1). The integer \(h\) may be taken common to the two loops.

**Proof.** Lift the \(\mathbb R^2\) action to the universal cover \(\widetilde M\), starting with the identity. Existence and the action law follow by covering homotopy and uniqueness of lifts, or directly by lifting the paths of actions from the identity. The lifted actions commute. The two assumed loop powers give lifts of the identity fixing a point, hence equal to the identity on the whole cover. Thus the lifted action has periods which are powers of two along both coordinate axes. Choose a lift \(\widetilde g\) through this action; it has order dividing some power of two \(q\ge4\), since a torus representative of \(g\) has dyadic coordinates. It acts trivially on homotopy groups with canonical basepoint identification: it is isotopic to the identity and the cover is simply connected.

**Absolute extension.** We recall the cyclic inflation argument of [Hexagon 2612.02592v1, §9](https://hexagonmath.org/pdf/2612.02592v1#page=14), here starting one degree earlier. Let \(E_b\) be the simplicial join of countably many copies of the discrete cyclic group \(C_b\), with its weak topology. Order simplices by their join indices. Simultaneous addition of one acts freely on simplices and preserves this order. The augmented chain complex gives a free resolution of \(\mathbb Z\), exact by coning finite cycles to a fresh join factor. For trivial abelian coefficients \(A\), positive-degree cohomology of invariant cochains is \(A[b]\) in odd degree and \(A/bA\) in even degree by the cyclic resolution with differentials \(u-1\) and \(1+\cdots+u^{b-1}\), \(u\) a generator. Under reduction \(E_{b^2}\to E_b\), inflation in degree \(a\) multiplies representatives by \(b^{\lfloor a/2\rfloor}\): this lifts the identity in the cyclic resolutions because the norm differential maps to \(b\) times the old norm. The chain comparison with the join resolutions is valid since the source is free and the target remains exact under restriction of scalars. In particular inflation is zero in **all degrees \(a\ge3\)**, not necessarily degree two.

Let \(C_q\) act on \(\widetilde M\) by \(\widetilde g\). Construct an equivariant map on the 2-skeleton of \(E_q\) orbit by orbit, using path connectedness and simple connectivity. For \(a=3,\dots,16\), the obstruction to filling \(a\)-simplices on \(E_b\) is the class of the invariant cochain given by the maps of their boundaries in \(\pi_{a-1}\widetilde M\), with trivial action. Pull back to \(E_{b^2}\) with action still by \(\widetilde g\); the class vanishes. Adjust the maps on interiors of \((a-1)\)-simplices by a cochain canceling the obstruction, then extend. Thus for some 2-power \(m\) we obtain \(\Psi:E_m^{(16)}\to\widetilde M\) equivariant with generator acting by \(\widetilde g\).

**Relative disk extension.** Fix one lifted circle action, running for its full lifted period as \(t\) runs from 0 to 1; denote this loop of actions by \(\widetilde L_t\). On \(E_m^{(16)}\times S^1\) prescribe
\[
 (z,e^{2\pi it})\longmapsto \widetilde L_t\Psi(z).
\]
This is equivariant since the actions commute, with the cyclic group acting trivially on the disk parameter. Fill the loops on vertices by disks equivariantly, using simple connectivity. Inductively, for \(k=1,\ldots,15\), suppose disks have been filled through the \((k-1)\)-skeleton. For each oriented \(k\)-simplex \(\sigma\), the map on
\[
 \partial(\sigma\times D^2)=(\partial\sigma\times D^2)\cup(\sigma\times S^1)
\]
defines an obstruction in \(\pi_{k+1}\widetilde M\). This gives an invariant \(k\)-cocycle on \(E_m\); here the extra dimension 16 ensures the boundary data are prescribed even on \((k+1)\)-simplices when \(k=15\). As usual changing disk maps on interiors of \((k-1)\)-simplices times the open disk gives arbitrary invariant coboundaries. **Precompose the entire disk parameter by \(w\mapsto w^m\)**, including on the prescribed circle. Each obstruction is multiplied by \(m\), since this map on the boundary of the product ball has degree \(m\) by relative fundamental classes. Every positive-degree cohomology group above is killed by \(m\); in particular this works also for \(k=1,2\), unlike inflation. Modify along \((k-1)\)-cells to cancel the cochain, keeping the circle data fixed, and fill on the \(k\)-cells. At the end we have the required equivariant disk on \(E_m^{(15)}\) for the action loop repeated \(m^{15}\) times (in addition to the initial lifted period).

For clarity, the cellular obstruction facts here do not require higher connectivity of the target. In the product cell argument, take the boundary of \(\tau\times D^2\), \(\dim\tau=k+1\), and remove small disjoint interior balls from each facet \(\sigma\times D^2\) whose interior has not been filled. Extend the map onto the resulting punctured sphere by retraction in each punctured facet. The sum of the oriented boundary classes in \(\pi_{k+1}\widetilde M\) is zero: a sphere with these holes retracts to a wedge of \((k+1)\)-spheres, with the boundary classes summing to zero by Hurewicz on the punctured sphere (\(k+1\ge2\)). This gives the cocycle identity, with only simplex incidence signs since disk is last in the product orientation. The same punctured-sphere argument works in the absolute case. To modify by a cochain, pinch off a small ball in each representative preceding cell, attach a sphere representative there and translate over the free orbit. Each incident obstruction changes by the indicated class with its incidence sign. Basepoint paths do not matter by simple connectivity.

Finally \(S^{15}\) is the join of eight regular \(m\)-gons' boundaries, with the prescribed scalar rotation. Its barycentric subdivision maps equivariantly to \(E_m^{(15)}\): send a face of dimension \(a\) to the \(a\)-th join copy labeled by the element taking the chosen orbit representative to that face. A stabilizer would fix the face's barycenter, so labels are unique. Compose the map and both fillings with this simplicial map and project to \(M\). Common further loop repetitions are harmless. This proves the lemma. \(\square\)

## 3. Finite input

We use [Hexagon 2612.02592v1, Proposition 4](https://hexagonmath.org/pdf/2612.02592v1#page=4) in the following form. For any power of two \(m\ge4\), dimension \(d\), radius \(0<\rho<1/8\) and error \(\delta>0\), there are \(Q\), directed \(E\subset C_Q\setminus\{0\}\) and \(f:C_Q\to S^3\) such that
\[
  \sup_{u\in C_Q,\ e\in E}|f(u+e)-\zeta_m f(u)|<\delta,
  \qquad
  \min_{e\in E}\|\gamma(e)\|_\infty<\rho
  \quad(\gamma:C_Q\to\mathbb T^d\text{ any homomorphism}).
\]

Here is a useful real version, including a positive-representative detail. Given \(m,d\), radius \(\eta>0\) and error \(c>0\), there are a continuous \(2\)-Lipschitz periodic map \(G:\mathbb R\to S^7\) of period \(2Q\) and a finite nonempty \(D\subset\mathbb N_{>0}\) with
\[
 \sup_{u\in\mathbb R,\ a\in D}|G(u+2a)-\zeta_m G(u)|<c,\qquad
 \min_{a\in D}\|a\beta\|_\infty<\eta
 \quad(\beta\in\mathbb T^d).
 \tag{2}
\]
Indeed use the proposition in dimension \(d+1\), with \(\rho<\min(1/8,\eta/(2m))\) and \(\delta<c/m\). Take all signed representatives \(a\) of \(E\) with \(|a|<\rho Q\). Testing the generator at \((1/Q,b_1/Q,\ldots,b_d/Q)\) with \(b_j/Q\) nearest to \(\beta_j\) gives one such representative with \(\|a\beta\|_\infty<3\rho/2\). At each integer \(u\) place \(f(\lfloor u/2\rfloor\bmod Q)\) in the copy of \(\mathbb C^2\) indexed by \(u\bmod2\) in \(\mathbb C^4\), zero elsewhere. Use cosine-sine interpolation through angle \(\pi/2\) between consecutive orthogonal values, as in §8 of the cited preprint. This gives the claimed periodicity, norm and Lipschitz bound, and the step \(2a\) rotates within \(\delta\) uniformly since the errors interpolate in orthogonal blocks. Replace each negative \(a\) by \((1-m)a>0\). The step now approximates \(\zeta_m^{1-m}=\zeta_m\) with error at most \((m-1)\delta\), by reversing and iterating. The frequency error increases by a factor at most \(m-1\). This proves (2).

## 4. Inserting a prescribed residue

Enumerate stages \(j\ge1\) with an integer \(r_j\) at each, every integer occurring infinitely often. At stage \(j\) insert a nonempty finite set \(S_j\) of positive integers strictly larger than all previous steps, with
\[
 \min_{s\in S_j}\|(s-r_j)\alpha\|_\infty<1/j
 \quad(\alpha\in\mathbb T^j).
 \tag{3}
\]
Assign these steps the error bound \(\varepsilon_s=2^{-j-6}\). The invariant after each stage is an integer period \(T\) that is a power of two and a path component \(M\) of
\[
 \left\{F\in C(\mathbb R/T\mathbb Z,S^3):
 \ \sup_x|F(x+s)-i F(x)|<\varepsilon_s
 \quad\text{for every step assigned so far}\right\},
 \tag{4}
\]
on which the two fundamental orbit loops for translation and scalar phase have orders dividing powers of two. Specifically the torus acts by
\[
 ((a,b)\cdot F)(x)=e^{2\pi i b} F(x+aT).
\]
It preserves each component by connectedness. The set in (4) is open in the uniform topology; sufficiently small balls there are locally contractible by shortest-geodesic interpolation to their centers. Thus the components are open and locally contractible. The orbit-loop condition is independent of the base point in the component by free homotopy. Initially take \(T=1\) and the component of a constant map: the translation loop is constant and the phase loop contracts among constant maps in \(S^3\).

For a stage write \(r=r_j\). Apply §2 to \(M\) with the element
\[
 (gF)(x)=i F(x-r).
\]
This torus element has 2-power order because \(T\) is a power of two and \(r\) is integral. Obtain \(\Phi,m,h\) as in the lemma. For \(z\in S^{15}\), \(\Phi(z)\) is a whole old-period coloring. In particular
\[
 \Phi(\zeta_m z)(x+r)=i\Phi(z)(x).
 \tag{5}
\]
By compactness of the parameter sphere, for every old step the inequality in (4) has a uniform positive slack throughout this family. Choose \(c>0\) so that parameters at distance less than \(2c\) give functions at uniform distance less than the new error bound and less than every such old slack. Apply (2) with this \(m,c\) and \(d=j,\eta=1/j\).

Take a sufficiently large new power-of-two period \(P\) divisible by \(hT\), and set
\[
 B=T\left\lfloor P/(QT)\right\rfloor,\quad
 y(x)=G(2Qx/P),\quad z(x)=(y(x),0)\in S^{15},
 \qquad S_j=\{r+Ba:a\in D\}.
\]
The steps are positive and as large as needed, and (3) follows from (2) with \(\beta=B\alpha\). For all old steps \(s\), \(|y(x+s)-y(x)|\le4Q|s|/P<c\) for large \(P\). For \(s=r+Ba\) new, the real input to \(G\) changes by \(2Qs/P\), differing from \(2a\) by at most \(2Q(|r|+T\max D)/P\). Thus \(|y(x+s)-\zeta_m y(x)|<2c\) uniformly for large \(P\). All parameters except \(P,B\) are already fixed.

Define the new map
\[
 F'(x)=\Phi(z(x))(x).
\]
It is continuous of period \(P\). More generally any continuous \(P\)-periodic parameter \(Z(x)\in S^{15}\) satisfying
\[
 |Z(x+s)-Z(x)|<2c\quad(s\text{ old}),\qquad
 |Z(x+s)-\zeta_m Z(x)|<2c\quad(s\text{ new})
 \tag{6}
\]
gives a map \(\Phi(Z(x))(x)\) satisfying (4) for all steps. For old steps use uniform slack. For new steps use \(s\equiv r\bmod T\), (5) and the choice of \(c\). In particular \(F'\) is admissible.

We verify the loop condition in the component of \(F'\), taking care with tolerances. The equivariant disks given by §2 can have worse moduli of continuity and worse old-step slacks than \(\Phi\). Accordingly, in the choice of \(c\) above **include both entire disks of maps**, chosen before (2). Their parameter spaces are compact, their maps take values in \(M\), and every slice satisfies (5). Thus exactly the same \(c\) and the same argument work for every disk slice in place of \(\Phi\) in (6). The phase loop of \(F'\), repeated \(h\) times, now contracts by evaluating the phase disk at \(z(x)\) and then at \(x\).

For translation the new loop is
\[
 t\longmapsto F'(x+tP)=\Phi((y(x+tP),0))(x+tP),\qquad t\in\mathbb R/\mathbb Z.
\]
Homotope its sphere parameter through
\[
 Z_{t,u}(x)=\big(\cos u\,y(x+tP),\ \sin u\,y(x)\big),
 \qquad 0\le u\le\pi/2.
\]
All these parameters satisfy (6) by orthogonality and the uniform estimates already proved. Evaluation at \(x+tP\) instead of \(x\) uses the same estimates since (4) and (5) hold at every real argument. Thus this is a homotopy of loops in the admissible space. At its end the parameter is \((0,y(x))\), independent of \(t\), and the remaining loop translates \(\Phi\) through \(P/T\) old periods. This multiple of \(h\) contracts by evaluating the translation disk at \((0,y(x))\) and \(x\), using the necessary repetitions. All contractions lie in the same component by connectedness. This proves the invariant.

## 5. Compactness, coloring, and density

Take \(S_+=\bigcup_j S_j\); (3) gives Bohr denseness by padding finite frequency lists with zeros. Compactness on \((S^3)^{\mathbb Z}\) gives a configuration \(w_x\) satisfying all inequalities (4) at the integers, now with non-strict bounds. Identify \(\mathbb C^2=\mathbb H\) by \((z_1,z_2)\mapsto z_1+\mathbf j z_2\), so scalar multiplication by \(i\) is right multiplication by \(\mathbf i\). The Hopf map \(H(w)=w\mathbf j w^{-1}\in S^2\) is 2-Lipschitz and \(H(w\mathbf i)=-H(w)\). Hence \(v_x=H(w_x)\) satisfies the theorem, with upper bound \(2\varepsilon_{|s|}\) in each direction.

Identify \(\mathbb R^3\) isometrically with the coordinate-sum-zero space in \(\mathbb R^4\) and color by a largest coordinate, breaking ties arbitrarily. A unit vector has some absolute coordinate at least \(1/2\), so its largest coordinate is at least \(1/6\). Equal colors would give a sum of norm at least \(1/3\), impossible on an edge. Fewer than four colors are impossible by [Hexagon 2612.02592v1, Proposition 2](https://hexagonmath.org/pdf/2612.02592v1#page=3), the winding argument for any Bohr-recurrent set.

Finally take a minimal nonempty compact shift-invariant subsystem of the orbit closure of \(v\), and any ergodic probability there. All configurations retain the same edge bounds. For \(0<\lambda<\min(1,2\varepsilon)\), a uniformly random direction \(u\in S^2\) gives expected measure \((1-\lambda)/2\) to the open cylinder \(u\cdot v_0>\lambda\), since a coordinate of a uniform vector on \(S^2\) is uniform on \([-1,1]\). Fix a direction with at least this measure and take a point generic for its indicator in positive and negative time. The return set \(A\) has the asserted ordinary density and is syndetic by minimality and a finite subcover by translates. No sufficiently late step of \(S\) occurs in \(A-A\), since two visits would give sum norm \(>2\lambda\). Every tail is Bohr dense by (3), proving the consequence. \(\square\)

## 6. Relative version

In §4 the finite tests are unchanged if the proposed steps are replaced by integers congruent to them modulo the **new** period \(P\). To run all stages inside any given Bohr-dense \(B_0\), first require (3) with \(1/(2j)\) in place of \(1/j\), simply changing the input radius. For each of the finitely many proposed steps \(w=r+Ba\), select a finite list of replacements \(s\) in the prescribed set \(B_0\) such that
\[
  s\equiv w\pmod P,\qquad
  \min_{s\text{ on this list}}\|(s-w)\alpha\|_\infty<1/(2j)
  \quad(\alpha\in\mathbb T^j).
\]
Require all the replacements to have absolute value larger than all earlier actual steps, and to be nonzero. Indeed deleting a finite set leaves Bohr density: the topology is Hausdorff with no isolated points, the latter by simultaneous Dirichlet approximation, so any nonempty open set contains one missing a prescribed finite set. For each \(\alpha\), Bohr density with the extra frequency \(1/P\) and sufficiently small radius gives one such \(s\). Its strict error bound persists on an open neighborhood of \(\alpha\), so take a finite subcover of \(\mathbb T^j\).

These lists together give (3) with \(1/j\). All checks for period \(P\), including the loop homotopies, hold for the actual steps by exact periodicity. At later stages keep the actual, possibly negative, integers in (4), choosing the next period large relative to their absolute values. Compactness and the Hopf coloring proceed unchanged, giving a Bohr-dense subset \(B'\subset B_0\) and proving the relative theorem. \(\square\)

## 7. All translates simultaneously

Enumerate the integers \(a_1=0,a_2,\ldots\). At stage \(j\) use the old proof with one family for each \(\ell\le j\). The \(\ell\)-th family is activated at stage \(\ell\) and its constraints (4) are imposed on the steps \(s-a_\ell\) for actual \(s\) inserted at stages \(\ell,\ldots,j\), with error bounds from their insertion stages. Use a common period \(T\). The newly activated family starts at that same \(T\) with no constraints and the constant-map component. In the topological lemma use
\[
  (g_\ell F)(x)=i F(x-r+a_\ell)
\]
for the \(\ell\)-th family, so (5) now reads \(\Phi_\ell(\zeta_m z)(x+r-a_\ell)=i\Phi_\ell(z)(x)\).

Take a common \(m\) equal to the largest of the finitely many powers of two \(m_\ell\) returned by the lemma. If necessary precompose the \(\ell\)-th map and its disks by the equivariant sphere map given by raising each complex coordinate to \(m/m_\ell\) and normalizing the resulting nonzero vector. Take a common \(h\) by repeating fillings. The choice of \(c\) in §4 is made simultaneously for these finitely many compact families. Use one instance of (2) and one new period \(P\), large enough for every old translated step and for all offsets \(r-a_\ell\) in the estimates of §4. In particular only the **estimate** and twist use these offsets: the single proposed set still consists of \(w=r+Ba\), independent of \(\ell\), so the Bohr tests target \(r\) as required. Increase \(P\) so each \(w\) exceeds every \(|a_\ell|\), and choose actual representatives as in §6 also with absolute value exceeding them. Periodicity still identifies every translated actual step with the corresponding translated proposed step modulo \(P\); old constraints always use the actual values. The homotopies of §4 apply in every family separately. This establishes the induction.

For fixed \(\ell\), compactness gives the four-coloring and the sphere property on the tail of \(B'-a_\ell\) starting from stage \(\ell\). Each such tail is Bohr dense. The finitely many omitted nonzero differences can be avoided by an additional coloring by residues modulo any integer larger than all their absolute values. The product is a finite proper coloring for \((B'-a_\ell)\setminus\{0\}\). For \(\ell=1\) there is no exceptional prefix. \(\square\)


## 8. The density supremum is not attained

If a set \(A\subset\mathbb Z\) avoids a nonzero distance, its upper Banach density is at most \(1/2\): on each finite interval the two indicators of \(A\) and its translate at that distance have sum at most one, up to endpoint terms when averaging. In fact if \(A-A\) misses an entire Bohr-dense set \(S\), then the density is strictly below \(1/2\). Otherwise take a weak limit of orbit averages of the indicator configuration over intervals along which its density tends to \(1/2\). This yields an invariant probability for the shift on the orbit closure, with `1`-cylinder \(C\) of measure \(1/2\). The forbidden-distance constraints are closed. Thus \(C\) and \(T^sC\) are disjoint and complementary modulo null sets for every \(s\in S\). Any integer relation among elements of \(S\) has an even sum of coefficients: otherwise it would identify \(C\) with its complement modulo null sets. So taking every \(s\) to \(1\bmod 2\) defines a homomorphism on the subgroup generated by \(S\). That subgroup is \(\mathbb Z\), since a proper subgroup is closed and not dense in the Bohr topology. The homomorphism cannot take an even element of \(S\) to \(1\), yet Bohr density guarantees such an element. Consequently the supremum is exactly \(1/2\), but no avoiding set attains it. \(\square\)
