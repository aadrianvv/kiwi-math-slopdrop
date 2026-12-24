# The exact logarithmic vertex count of a high Poisson–Voronoi cell in every dimension

[Calka–Demichel–Enriquez, *Elongated Poisson–Voronoi cells in an empty half-plane*, Adv. Math. 410 (2022), 108721, Theorem 1.1(iii), p. 5](https://arxiv.org/pdf/2203.10806#page=5) prove the planar vertex-count asymptotic \((4/5)\log H\) and discuss the difficulty of extending their theorem beyond the plane. We prove the vertex-count conclusion in all dimensions, with a universal integral for the exact coefficient. Their planar result is prior. The Palm law and whole-cell Hausdorff limit are in the [same-package companion](calka-demichel-enriquez-elongated-voronoi-all-dimensional-menhir.md). We do not claim variance or fluctuation asymptotics here.

## 1. The coefficient

Take the unit Poisson process on \(\mathbb R^{d-1}\times(-\infty,0)\), and let \(C_H\) be the typical cell with unique highest point \((0,H)\), under the highest-point Palm law. Put \(m=d-1,\ c=\kappa_m/(m+2)\), where \(\kappa_m=|B^m|\). Then in probability and in \(L^1\),
\[
 \frac{f_0(C_H)}{\log H}\longrightarrow
 L_d:=\frac{|S^{m-1}|}{2d(d+1)c^d}
 \int_{(B^m)^d}\big|\det[\,e+u_i,\ 1-|u_i|^2\,]_{i=1}^{d}\big|\,d\mathbf u,
 \tag{1}
\]
where \(e\) is any horizontal unit vector and \(|S^0|=2\). The coefficient is finite and strictly positive.

Use the companion Palm notation: rescaled sites \((v,z)\) have unit intensity before conditioning, the top is at query \((x,\tau)=(0,1)\), and powers are \(|v-x|^2+2\tau z+\epsilon z^2\), with \(\epsilon=H^{-2d/(d+1)}\). The \(d+1\) contact sites at that point are marked, with common power \(s\), and the rest of the process is a unit process \(\Pi\) restricted outside the Palm bowl. The chosen nucleus is \(i\), with \(z_i\le s/2\). The deleted bowl lies entirely below depth \(z=s/2\). The joint law of \((s,\mathbf v)\) converges to its limiting density in total variation, and \(s\) has bounded moments of every fixed order as \(H\to\infty\), by the dominated bound in the companion. Projections of the marked sites are almost surely distinct.

## 2. A uniformly integrable band comparison

For \(J=\lfloor\log H\rfloor\) assign the true vertices with heights in \([e^{-J},1)\) in query coordinates to bands \(\tau\in[e^{-j},e^{1-j})\), \(1\le j\le J\); use half-open bands and count the unique top separately. Put \(\delta_j=e^{-j/(m+2)}\) and make the band changes
\[
 v=v_i+\delta_j w,\quad z=\delta_j^{-m}r,\quad x=v_i+\delta_j y,\quad \tau=e^{-j}t.
\]
The raw site transformation preserves volume. After division by \(\delta_j^2\), the powers are
\[
 |w-y|^2+2tr+\theta r^2,\qquad
 \theta=(H e^{-j})^{-2d/(d+1)}\le1,\qquad 1\le t<e. \tag{2}
\]
The selected nucleus is at \((w,r)=(0,\delta_j^m z_i)\); the excluded Palm bowl is under \(r=\delta_j^m s/2\). Let \(A_{H,j}\) count actual cell vertices in this band, not the extra vertices of a clipped cell.

We first bound all moments uniformly in the band, conditional on the contact tuple, by a polynomial in \(1+s\). For \(M\ge1+s\), take \(m+1\) horizontal balls of radius \(\eta_d M\) about \(M\) times the unit vertices of a regular simplex, and require a raw competitor in each crossed with the depth interval \([s+1,s+2]\). These boxes are above the deleted portion and contain volume at least \(c_d M^m\) each. Failure costs at most \(C_d e^{-c_dM^m}\). On success, the horizontal displacements positively span a ball of radius \(c_dM\). The half-space inequalities against just these competitors then give uniform horizontal containment \(|y|\le C_d M\) throughout the band, since each right-hand side in the inequality for \(2 w\cdot y\) is at most \(C_d M^2\). The selected nucleus has power bounded above by \(C_d M^2\) there. Any competing point that could tie or beat it must have \(|w|\le C_d' M,\ r\le C_d' M^2\) by (2); enlarge the window to include the guards. The actual count, on this event, is at most \((N_{\rm raw}+d+1)^d\), where \(N_{\rm raw}\) is the Poisson count in this deterministic window, since almost surely exactly \(d\) other sites define each vertex of the selected cell. This uses only sites of the original power diagram, not boundary constraints for the band. The first successful dyadic guard scale \(M=2^\ell(1+s)\) gives the claimed conditional moment bounds. Explicitly for \(\ell\ge1\), apply Cauchy–Schwarz to the appropriate polynomial moment of this window count and failure at the previous scale; its polynomial growth in \(M\) is summable against \(C\exp(-c(2^{\ell-1}(1+s))^m)\). The same proof applies to the ideal count introduced below, with no excluded bowl, a nucleus at depth zero, and \(\theta=0\).

For the part below the bands, use the same change with \(\delta=H^{-1/(m+2)}\). Then \(t=H\tau\le e,\ \theta=1\), and the nucleus depth and deleted region are again bounded by \(s/2\). Use the very same guards. The differences \(r_{\rm guard}-r_i\) are at least \(1\); a convex weighted sum of their inequalities kills \(y\) and implies \(t\ge-C_dM^2\). The individual upper bounds for \(t\le e\) still give \(|y|\le C_dM\). Writing the powers plus \(t^2\) as \(|w-y|^2+(r+t)^2\) confines every potentially active site to a deterministic window with \(|w|,r\le C_d'M^2\). The same dyadic polynomial-moment estimate covers the entire lower piece, including negative physical heights. Thus its expected count is \(O_d(1)\) after averaging over the Palm tuple. These bounds also control all end bands.

Define the ideal cell with an inserted site at \((0,0)\), a raw unit process on \(\mathbb R^m\times(0,\infty)\), and \(\theta=0\). At positive height it is the half-space intersection
\[
 \mathcal Q=\{(y,t): |w|^2-2w\cdot y+2tr\ge0\ \hbox{for every raw site }(w,r)\}.
\]
For \(Y_j^H\), use the raw process in (2) before the Palm deletion and count the true ideal-cell vertices in \(1\le t<e\). If \(H\to\infty\) along any sequence with \(j\to\infty,\ J-j\to\infty\), then
\[
                      \mathbb E|A_{H,j}-Y_j^H|\longrightarrow0. \tag{3}
\]
Here is a common-process proof of the required comparison. For this single-band joint law, the band-scaled raw process is again unit Poisson independent of the contact tuple, so it may be coupled as one fixed process throughout the sequence. Separately couple the Palm tuples to converge almost surely, by their TV convergence. Then \(\theta\to0\), the selected depth \(\delta_j^m z_i\to0\), and the other finitely many marked sites escape horizontally because the limiting projections are distinct. A sufficiently large successful guard chosen from the common raw process, above the bounded Palm depths, works for all sufficiently late terms and for the ideal cell, so only a single fixed bounded window matters. No point of the raw process in that window is removed eventually, because the deleted portion has maximum depth \(\delta_j^m s/2\to0\) and there are only finitely many window sites of positive depth. In the ideal comparison every \(d\)-tuple of active-condition normals is independent almost surely by absolute continuity. No vertex lies on \(t=1\) or \(t=e\), nor do \(d+1\) other sites tie there or at any positive-height vertex: after fixing the determining sites, another tie lies on a power-bowl boundary of zero intensity, and the fixed-height condition on the determining sites is a nontrivial equation. For the latter one can multiply all their \(r\)-coordinates by a common scalar and vary it, which changes any positive vertex height inversely. These statements hold for all finite subsets of the process by Mecke and countable exhaustion. Consequently each candidate vertex from the finite window, and its membership in the band and cell, is stable under convergence of the defining half-spaces. On this coupling the two counts eventually coincide. The uniform polynomial moment bound and Palm tail convert this to (3). Using a different common-process coupling to prove (3) does not change the same-raw joint law of that pair of counts.

## 3. Ergodic summation and exact mean

For each \(H\) the entire sequence \((Y_j^H)_{j\ge1}\) has the same stationary law, regardless of the independently selected horizontal center \(v_i\). It is obtained from the raw process centered there by successive iterations of the dilation
\[
                (w,r)\mapsto(e^{1/(m+2)}w,e^{-m/(m+2)}r).
\]
The transformation preserves volume and is mixing for the Poisson law: for any two bounded windows, the overlap of one with a far iterate of the other tends to zero, since the iterated window's depth range shrinks geometrically; the overlap is inside the fixed window's bounded horizontal range. Restrictions to disjoint pieces are independent, and the probability of a shared point in the overlap is at most its volume. Approximation by bounded-window events extends mixing to the entire process. Thus the ideal band's empirical mean converges to \(\mathbb E Y_1^H\) in \(L^1\) by the ergodic theorem and the uniform second moment. By (3), the supremum of the mean errors over bands with \(j\) and \(J-j\) both at least \(K\) tends to zero as \(K\to\infty\) (otherwise take a contradicting sequence). The at most \(2K\) remaining band errors cost \(O_d(K)\) by the moment bounds. The single top and the lower-piece count are \(O_d(1)\) in mean. Divide by \(J\sim\log H\), then let \(K\) increase; this proves the convergence with coefficient \(\mathbb E Y_1^H\).

For that mean use Mecke on the \(d\) sites other than the inserted nucleus defining an ideal vertex at \((y,t)\). They have
\[
             r_i=\frac{2w_i\cdot y-|w_i|^2}{2t}\ge0,
 \qquad
 \left|\frac{\partial(r_i)_{i=1}^d}{\partial(y,t)}\right|
             =t^{-d}|\det[\,w_i,\ -r_i\,]_{i=1}^d|.
\]
For fixed horizontal coordinates the map is injective off the zero determinant, by the independent linear contact equations when the depths are given. The void mass below that query's common power is \(\int(2w\cdot y-|w|^2)_+\,dw/(2t)=c|y|^{m+2}/t\); the emptiness criterion suffices because the \(d\) defining hyperplanes are independent. Integrate with factor \(1/d!\), \(1\le t<e\), and set \(y=R e,\ w_i=R(e+u_i)\) after rotating the horizontal variables. Now \(r_i=R^2(1-|u_i|^2)/(2t)\). The determinant contributes \(R^{m+2}/(2t)\) times the determinant in (1), the other horizontal volume factors are \(R^{md}\) and \(|S^{m-1}|R^{m-1}dR\). Since \(m+2+md+m-1=d(d+1)-1\), the radial integral is
\[
 \int_0^\infty R^{d(d+1)-1}e^{-cR^{d+1}/t}\,dR
                 =\frac{\Gamma(d)}{d+1}(t/c)^d.
\]
The remaining time integral is \(\int_1^e dt/t=1\), and \(\Gamma(d)/d!=1/d\), giving (1). The determinant is nonzero on an open subset: replacing its last column by \(-|w_i|^2\) after writing \(w_i=e+u_i\) preserves the absolute determinant, and one may use two different positive multiples of \(e\) near \(e\) together with \(m-1\) small independent transverse perturbations of \(e\). In \(d=2\), the integral is \(\int_{[-1,1]^2}(1+u_1)(1+u_2)|u_1-u_2|\,d\mathbf u=32/15\), and the prefactor is \(3/8\), giving exactly the known \(4/5\).
