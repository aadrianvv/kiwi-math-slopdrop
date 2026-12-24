# Sharp power lower bound for essential self-adjointness of a weighted Laplacian

Research companion, 18 December 2026. Let \(n\ge3\), let \(\rho>0\) be smooth on \(\mathbb R^n\), and give \(A=-\rho^{-1}\Delta\) the initial domain \(C_c^\infty(\mathbb R^n)\) in \(L^2(\rho\,dx)\). Here “essentially self-adjoint” refers to this minimal realization, not to a preselected self-adjoint extension.

**Theorem.** If \(\rho(x)\ge c(1+|x|^2)^{-\beta/2}\) for some \(c>0\) and \(\beta\le n\), then \(A\) is essentially self-adjoint. For each \(\beta>n\) there exists smooth positive \(\rho\ge(1+|x|^2)^{-\beta/2}\) for which it is not, even though \(\int_{\mathbb R^n\setminus E}\rho\,dx=\infty\) for every closed \(E\) of finite harmonic capacity. In particular the universal lower-bound exponent \(n\) is sharp even upon imposing the latter necessary condition. This does not give a sharp criterion for completely arbitrary densities.

The latter condition is (5.9) in [Maz’ya (2018), §5.9, Problem 30, p. 17](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=17). Maz’ya credits [Eidus (1990)](https://www.sciencedirect.com/science/article/pii/002203969090081Y) for the finite-mass obstruction; Eidus treats fast decaying densities and, in particular, the spectral and parabolic behavior in that regime. A finite-mass example does not address sharpness under (5.9). See the [separate counterexample](mazya-weighted-laplacian-infinite-deficiency.md) for infinite deficiency and a conservative Friedrichs diffusion, properties not needed for the theorem here.

## 1. Sufficiency

More generally assume \(\int^\infty r^{n-1}\min_{\omega\in S^{n-1}}\rho(r\omega)\,dr=\infty\). If \(u\in\ker(A^*+1)\), testing against \(C_c^\infty\) gives \(\Delta u=\rho u\) distributionally. Local smoothness follows by elliptic regularity. Then \(\Delta |u|^2=2|\nabla u|^2+2\rho|u|^2\ge0\), so if \(u\ne0\) the spherical mean of \(|u|^2\) is bounded below by a positive constant for all sufficiently large radii. The assumed integral contradicts \(u\in L^2(\rho\,dx)\). Thus \(\ker(A^*+1)=0\). For the nonnegative Friedrichs extension \(A_F\), any \(v\in D(A^*)\) differs from \((A_F+1)^{-1}(A^*+1)v\) by a member of this kernel, proving \(A^*=A_F\). The displayed radial integral condition includes the stated \(\beta\le n\).

## 2. An almost-full harmonic cone and a positive smoothing

Fix \(\beta>n\). On \(S^{n-1}\) remove a small cap about the north pole, writing the remaining open domain as \(G=\{\theta>\theta_0\}\) for polar angle \(\theta\). Its lowest Dirichlet eigenvalue \(\lambda>0\) tends to zero as \(\theta_0\downarrow0\): a cutoff of the constant function near the pole has energy tending to zero while its norm stays bounded below. In spherical dimension \(>2\) use a cutoff between \(\theta_0\) and \(2\theta_0\); in dimension two use a log cutoff between \(\theta_0\) and \(\sqrt{\theta_0}\). Choose the cap so that the positive solution of \(\alpha(\alpha+n-2)=\lambda\) has \(n+2\alpha<\beta\). The positive principal eigenfunction \(\psi\) on \(G\) is axial by uniqueness up to scaling, has \(\psi(\theta_0)=0\), and \(\psi'(\theta_0)>0\) by the Hopf lemma.

Extend \(\psi\) to an axial smooth function on the sphere as follows. Continue its axial linear ODE through \(\theta_0\) slightly into the cap, retaining \(\psi<0\), \(\psi'>0\), and \((\Delta_S+\lambda)\psi=0\) in that inner band. At smaller polar angles extend with positive derivative by integrating backwards from a point in the band. The derivative is chosen to agree with the continued germ near that point and equal \(2L\theta\) for \(\theta\le 1/L\); one can blend this to a fixed bounded positive smooth derivative by angle \(2/L\). The integral of the derivative is bounded independently of large \(L\), so \(\psi(0)<0\) stays bounded. Near the pole \(\psi=\psi(0)+L\theta^2\), smooth in normal coordinates, and \(\Delta_S\psi(0)=2(n-1)L\). Fix \(L\) large enough that \((\Delta_S+\lambda)\psi>0\) near the pole. Hence the angular support of \((\Delta_S+\lambda)\psi\) lies away from the nodal latitude on the negative side. On the closure of the set where this quantity is negative, both \(|\psi|\) and \(|\nabla_S\psi|\) are bounded below. Globally \(\psi,\nabla_S\psi\) have no common zero.

For \(r>0\) put \(h(r,\omega)=r^\alpha\psi(\omega)\). Fix \(\kappa>\max\{1,n+2\alpha-2\}\). Take smooth \(g:\mathbb R\to\mathbb R\) zero on \((-\infty,0]\), with \(0\le g'\le\kappa\), \(0\le g''\le\lambda/4\), and \(g'=\kappa\) eventually. A smooth slow ramp of the derivative has these properties. Set
\[
 w=a r^\alpha e^{-g(\log r)},\qquad s=h/w,\qquad
 F(s)=s\Phi(s)+\varphi(s),\qquad u=wF(s),
\]
where \(\varphi,\Phi\) are the standard normal density and distribution function and \(a>0\) is small. Here \(F\) is strictly positive (it is the mean of the Gaussian positive part), \(F'=\Phi\), and \(F-sF'=\varphi\). In particular \(u\) is positive on \(r>0\). Differentiation gives
\[
\begin{split}
\Delta u&=\Phi(s)\Delta h+\frac{\varphi(s)}w
   \big[|\nabla h-s\nabla w|^2+w\Delta w\big],\\
|\nabla h-s\nabla w|^2&=r^{2\alpha-2}\big[(g')^2\psi^2+|\nabla_S\psi|^2\big],\\
 w\Delta w&=a^2r^{2\alpha-2}e^{-2g}
      \big[(\alpha-g')(\alpha+n-2-g')-g''\big].
\end{split}
\tag{1}
\]
The derivatives of \(g\) are evaluated at \(\log r\). If \(\Delta h\ge0\) and \(g'\) is at most a sufficiently small fixed positive number, the bracket in the third line is at least \(\lambda/2\). For larger \(g'\), the second line is bounded below by a positive constant times \(r^{2\alpha-2}\), since \(\psi,\nabla_S\psi\) have no common zero, while the third line's negative part is at most \(C a^2 r^{2\alpha-2}\). If \(\Delta h<0\), the gradient part alone has this same positive lower bound since \(|\nabla_S\psi|\) is bounded below there. The additional negative contribution after factoring \(\varphi(s)/w\) out of the first line is at most
\[
  w\,\frac{\Phi(s)}{\varphi(s)}\,|\Delta h|
    \le \frac{w^2}{|h|}|\Delta h|
    \le C a^2r^{2\alpha-2},
\]
by the Gaussian Mills estimate at \(s<0\) and \(|\psi|\) bounded below there. Choose \(a\) small to obtain \(\Delta u>0\) everywhere away from the origin.

Near the origin \(u\) is homogeneous of degree \(\alpha>0\) and tends to zero, so replace it in a small ball by a smooth strictly subharmonic positive patch. Explicitly choose an outer radius \(R\le1\) and \(v=c_0+c_1r^2\) with \(c_0,c_1>0\) so small that \(v<u\) on \(|x|=R\). On a sufficiently small inner sphere \(u<v\). On the annulus between these spheres take a smooth maximum of \(u,v\), equal to the ordinary maximum outside a narrow transition in \(u-v\), and use \(v\) inside and \(u\) outside. The smooth maximum is obtained from \((u+v+\ell(u-v))/2\) with \(\ell\) an even smooth convex regularization of absolute value and \(|\ell'|\le1\). Choose its transition width smaller than the strict gaps on the two spheres. Its Laplacian is strictly positive by the chain rule (the coefficients on \(\Delta u,\Delta v\) are nonnegative with sum one, and the quadratic term is nonnegative). Continue to denote the resulting smooth positive function by \(u\).

## 3. Integrable weighted mass but infinite Dirichlet energy

For large \(r\), \(e^{-g}\asymp r^{-\kappa}\), \(u=O(r^\alpha)\), and \(|s|\) is at least a constant times \(r^\kappa\) away from a fixed small nodal band. Where \(\Delta h\ne0\) specifically, \(s\le-c r^\kappa\); therefore \(u\,\Phi(s)\Delta h\) decays faster than any power in absolute value. In the other term of \(u\Delta u\) from (1), the square bracket is \(O(r^{2\alpha-2})\) and the scalar factor is \(F(s)\varphi(s)\). The angular integral of this factor is \(O(r^{-\kappa})\): away from the nodal band use Gaussian decay, and in the band change variables by the regular axial coordinate \(\psi\) and then \(s=\psi e^g/a\), using \(\int_{\mathbb R}F(s)\varphi(s)\,ds<\infty\). Consequently
\[
  \int_{\mathbb R^n}u\Delta u\,dx<\infty
\]
by \(\kappa>n+2\alpha-2\).

Put \(\rho_0=\Delta u/u>0\). In a fixed angular strip with positive angular measure strictly inside the continued harmonic negative band, \(\Delta h=0\) and \(\psi\le-c<0\). The square bracket in (1) is at least \(c' r^{2\alpha-2}\) there for large \(r\), by \(g'=\kappa\) and the decaying factor in \(w\Delta w\). Since \(F(s)\le\varphi(s)\) for \(s<0\), we get
\[
 \rho_0\ge c' r^{2\alpha-2}/w^2\ge c''r^{2\kappa-2}.
\]
The strip outside a fixed ball has infinite Lebesgue volume and \(\rho_0\) bounded below there. Every closed \(E\) of finite harmonic capacity has finite volume by the Sobolev capacity bound (applied first to compact subsets); hence \(\int_{\mathbb R^n\setminus E}\rho_0\,dx=\infty\).

Define \(\rho=\rho_0+(1+r^2)^{-\beta/2}\). The already proved integral and \(u=O(r^\alpha)\), \(\beta>n+2\alpha\), imply \(u\in L^2(\rho\,dx)\). Also
\[
 \int \rho^{-1}|\Delta u|^2\,dx\le\int u\Delta u\,dx<\infty.
\]
Testing against \(C_c^\infty\) therefore puts \(u\) in \(D(A^*)\). But on a fixed positive angular strip where \(\psi\ge c>0\),
\[
 u_r=\alpha r^{\alpha-1}\psi\,\Phi(s)+w'\varphi(s)
       \sim \alpha r^{\alpha-1}\psi
\]
uniformly; indeed \(s\ge c' r^\kappa\) and \(w'=(\alpha-\kappa)w/r\) at large radii. This gives \(\nabla u\notin L^2(dx)\). The Friedrichs form is the closure of \(\int|\nabla v|^2\,dx\) on the initial domain; the weighted convergence there implies local \(L^2\) convergence, so all form-domain functions have distributional gradient in \(L^2(dx)\). Thus \(u\notin D(A_F)\). This proves the failure of essential self-adjointness under the asserted power lower bound and capacity condition.
