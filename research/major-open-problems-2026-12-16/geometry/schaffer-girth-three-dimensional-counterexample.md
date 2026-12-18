# A degree-12 rational certificate for Schäffer's girth counterexample

Research companion, 18 December 2026. The unrestricted conjecture and its equality statement were already refuted in [the December 17 manuscript on this branch](schaffer-girth-unrestricted-counterexample.md), using a degree-24 perturbation. This companion gives a distinct degree-12 perturbation and a compact exact Bernstein-polynomial certificate. It is not a second result in the ranking.

**Theorem.** There are real-analytic, positively curved, centrally symmetric unit spheres in three-dimensional normed spaces, arbitrarily close in \(C^\infty\) to the Euclidean sphere, whose intrinsic norm girth is strictly larger than \(2\pi\). There are also non-Euclidean spheres arbitrarily close to the round sphere with girth exactly \(2\pi\).

The concrete counterexample family is the radial perturbation \(\rho_\epsilon=1+\epsilon f\) of the unit ball, where on the Euclidean unit sphere
\[
 A=x^2y^2+y^2z^2+z^2x^2,\quad B=x^2y^2z^2,\qquad
 f=15A+1569B+99A^2-9662AB+103A^3+40306B^2. \tag{1}
\]
The statement holds for all sufficiently small nonzero real \(\epsilon\). Positivity of the reduced second variation on the entire space of great circles is proved by a finite rational certificate (§3); no geometric evolution or roots are approximated numerically.

**Scope and attribution.** J. J. Schäffer, *Geometry of Spheres in Normed Spaces* (Marcel Dekker, 1976, p.97), asked the conjecture; [Álvarez Paiva, *Some Problems on Finsler Geometry*, Problem 6](https://www.nzdr.ru/data/media/biblio/kolxoz/M/MD/MDdg/Dillen%20F.%2C%20Verstraelen%20L.%20%28eds.%29%20Handbook%20of%20Differential%20Geometry.%20Vol.2%20%28Elsevier%2C%202006%29%28ISBN%20044452052X%29%28575s%29_MDdg_.pdf#page=29) quotes exactly the 3D assertion; his [*Dual spheres have the same girth*, §1](https://arxiv.org/html/math/0408414#S1) states the conjecture for dimension greater than two. Our \(d=3\) examples refute it in that general formulation too. His theorem of equality with the dual girth, Faifman's [quotient-girth results](https://doi.org/10.4310/jdg/1352297806), and the similarly named inverse-matrix Schäffer conjecture are separate. This note makes no claim about the sharp maximum girth, a separate counterexample in each higher dimension, or the existence of a shorter nonsymmetric closed geodesic than the girth. The earlier manuscript linked above has the same conjectural scope; the new contribution here is this polynomial and simpler verification.

## 1. Reduction to a quadratic problem over great circles

For a positive smooth even perturbation \(\rho_\epsilon=1+\epsilon f\), the radial graph bounds a symmetric norm ball with positive Euclidean curvature if \(|\epsilon|\) is small: \(1/\rho_\epsilon\) is the support function of its polar, with \(\nabla^2(1/\rho_\epsilon)+(1/\rho_\epsilon)I\) positive definite. Give the sphere its intrinsic length from the ambient norm, and transfer it to \(S^2\) by radial parametrization. Denote the norm then by \(\|\cdot\|_\epsilon\); in ambient coordinates
\[
 \|v\|_\epsilon=|v|/\rho_\epsilon(v/|v|).
\]
The pullback is a smooth reversible strongly convex Finsler metric, smoothly tending to the round one off zero velocity.

The girth \(\mathfrak g_\epsilon\) is the infimum of lengths of centrally symmetric closed rectifiable curves on the norm-unit sphere. It equals \(2\min_p\operatorname{dist}(p,-p)\): any such parametrized closed curve has two pieces from any chosen \(p\) to its antipode, and a minimizing segment between closest antipodes followed by its antipodal image achieves this. In the latter closed curve every half-arc around a paired moving pair of antipodes is still minimizing (has the same minimum length in an arc-length parametrization), including the seam of the construction. It is consequently a smooth closed geodesic and admits a constant-speed parametrization on \([0,2\pi]\) with \(\gamma(\theta+\pi)=-\gamma(\theta)\) on the pullback sphere.

Let \(E\) be an oriented plane through zero, with positively ordered orthonormal basis \(u_0,v_0\) and unit normal \(n\). Put
\[
 u(\theta)=u_0\cos\theta+v_0\sin\theta,\quad v(\theta)=u'(\theta),\quad
 F(\theta)=f(u(\theta)),\quad G(\theta)=df_{u(\theta)}(n).
\]
Write \(F_+(\theta)=F(\theta+\pi/2)\) and likewise for \(G_+\). For a small function \(w\) with \(w(\theta+\pi)=-w(\theta)\), write \(u_w=\sqrt{1-w^2}u+wn\). Let \(L_\epsilon(w;E)\) be the norm length of the radial graph along this spherical curve. With \(\|w\|_{C^1}\) small, Taylor expansion gives
\[
\begin{split}
 L_\epsilon(w;E)
 &=2\pi+\tfrac12\int(w'^2-w^2)\,d\theta
       +\epsilon\int(wG-w'G_+)\,d\theta+\epsilon^2 H_E+\mathcal R,\\
 H_E&=\int\left[\tfrac12(F')^2+F'F'_+ + F_+^2-FF_+\right]\,d\theta, \tag{2}\\
 |\mathcal R|&\le C_f\big[(\|w\|_{C^1}+|\epsilon|)\|w\|_{H^1}^2+
              \epsilon^2\|w\|_{H^1}+|\epsilon|^3\big].
\end{split}
\]
Integrals are over \([0,2\pi]\) and constants are uniform over \(E\). To see the round term, \(|u_w'|^2=1-w^2+w'^2/(1-w^2)\). At first order in \(\epsilon\) the integrand is \(|u_w'|\,[f(u_w)-f(u_w'/|u_w'|)]\); its value at \(w=0\) integrates to zero and its linearization in \(w\) is \(wG-w'G_+\). At \(w=0\) the ambient radial velocity is \((1+\epsilon F)v+\epsilon F'u\); its Euclidean speed is \(1+\epsilon F+\frac12\epsilon^2(F')^2+O_f(|\epsilon|^3)\), and its direction is at angle \(\theta+\pi/2-\epsilon F'+O_f(\epsilon^2)\). Dividing by the radial function at that direction gives the \(\epsilon^2 H_E\) term. All remainders are ordinary Taylor remainders in the three variables \(\epsilon,w,w'\) on a fixed compact neighborhood; integration bounds the two mixed and the cubic terms as displayed.

Here is why (2) controls the actual minimizing curves rather than only their intersections with planes. As \(\epsilon\to0\), every girth minimizer is \(C^1\)-close to a round great circle, uniformly in the sense that its distance to the set of parametrized great circles tends to zero. Indeed metric comparison implies its Finsler speed in period \(2\pi\) tends uniformly to one. Smooth convergence of the nonzero-speed geodesic ODE and compactness of initial data imply subsequential \(C^1\) convergence to the round geodesic with unit speed and period \(2\pi\), necessarily a great circle of one traversal. For each nearby curve, the angular coordinate of its projection to a sufficiently close oriented plane is strictly increasing through one turn; use it as the parameter. The antipodal relation then becomes \(w(\theta+\pi)=-w(\theta)\) in the height graph.

Choose the plane so that both first Fourier coefficients of \(w\) vanish. For the reference great circle a two-parameter tilt of the plane changes its height to first order by independent multiples of \(\cos\theta,\sin\theta\). The map of the tilt parameters to \(\int w(\theta)(\cos\theta,\sin\theta)d\theta\) is continuously differentiable, with derivative continuous in the original curve in \(C^1\): express the integrals in the original parameter using the angular Jacobian of its projection. A uniform local inverse, or the contraction iteration using the limiting invertible derivative, gives the required small tilt. The remaining anti-periodic frequencies have \(|k|\ge3\), so \(\int(w'^2-w^2)\ge c\|w\|_{H^1}^2\). Comparing (2) for the minimizer with \(L_\epsilon(0;E)\le 2\pi+C_f\epsilon^2\), and using \(\|w\|_{C^1}\to0\), gives
\[
 c\|w\|_{H^1}^2\le C_f|\epsilon|\|w\|_{H^1}+C_f\epsilon^2,\qquad
 \|w\|_{H^1}=O_f(|\epsilon|).
\]
In particular its remainder in (2) is \(o(\epsilon^2)\), uniformly over every sequence of minimizers.

Use Fourier coefficients \(\widehat F_k=(2\pi)^{-1}\int F e^{-ik\theta}\) and similarly for \(G\). For the first harmonic of the forcing \(G+G_+'\), the Fourier multiplier \(1+i k i^k\) is zero at \(k=\pm1\). Complete the square in \(w\) on the \(|k|\ge3\) anti-periodic modes. From (2) and the minimizer remainder we get
\[
 \mathfrak g_\epsilon\ \ge\ 2\pi+\epsilon^2\min_E Q_E+o(\epsilon^2),
 \tag{3}
\]
where
\[
 \frac{Q_E}{2\pi}
 =2\sum_{\substack{k>0\\ k\text{ even}}}
      \left[\tfrac12 k^2+(k^2-1)(-1)^{k/2}+1\right]|\widehat F_k|^2
 -\sum_{\substack{k\ge3\\k\text{ odd}}}
      \frac{|1+i k i^k|^2}{k^2-1}|\widehat G_k|^2. \tag{4}
\]
Indeed the round term has multiplier \(k^2-1\), integration by parts gives the forcing above, and Parseval handles the conjugate pairs. The coefficient for \(k=0\) is zero, and so is the one for even \(k=2\). The odd positive forcing weight simplifies to \((k-1)/(k+1)\) for \(k\equiv1\pmod4\) and \((k+1)/(k-1)\) for \(k\equiv3\pmod4\). Formula (3) would also be an equality to order \(o(\epsilon^2)\) by taking as test curves the optimized \(w\) in any \(E\), but only its lower bound is needed here.

## 2. Certified positivity implies both asserted conclusions

For (1), §3 proves \(Q_E/(2\pi)\ge11545971443192825/9919106711027712>1\) for all \(E\). Thus (3) gives the claimed strict counterexamples.

For equality without an inner product, take \(f_-=\operatorname{Re}(x+iy)^6\). In the horizontal plane \(F=\cos6\theta\); in (2) with \(w=0\) the quadratic coefficient has sign given by \(6^2/2+(6^2-1)(-1)^3+1=-16\). Thus for all sufficiently small nonzero \(\epsilon\), this particular centrally symmetric test curve has length \(<2\pi\), so its body's girth is below \(2\pi\). At the same \(\epsilon\), continuously interpolate the radial perturbations between \(f\) from (1) and \(f_-\). They all define analytic strongly convex unit spheres by the same curvature test uniformly over the compact interpolation parameter. The metric and hence the minimum antipodal distance depend continuously on the interpolation (the pulled-back tangent norms are uniformly multiplicatively close). Therefore a member has girth \(2\pi\).

No member of this interpolation is an ellipsoid. For an origin-centered ellipsoid the restriction of the reciprocal squared radial function to any great circle is a real trigonometric polynomial of degree at most two. If the radial function is itself a trigonometric polynomial on that circle, their product identity in \(\mathbb C[z,z^{-1}]\) makes both factors units; real positivity forces the radial function constant. Our radial functions restrict to trigonometric polynomials on every great circle, and are not constant on the sphere: the term \(f_-\) is antisymmetric under swapping \(x,y\), while (1) is symmetric under the swap and itself nonconstant. A constant on every great circle would be constant on the sphere. It follows that the intermediate equal-girth body is not Euclidean.

## 3. Exact certificate, with verification of its global domain

The computation certifies the polynomial \(Q_E/(2\pi)\), not a discrete sample of normals. In the Fourier parametrization let \(\alpha=(u_0-i v_0)/2\); the components of \(u(\theta)\) are \(\alpha_i e^{i\theta}+\bar\alpha_i e^{-i\theta}\). After squaring each Fourier coefficient in (4), all monomials have equal numbers of \(\alpha\) and \(\bar\alpha\) factors, as their total Fourier frequency is zero. Pair them into entries
\[
 \alpha_i\bar\alpha_j=\tfrac14(\delta_{ij}-n_i n_j+i\varepsilon_{ijk}n_k)
\]
with summation on \(k\) in the last summand, using right-handed orientation. The sign of the imaginary term is immaterial in (4). For \(F\) there are at most 12 such pairs; for \(G\) there are at most 11 and two extra linear factors in \(n\) from the directional derivatives. Thus (4) is a polynomial of degree at most 24 in \(n\) on the sphere. Our deformation is invariant under independent coordinate sign changes and permutations. The length reduction (2)–(4) respects those isometries; \(Q_E\) is therefore invariant under the whole group. Sign-average the polynomial in \(n\); it becomes a polynomial in \(a=n_1^2,b=n_2^2,c=n_3^2\) of degree \(\le12\). On \(a+b+c=1\) this is a bivariate polynomial of degree at most 12, determined by the triangular interpolation lattice in the script.

For the exact evaluation, write the unnormalized squared normal coordinates \(a,b,c\) as nonnegative integers, \(D=a+b+c\), \(S=a+b>0\), and put \(C=\cos\theta,T=\sin\theta\). Use the circle frame
\[
 u(\theta)=\tfrac1{\sqrt{a+b}}
 (-\sqrt b\, C-\sqrt{ac/D}\, T,\ \sqrt a\, C-\sqrt{bc/D}\, T,\ S/\sqrt D\, T).
\]
Multiplying its three squared coordinates by \(p=DS\) gives the polynomials \(X,Y,Z\) in the script in the ring \(\mathbb Z[r]\), \(r^2=abcD\). The normal products \(D\sqrt p\,n_i u_i(\theta)\) are \(-D r_1 C-a r_2 T,\ D r_1 C-b r_2 T,\ S r_2 T\) with \(r_1=\sqrt{ab},r_2=\sqrt{cD}\). Thus \(df_u(n)=2\sum_i n_i u_i\,\partial_{u_i^2}f\) has a numerator in the two-component ring basis used in the script; multiplication by \(r=r_1r_2\) interchanges the components with weights \(ab,cD\). The code's powers of \(C^2+T^2=1\) and \(p\) bring every term to a common homogeneous trig degree and denominator. The routine \(\mathrm{trig}(L,s,k)\) reads the coefficient in \((z^2+1)^{L-s}(z^2-1)^s\), using \(\cos=(z+z^{-1})/2,\ \sin=(z-z^{-1})/(2i)\); the real and imaginary parts use opposite parities of \(s\). This is an exact evaluation of (4).

Interpolate by forward differences in the Newton basis at \((a,b)=(\frac{i+1}{15},\frac{j+1}{15})\) for \(i+j\le12\). By the permutation invariance it suffices to test \(a\ge b\ge c\). The square parametrization
\[
 a=1-u+u(1/2-v/6),\qquad b=u(1/2-v/6),\qquad c=uv/3
 \quad(0\le u,v\le1)
\]
covers exactly this region: \(a-b=1-u\), \(b-c=u(1-v)/2\). Thus the substituted polynomial has bidegree at most \((12,12)\). Tensor Bernstein coefficients bound its range on the square because their nonnegative basis functions sum to one. Where necessary, the script splits at the midpoint, alternately in the two coordinates, with de Casteljau's exact averaging. The eight resulting leaves cover the entire square, and the least coefficient over them is the strictly positive rational stated above. These are all rational operations. The extra interpolation identities at fixed normals only check implementation, not global behavior.

### Standalone certificate (Python 3 standard library)

The identical script is also [available as a standalone file](schaffer-girth-bernstein-verifier.py). Run without optimization so assertions are enabled. Expected output: `8 dyadic leaves; depth 5; lower = 11545971443192825/9919106711027712`.

```python
from fractions import Fraction as R
from functools import lru_cache
from math import comb

# f = sum c*A^i*B^j, with A=x^2y^2+y^2z^2+z^2x^2, B=x^2y^2z^2.
mon = [(1,0,15),(0,1,1569),(2,0,99),(1,1,-9662),(3,0,103),(0,2,40306)]
l = 2*max(2*i+3*j for i,j,c in mon)
d = l+3
assert l == 12

@lru_cache(None)
def trig(L,s,k):
    # Coefficient without (-i)^s of 2^L cos(t)^(L-s) sin(t)^s.
    if (L+k)%2:
        return 0
    n=(L+k)//2
    return sum(comb(L-s,n-j)*comb(s,j)*(-1)**(s-j)
               for j in range(s+1) if 0<=n-j<=L-s)

def evaluate(a,b,c):
    D=a+b+c
    S=a+b
    p=D*S
    r2=a*b*c*D
    # Homogeneous trig polynomials: index = sin power, entries in Z[r], r^2=r2.
    one=[(1,0)]
    C2pS2=[(1,0),(0,0),(1,0)]
    X=[(b*D,0),(0,2),(a*c,0)]
    Y=[(a*D,0),(0,-2),(b*c,0)]
    Z=[(0,0),(0,0),(S*S,0)]
    def mul(U,V):
        W=[[0,0] for _ in range(len(U)+len(V)-1)]
        for i,(x,y) in enumerate(U):
            for j,(v,w) in enumerate(V):
                W[i+j][0]+=x*v+r2*y*w
                W[i+j][1]+=x*w+y*v
        return [tuple(w) for w in W]
    def add(U,V,s=1):
        assert len(U)==len(V)
        return [(x+s*v,y+s*w) for (x,y),(v,w) in zip(U,V)]
    def powers(U,n):
        out=[one]
        for _ in range(n): out.append(mul(out[-1],U))
        return out
    A=add(add(mul(X,Y),mul(Y,Z)),mul(Z,X))
    B=mul(mul(X,Y),Z)
    ap=powers(A,max(i for i,j,c in mon))
    bp=powers(B,max(j for i,j,c in mon))
    norm=powers(C2pS2,l//2)
    pF=[(0,0)]*(l+1)
    dF=[[(0,0)]*(l-1) for _ in range(3)]
    for i,j,k in mon:
        padding=l//2-2*i-3*j
        coeff=k*p**padding
        pF=add(pF,mul(mul(ap[i],bp[j]),norm[padding]),coeff)
        for u,(V,W) in enumerate(((Y,Z),(X,Z),(X,Y))):
            if i:
                U=mul(mul(ap[i-1],bp[j]),mul(add(V,W),norm[padding]))
                dF[u]=add(dF[u],U,i*coeff)
            if j:
                U=mul(mul(ap[i],bp[j-1]),mul(mul(V,W),norm[padding]))
                dF[u]=add(dF[u],U,j*coeff)
    # r1^2=ab, r2'=cD, r=r1*r2. Store numerator in basis r1,r2.
    pG=[[0,0] for _ in range(l)]
    for U,j0,j1 in zip(dF,(-D,D,0),(-a,-b,S)):
        for i,(x,y) in enumerate(U):
            pG[i][0]+=j0*x; pG[i][1]+=j0*y*a*b
            pG[i+1][1]+=j1*x; pG[i+1][0]+=j1*y*c*D
    total=R(0)
    for k in range(4,l+1,2):
        Freal=Fimag=0
        for s,(x,y) in enumerate(pF):
            v=trig(l,s,k)
            if s%2==0:
                assert y==0
                Freal+=(-1)**(s//2)*v*x
            else:
                assert x==0
                Fimag+=(-1)**((s+1)//2)*v*y
        weight=k*k+2*(k*k-1)*(-1)**(k//2)+2
        total+=R(weight*(Freal*Freal+r2*Fimag*Fimag),2**(2*l)*p**l)
    for k in range(3,l,2):
        Greal=Gimag=0
        for s,(x,y) in enumerate(pG):
            v=trig(l-1,s,k)
            if s%2==0:
                assert y==0
                Greal+=(-1)**(s//2)*v*x
            else:
                assert x==0
                Gimag+=(-1)**((s+1)//2)*v*y
        weight=R(k-1,k+1) if k%4==1 else R(k+1,k-1)
        total-=weight*R(4*(a*b*Greal*Greal+c*D*Gimag*Gimag),2**(2*l-2)*D*D*p**(l-1))
    return total

# By symmetry it suffices to certify a>=b>=c where now a,b,c are normalized.
# Substitute a=1-u+u(1/2-v/6), b=u(1/2-v/6), c=uv/3 on the whole square.
def poly_add(A,B,c=1):
    for w,x in B.items():
        A[w]=A.get(w,0)+c*x
    return A

def poly_mul(A,B):
    C={}
    for (i,j),x in A.items():
        for (r,s),y in B.items():
            w=(i+r,j+s)
            C[w]=C.get(w,0)+x*y
    return C

def binom_poly(X):
    rows=[{(0,0):R(1)}]
    for i in range(l):
        c=dict(X); c[0,0]=c.get((0,0),0)-i
        rows.append({w:x/(i+1) for w,x in poly_mul(c,rows[-1]).items()})
    return rows

def build_power():
    nodes={(i,j):evaluate(i+1,j+1,d-i-j-2)
           for i in range(l+1) for j in range(l+1-i)}
    A=binom_poly({(0,0):R(d-1),(1,0):R(-d,2),(1,1):R(-d,6)})
    B=binom_poly({(0,0):R(-1),(1,0):R(d,2),(1,1):R(-d,6)})
    P={}
    for i,j in nodes:
        z=sum((-1)**(i+j-s-t)*comb(i,s)*comb(j,t)*nodes[s,t]
              for s in range(i+1) for t in range(j+1))
        poly_add(P,poly_mul(A[i],B[j]),z)
    return P

def to_bernstein(P):
    T=[[R(comb(i,j),comb(l,j)) if j<=i else R(0)
        for j in range(l+1)] for i in range(l+1)]
    return [[sum(T[i][r]*T[j][s]*v for (r,s),v in P.items() if r<=i and s<=j)
             for j in range(l+1)] for i in range(l+1)]

def split_line(row):
    left=[row[0]]; right=[row[-1]]
    while len(row)>1:
        row=[(x+y)/2 for x,y in zip(row,row[1:])]
        left.append(row[0]); right.append(row[-1])
    return left,right[::-1]

def split(M,j):
    if j==0: M=list(zip(*M))
    left,right=zip(*(split_line(list(row)) for row in M))
    if j==0: return list(zip(*left)),list(zip(*right))
    return left,right

if __name__=="__main__":
    P=build_power()
    for a,b,c in ((9,4,2),(10,7,1),(20,7,6),(1,1,1),(4,2,2),(1,0,0),(1,1,0)):
        if a+b+c==0 or a+b==0: continue
        u=R(2*b+c,a+b+c); v=R(3*c,2*b+c) if 2*b+c else R(0)
        value=sum(w*u**i*v**j for (i,j),w in P.items())
        assert value==evaluate(a,b,c)
    pending=[(to_bernstein(P),0)]
    n=0; depth=0; lower=None
    while pending:
        M,k=pending.pop()
        v=min(min(row) for row in M)
        if v>0:
            n+=1; depth=max(depth,k); lower=v if lower is None else min(v,lower)
        else:
            assert k<22
            pending.extend((Q,k+1) for Q in split(M,k%2))
    assert (n,depth,lower)==(8,5,R(11545971443192825,9919106711027712))
    assert lower>1
    print('8 dyadic leaves; depth 5; lower =',lower)
```
