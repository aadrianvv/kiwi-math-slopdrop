# Regular even circumscribed polygons are not diameter-minimal

Research draft, 18 December 2026. Scope: the disk conjecture for all even $n$, and a strict improvement of Lassak's universal bound for even $n\geq6$. No formula for the optimal diameter ratio is asserted.

For a planar convex body $C$, put
\[
 \delta_n(C)=\inf\{\operatorname{diam}P/\operatorname{diam}C:
       C\subset P,\ P\text{ is a convex polygon with at most }n\text{ sides}\},
 \qquad \Delta_n=\sup_C\delta_n(C).
\]
[Lassak, *Approximation of convex bodies by inscribed and circumscribed polytopes*, Colloq. Math. 149 (2017), 21–32, printed p. 25](https://www.impan.pl/shop/en/publication/transaction/download/product/92128#page=5), immediately after Corollary 1.10, asks whether a regular circumscribed even $n$-gon minimizes the diameter for the disk. Corollary 1.10 also gives $\Delta_n\leq\sec(\pi/n)$ for even $n$. The broader problem of finding the optimal universal factor appears in [Brass–Moser–Pach, *Research Problems in Discrete Geometry* (2005), p. 452](https://nzdr.ru/data/media/biblio/kolxoz/M/MD/Brass%20P.%2C%20Moser%20W.%2C%20Pach%20J.%20Research%20problems%20in%20discrete%20geometry%20%28Springer%2C%202005%29%28ISBN%200387238158%29%28O%29%28513s%29_MD_.pdf#page=465). The customary maximum-area and maximum-perimeter problems for diameter-one polygons optimize different functionals; here the controlled quantity is the diameter of a polygon containing a specified body.

**Theorem.** For every even $n\geq 6$, the regular circumscribed $n$-gon about a disk is not even a local diameter minimizer among tangential $n$-gons. More generally,
\[
                           \Delta_n<\sec(\pi/n).
\]
For $n=4$ the original regular-polygon assertion is true and $\Delta_4=\sqrt{2}$.

## 1. A second-order improvement for the disk

Let $n=2k\geq 6$, $\alpha=\pi/n$, $\Delta=2\alpha$, $R=\sec\alpha$ and $t=\tan\alpha$. Write $u(\theta)=(\cos\theta,\sin\theta)$. Starting with $\theta_0=0$, take the successive outward normal gaps
\[
 \delta_i=\theta_{i+1}-\theta_i=\Delta+\varepsilon a_i+\varepsilon^2 c_i,\qquad
 a_i=\cos(i\Delta),
\]
where $c_{i+k}=c_i$, the $c_i$ sum to zero, and their values will be fixed below. The $a_i$ sum to zero, so the perturbed normal list closes. All gaps are positive and smaller than $\pi$ for small $\varepsilon$.

The intersection of the consecutive unit-disk tangents is the vertex
\[
 x_i=R_i u(\psi_i),\qquad
 R_i=\sec(\delta_i/2),\quad \psi_i=\theta_i+\delta_i/2.
\]
Indeed, the circular angular distance from $\psi_i$ to every other normal is strictly greater than $\delta_i/2$, so this point satisfies all other constraints strictly. Conversely the tangent at each listed normal gives a side, since its point of tangency strictly satisfies all other constraints. At $\varepsilon=0$ the unique pairs of vertices at diameter $2R$ are the indexed opposite pairs $i,i+k$. Every other pair retains a strict gap from $2R$ for small $\varepsilon$.

Since $a_{i+k}=-a_i$,
\[
 \psi_{i+k}-\psi_i=\pi+\varepsilon b_i+O(\varepsilon^2),\qquad
 b_i=\sum_{j=i}^{i+k-1}a_j-a_i=-\cot\alpha\sin(i\Delta).
\]
For the last equality, the corresponding complex sum is $2e^{\mathrm{i}i\Delta}/(1-e^{\mathrm{i}\Delta})=e^{\mathrm{i}i\Delta}(1+\mathrm{i}\cot\alpha)$. Taylor expansion gives
\[
 R_i=R+\frac{Rt}{2}(\varepsilon a_i+\varepsilon^2c_i)
              +\frac{R(1+2t^2)}{8}\varepsilon^2 a_i^2+O(\varepsilon^3).
\]
The squared opposite distance is $(R_i+R_{i+k})^2-R_iR_{i+k}\varepsilon^2b_i^2+O(\varepsilon^3)$. Hence
\[
 |x_{i+k}-x_i|
       =2R+\varepsilon^2\left[\frac{Rt}{2}(c_i+c_{i+k})+C_i\right]+O(\varepsilon^3),
 \qquad C_i=\frac{R}{4}\big[(1+2t^2)a_i^2-b_i^2\big].
\]
Here $C_{i+k}=C_i$. The mean over the $k$ opposite pairs is
\[
 \bar C=\frac{R}{8}\big(1+2t^2-t^{-2}\big)<0.
\]
Indeed, the squared sine and cosine averages are $1/2$, and $t^2\leq 1/3<1/2$, the positive root of $2(t^2)^2+t^2-1=0$. Set $c_i=(\bar C-C_i)/(Rt)$, which is $k$-periodic and sums to zero. This makes every opposite coefficient equal to $\bar C$. For small nonzero $\varepsilon$, all vertex distances are strictly smaller than $2R$; the diameter of the polygon is a maximum of its vertex distances.

## 2. A first-order improvement for every noncircular body of constant width

Let $W$ have constant width $2$ and support function $h(\theta)=1+f(\theta)$, so $f(\theta+\pi)=-f(\theta)$. It is strictly convex: if two distinct points were on one support line, then each would be at distance at least $2$ from any point on the opposite support line, with equality only when their tangential coordinates equal that of the opposite point. This is impossible, since width $2$ gives diameter $2$. Uniqueness of support points implies $h\in C^1$: the support points vary continuously by compactness, and the two supporting-point bounds for difference quotients give derivative $h'(\theta)=Ju(\theta)\cdot x(\theta)$, where $J$ is counterclockwise rotation by $\pi/2$ and $x(\theta)$ is the unique support point.

Use regular normals $\theta_i=\theta_*+i\Delta$, with $u_i=u(\theta_i)$, $v_i=Ju_i$, and $e_i=u(\theta_i+\alpha)$. Let $P_0$ be the intersection of the corresponding supporting halfplanes of $W$. Since both opposite planes are present, $P_0-P_0$ is contained in $Q=\{z:u_i\cdot z\leq2,\ 0\leq i<n\}$. This is the regular $n$-gon with vertex set $\{2R e_i\}$. Consequently $w_{P_0}(e)<2R$ for every unit $e$ other than the $e_i$.

Define $q_i$ by $u_i\cdot q_i=f(\theta_i)$ and $u_{i+1}\cdot q_i=f(\theta_{i+1})$. The formal intersection points of the consecutive lines for $(i,i+1)$ and $(i+k,i+k+1)$ are respectively $x_i^+=q_i+Re_i$ and $x_i^-=q_i-Re_i$; $q_{i+k}=q_i$. These points need not themselves lie in $P_0$ or its perturbations.

Perturb the normals to $\theta_i+\varepsilon\omega_i$, and let $x_i^\pm(\varepsilon)$ be the corresponding formal points. Put
\[
 A_{ij}=f'(\theta_j)-v_j\cdot q_i\quad(j=i,i+1),\qquad
 s_i=\omega_i+\omega_{i+k},\qquad d_i=\omega_i-\omega_{i+k}.
\]
Thus $s_i$ is $k$-periodic and $d_i$ is $k$-antiperiodic; their first $k$ values can be chosen independently. Differentiating the support-line equations at the plus point gives coefficients $A_{ii}-R\sin\alpha$ and $A_{i,i+1}+R\sin\alpha$, each multiplied by the corresponding $\omega$. At the minus point, writing the equations with their actual opposite normals, the coefficients are $-A_{ii}-R\sin\alpha$ and $-A_{i,i+1}+R\sin\alpha$. Using $2\cos\alpha\,e_i=u_i+u_{i+1}$, the derivative of $D_i(\varepsilon)=|x_i^+(\varepsilon)-x_i^-(\varepsilon)|$ is therefore
\[
 2\cos\alpha\,D_i'(0)
    =A_{ii}d_i+A_{i,i+1}d_{i+1}
                     +R\sin\alpha(s_{i+1}-s_i).
\]
In the sum over $0\leq i<k$, the $s$-terms telescope, and the coefficient of $d_i$ is
\[
 L(\theta_i)=A_{i-1,i}+A_{ii}
      =2f'(\theta_i)-\frac{f(\theta_i+\Delta)-f(\theta_i-\Delta)}{\sin\Delta}.
\]
The identity follows by expressing $v_i\cdot q_i$ and $v_i\cdot q_{i-1}$ using the neighboring normal equations. At the cyclic seam both $A$ and $d$ change sign when their indices shift by $k$, so the same coefficient formula holds.

The Fourier multiplier for $L$ is $2\mathrm{i}[\ell-\sin(\ell\Delta)/\sin\Delta]$ at frequency $\ell$. It vanishes only at $0,1,-1$: for positive integer $\ell\geq2$, the ratio of sines is a sum of $\ell$ unit complex numbers with phases in an arithmetic progression of step $2\Delta$, and at least two phases are distinct since $0<\Delta<\pi$. The strict triangle inequality gives absolute value less than $\ell$; negative frequencies follow by oddness of the sine. Because $f$ is antipodally odd, $L\equiv0$ would make $f$ a first harmonic, which translates the disk. Choose a rotation $\theta_*$ with $L(\theta_*)\ne0$ for the noncircular body, and set $d_0=-L(\theta_*)$, $d_i=0$ for $1\leq i<k$. The mean of the $D_i'(0)$ is then strictly negative. Choose the successive differences $s_{i+1}-s_i$ to make all $D_i'(0)$ equal to that mean. The prescribed differences sum to zero by construction, so a $k$-periodic $s$ exists. Thus $D_i(\varepsilon)<2R$ for every opposite pair at all sufficiently small positive $\varepsilon$.

To pass from these formal distances to the actual polygon $P_\varepsilon$, use small fixed neighborhoods of the directions $e_i$. For $e$ close enough to $e_i$ and $\varepsilon$ small, $e$ is a positive linear combination of the two perturbed consecutive normals near $u_i,u_{i+1}$, and $-e$ is a positive linear combination of the two near $u_{i+k},u_{i+k+1}$. Applying the corresponding inequalities gives
\[
 h_{P_\varepsilon}(e)\leq e\cdot x_i^+(\varepsilon),\qquad
 h_{P_\varepsilon}(-e)\leq -e\cdot x_i^-(\varepsilon).
\]
These upper bounds do not require either formal point to be feasible. Their sum is at most $D_i(\varepsilon)<2R$; the same holds near $-e_i$ by evenness of width. Away from these neighborhoods, $w_{P_0}<2R$ with a uniform gap. The perturbed polygons converge in Hausdorff distance to $P_0$: they are uniformly bounded by the angular covering of the normals; every outer limit satisfies the limiting inequalities; and shrinking $P_0$ by any fixed positive fraction about an interior point of $W$ gives uniform strict inequalities and thus an inner approximation that persists for small $\varepsilon$. Widths therefore converge uniformly. The maximum of the perturbed widths is strictly below $2R$.

## 3. Uniformity over bodies; the four-side boundary

Every diameter-$2$ planar convex body is contained in a constant-width-$2$ body. Here one uses planar diameter completion (the diameter-complete set theorem of [Meissner, 1911](https://ngzh.ch/wp-content/uploads/2024/07/56_5.pdf), also used in Lassak's proof of Theorem 1.8): a maximal compact diameter-$2$ extension is complete, and a complete planar Euclidean body is of constant width. Existence of the maximal extension follows, for example, by taking closures of unions of chains, all in a fixed radius-$2$ ball about any fixed point of the original body.

The family of constant-width-$2$ bodies containing the origin is compact in Hausdorff distance: it is confined to $2B$, and the width condition is closed and prevents a lower-dimensional limit. By Sections 1–2 every member $W$ has a containing polygon with at most $n$ sides and diameter strictly smaller than $2R$. Enlarge this polygon a sufficiently small amount about one interior point so that it still has diameter strictly smaller than $2R$ and contains $W$ in its interior. The enlarged polygon contains every member of a small Hausdorff neighborhood of $W$. A finite subcover gives a uniform bound strictly below $2R$. Rescaling the diameter completion of an arbitrary $C$ proves $\Delta_n<R$.

Finally, any polygon of at most four sides containing the unit disk has area at least $4$. Move its sides inward until tangent. For a bounded tangential $m$-gon of inradius $1$ the area is $\sum_{i=1}^m\tan(\delta_i/2)$, at least $m\tan(\pi/m)$ by Jensen, and this is at least $4$ for $m=3,4$. A quadrilateral of diameter $D$ has area at most $D^2/2$ by its diagonal area formula, and the same bound holds for a triangle by adding a point on one edge as the fourth vertex. Thus $D\geq 2\sqrt{2}$ for the disk, as attained by the square. For any diameter-$2$ body, the rectangle formed by supports in two orthogonal directions has side lengths at most $2$, hence diameter at most $2\sqrt{2}$. This confirms $\Delta_4=\sqrt{2}$ without extending the strict result to the endpoint.
