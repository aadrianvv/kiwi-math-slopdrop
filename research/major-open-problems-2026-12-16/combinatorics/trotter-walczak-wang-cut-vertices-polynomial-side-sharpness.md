# Small sharp examples for the dimension bound by cover-graph blocks

**Research draft, 19 December 2026.** [Trotter–Walczak–Wang, *Dimension and cut vertices: an application of Ramsey theory*, §§5–6](https://arxiv.org/pdf/1505.08162#page=8) prove that posets whose cover-graph blocks have dimension at most \(d\) have dimension at most \(d+2\). For \(d\ge2\) their sharpness construction attaches one diamond at each point of a \(d\)-chain grid, but requires a huge side length from the Product Ramsey Theorem. They explicitly ask for sharpness examples of modest size; [Trotter's later survey, §5.4.1](https://trotter.math.gatech.edu/papers/149-Dimension_and_chromatic_number.pdf#page=18) asks for explicit constructions, preferably irreducibles.

For every \(d\ge2\), the same diamond-attachment construction already gives a poset of dimension \(d+2\) on
\[
                        4(4d^2+7)^d
\]
points. We give a direct counting proof, with polynomial grid side length and no Ramsey theorem. This does not claim optimal size, polynomial total size, or that the displayed construction is irreducible. The block upper bound and the construction itself are prior. A targeted search did not locate the quantitative construction or a comparable elementary proof.

## 1. The poset and a palette of threshold reversals

Put \(m=2d^2+1\), \(N=2(m+2)+1=4d^2+7\), and \(W=\{0,\ldots,N-1\}^d\), ordered coordinatewise. At each \(w\in W\) attach a diamond with \(x_w<w<z_w\) and \(x_w<y_w<z_w\), with \(w,y_w\) incomparable. Its block meets the original cover graph only at \(w\). The original grid has dimension \(d\); the attached blocks have dimension two. Every \(y_w\) compares only with \(x_w,z_w\), and
\[
                  x_a<z_b\quad\Longleftrightarrow\quad a\le b .
\]
These assertions follow immediately from the diamond's only access to the rest of the poset via \(w\); in particular its lower and upper points are minimal and maximal in the whole poset. Write \(\bot,\top\) for the bottom and top vectors of the grid.

Suppose there is a realizer of size at most \(d+1\), padded to \(d+1\) if necessary. A **request** \(u\to v\) asks for \(u<v\) in one of the proposed orders, when the two copies are incomparable in the poset. Two such requests \(u\to v\), \(u'\to v'\) conflict if \(v\le u'\) and \(v'\le u\) in the poset, with equality allowed; a single order cannot fulfill both. Assign each request being considered one witnessing order as its color.

For each coordinate \(i\) and threshold \(s=0,\ldots,N-2\), let \(a_{i,s}\) be zero except for coordinate \(i=s+1\), and \(b_{i,s}\) be the all-maximum vector except for coordinate \(i=s\). The threshold request is \(z_{b_{i,s}}\to x_{a_{i,s}}\). Requests of different coordinates conflict for all choices of their thresholds. The coordinate palettes are therefore pairwise disjoint, and each has at most two colors, since all \(d\) palettes are nonempty. For each \(i\), choose \(m+2\) thresholds
\[
                s_{i,0}<s_{i,1}<\cdots<s_{i,m+1}
\]
colored alike (there are \(N-1=2(m+2)\) thresholds). Denote their colors by \(c_i\), all distinct, and the remaining order label by \(\gamma\). We do not require \(\gamma\) to be unused by threshold requests outside the selected sets.

## 2. Interior requests and opposite diagonal directions

Work with the marked interior grid \(w=(s_{1,r_1},\ldots,s_{d,r_d})\) for \(r\in[1,m]^d\). For indices in the **extended** range \(\{0,\ldots,m+1\}^d\), we use the same conversion from indices to actual grid points. Let \(D_i\) be the integer vector with all coordinates \(+1\) except coordinate \(i=-1\). Whenever the indicated indices are available, write
\[
              a_i(w,t)=\text{point at index }r-tD_i,\qquad
              b_i(w,t)=\text{point at index }r+tD_i\quad(t\ge1)
\]
and consider the requests
\[
  U_i(w,t): z_w\to x_{a_i(w,t)}, \qquad
  L_i(w,t): z_{b_i(w,t)}\to x_w.
\]
Both are incomparable-pair requests since the comparison of the corresponding vectors fails in coordinate \(i\). For \(j\ne i\), \(U_i\) conflicts with the selected threshold request at \(s_{j,r_j-1}\): one has \(a_i(w,t)\le b_{j,s_{j,r_j-1}}\) and \(a_{j,s_{j,r_j-1}}\le w\). Similarly \(L_i\) conflicts with the selected threshold request at \(s_{j,r_j}\): one has \(w\le b_{j,s_{j,r_j}}\) and \(a_{j,s_{j,r_j}}\le b_i(w,t)\). Thus both \(U_i,L_i\) can use only the colors \(c_i,\gamma\).

At each interior \(w\) define the two requests
\[
                  R^+(w): z_{\top}\to y_w,\qquad
                  R^-(w): y_w\to x_{\bot}.
\]
They exist because \(w\ne\bot,\top\), and they conflict. The request \(R^+(w)\) conflicts with every \(U_i(w,t)\), and \(R^-(w)\) conflicts with every \(L_i(w,t)\). For \(i\ne j\), \(U_i(w,1)\) conflicts with \(L_j(w,1)\): the two index vectors give \(a_i(w,1)\le b_j(w,1)\), and \(x_w<z_w\). Both unit-step points exist in the extended grid.

Exactly one of \(R^+(w),R^-(w)\) is colored \(\gamma\). Otherwise they have two distinct old colors, say \(R^+\) has \(c_i\), \(R^-\) has \(c_j\). This forces both \(U_i(w,1)\) and \(L_j(w,1)\) to have color \(\gamma\), although they conflict. Color \(w\) plus or minus according to which request uses \(\gamma\).

At a plus point, \(R^-(w)\) has some color \(c_i\), so every \(L_i(w,t)\) is forced to color \(\gamma\). If its endpoint \(v=b_i(w,t)\) remains in the interior grid, \(L_i(w,t)\) conflicts with \(R^+(v)\) because \(x_w<z_{\top}\) and \(y_v<z_v\). Thus **no plus point lies farther along direction \(D_i\)** from this point. Dually, at a minus point \(R^+(w)\) has some color \(c_i\), forcing every \(U_i(w,t)\) to color \(\gamma\). It conflicts with \(R^-(v)\) at each interior endpoint \(v=a_i(w,t)\), because \(x_{\bot}<z_w\) and \(x_v<y_v\). Thus no minus point lies farther in direction \(-D_i\) from this point.

## 3. Count the endpoints

For each of the \(d\) directions \(D_i\), the grid \([1,m]^d\) meets at most \(d m^{d-1}\) distinct lattice lines parallel to it: the first grid point on each directed line is on one of the \(d\) entrance faces. Each such line has at most one last plus point, so all plus points together number at most \(d^2m^{d-1}\). Counting last minus points in the opposite directions gives the same bound for minus. This contradicts
\[
                    m^d>2d^2m^{d-1}.
\]
Therefore the poset needs at least \(d+2\) orders, and the cited block bound gives equality.
