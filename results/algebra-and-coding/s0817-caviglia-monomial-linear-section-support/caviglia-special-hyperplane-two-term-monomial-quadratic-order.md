# Quadratic-order regularity under a two-term section of a monomial ideal

**Theorem.** Let \(I\) be a proper monomial ideal in a polynomial ring \(S\) over any field, let \(r=\operatorname{reg}(S/I)\), and let \(L\) be a nonzero linear form supported on two variables. If \(D\) is the maximum total exponent in those two variables among the minimal generators of \(I\), taking \(D=0\) for \(I=0\), then
\[
             \operatorname{reg}(S/(I,L))\le r+(r+1)D
                         \le r^2+3r+1.                                \tag{1}
\]
Conversely for every \(r\ge1\) there is such an \(I,L\) with
\[
             \operatorname{reg}(S/I)=r,\qquad
             \operatorname{reg}(S/(I,L))
                           =\left\lfloor\frac{(r+2)^2}{4}\right\rfloor-1 .
\tag{2}
\]
Thus quadratic growth in \(r\) is optimal, without a claim about the sharp leading constant. A one-term section does not increase regularity.

This is the arbitrary-monomial **two-term** scope, distinct from the exact squarefree support and sharper squarefree-quadratic support bounds in the same project. The general negative answer to Caviglia's Problem 3.7 in the [Peeva–Stillman problem list, p.4](https://pi.math.cornell.edu/~irena/papers/finiteRes.pdf#page=4) is due to [Nguyen, Remark 7.9](https://arxiv.org/pdf/1311.2572#page=22) using nonmonomial ideals, and is not new here. Targeted searches for same two-variable monomial specialization and its quadratic order did not locate a direct prior. Regularity in (1)–(2) is that of quotients throughout.

## 1. Slicing and merging

Write \(S=T[x,y]\); scaling variables diagonally reduces to \(L=x-y\) without changing \(I\) as a monomial ideal. For \(a,b\ge0\), put \(J_{a,b}=(I:x^a y^b)\cap T\). The \((a,b)\) slice in the two distinguished degrees of \(S/I\), with the other multidegrees unchanged, is \(T/J_{a,b}\). Applying this exact slice functor to a minimal multigraded \(S\)-resolution of \(S/I\) gives a free \(T\)-resolution: a summand \(S(-\gamma)\) becomes \(T(-\gamma_T)\) if \(\gamma_x\le a,\gamma_y\le b\), and zero otherwise. The discarded coordinates of \(\gamma\) are nonnegative, so
\[
                            \operatorname{reg}_T(T/J_{a,b})\le r.       \tag{3}
\]
The same argument with a single coordinate of degree zero gives the one-term assertion.

Identify both variables with \(z\). In \(z\)-degree \(d\), the section quotient is \( (T/J_d)z^d\), where
\[
                            J_d=\sum_{a+b=d}J_{a,b}.
\]
Indeed a monomial generator of \(I\) with two-coordinate exponents \((i,j)\) contributes to that slice exactly when \(i+j\le d\), equivalently when \((i,j)\le(a,b)\) for some \(a+b=d\). From \(d=D\) onwards the coefficient ideal is constant.

For monomial ideals in \(T\), the multidegreewise tensor over \(k\) of their quotient modules is their quotient by the **sum**: a monomial's common component survives precisely when it survives in every factor. The degreewise tensor of multigraded free resolutions resolves it by Künneth over \(k\) in each degree. On free shifts the resulting shift is the componentwise maximum, whose total degree is at most the sum of the total degrees of the shifts. Consequently regularities are subadditive under this tensor, and (3) gives \(\operatorname{reg}_T(T/J_d)\le(d+1)r\).

The section quotient has a finite filtration by \(z\)-degree tails up to degree \(D\). The final tail is \((T/J_D)[z] (-D)\) because the coefficient ideals stabilize there. The successive lower pieces are \((T/J_d)(-d)\) killed by \(z\), with the same regularity as the associated \(T\)-modules plus the shift (tensor the minimal \(T\)-resolution with the two-term \(z\)-Koszul resolution). A middle term of an exact sequence has regularity at most the maximum of the two ends. Applying this through the filtration gives
\[
            \operatorname{reg}(S/(I,L))
                     \le\max_{0\le d\le D}\bigl[d+(d+1)r\bigr]
                     =r+(r+1)D .
\]
Finally \(D\le r+1\) follows already from the generator shifts of \(S/I\).

## 2. Extremal order from a truncated selector layer

Fix integers \(d\ge1,t\ge1\) and choose \(d+1\) degree-\(t\) monomials \(f_0,\ldots,f_d\) in disjoint groups of variables of \(T\), for example powers of distinct variables. In \(S=T[x,y]\) put
\[
        I=(x,y)^{d+1}
                   + (x^i y^{d-i}f_i:0\le i\le d),\qquad L=x-y.
\]
As a graded \(T\)-module, \(S/I\) is free in the layers of \(x,y\)-degree below \(d\) (with their degree shifts), and its degree-\(d\) layer is the direct sum of \(T/(f_i)(-d)\). Thus its regularity over \(T\) is \(d+t-1\). This equals its regularity over \(S\): \(x,y\) are nilpotent on the quotient, so every Čech localization involving either of them vanishes, and the Čech complexes for the two irrelevant ideals agree.

After identification the quotient is \(T[z]/(z^{d+1},z^d f_0,\ldots,z^d f_d)\). Now there is just one free copy in each layer below \(d\) and the top layer is \(T/(f_0,\ldots,f_d)(-d)\). The \(f_i\) form a complete intersection, so the top shifted regularity is \(d+(d+1)(t-1)=(d+1)t-1\), again identical to the ambient regularity by the same nilpotence check. Choose \(d+t=r+1\) and \(d+1=\lceil(r+2)/2\rceil\), which is at least two for \(r\ge1\). This gives (2).