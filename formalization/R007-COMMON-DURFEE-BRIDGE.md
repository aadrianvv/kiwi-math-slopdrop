# Two independent signed paths, one terminal bridge, one free area price

This is a finite reduction for the ordered-comparison part of R007, not a sharp asymptotic formula or a claim of priority. It works for every pair of Durfee sides, including unequal sides.

## 1. Only the common Durfee extent is needed

Let A and B be Young diagrams of the same size, with Durfee sides a and b. Write R_A(k) and C_A(k) for the areas in its first k rows and columns. For d=min(a,b),
\[
 A\succeq B\quad\Longleftrightarrow\quad
 R_A(k)\ge R_B(k),\ C_B(k)\ge C_A(k)\quad(1\le k\le d).
\]
Indeed, if a≤b this is the usual one-sided Durfee test: for k>a take j equal to the length of the (k+1)-st row of A, so j≤a. The identity R_A(k)+C_A(j)=|A|+kj and bound R_B(k)+C_B(j)≤|B|+kj give R_A(k)≥R_B(k). Global dominance implies the dual column inequalities by conjugation. If b<a, apply the same proof to B′ dominating A′, using duality and transposition invariance of the Durfee side. The prior max(a,b)-test is valid but unnecessarily exposes the shorter array to nonlinear continuation tests.

## 2. Split the common coordinates

By transposition and reversal if necessary put a=d+w and b=d. Conditional on these two sides in independent Boltzmann partitions at the same tilt 0<q<1, the four wing counts at each common index j≤d are independent geometric counts with tail ratio q^j (support starting at zero). Write X_A,X_B for the counts contributing to row prefixes and Y_A,Y_B for those contributing to column prefixes. Set
\[
  D=X_A-X_B,\quad E=Y_B-Y_A,\quad L=\min(X_A,X_B),\quad K=\min(Y_A,Y_B)
\]
coordinatewise. For the larger partition let x_i,y_i (1≤i≤w) be its residual wing counts at j=d+i. They are independent of all common coordinates. A pair G,G′ of geometric counts with tail ratio r splits as (G−G′,min(G,G′)) with
\[
 P(G-G'=t,\min(G,G')=l)=(1-r)^2r^{|t|+2l}
 =\frac{1-r}{1+r}r^{|t|}(1-r^2)r^{2l}.
\]
Thus D, E, L and K are four mutually independent **entire** arrays before imposing exact sizes; the last two have tilt q². This is independence of the *unconditioned* variables only.

Write H_D(k)=Σ_{j≤d} min(k,j)D_j and likewise for E. The actual row and reversed-column gaps, at every required k, are
\[
 F(k)=H_D(k)+k(w+\textstyle\sum_i x_i),\qquad
 G(k)=H_E(k)-k(w+\textstyle\sum_i y_i).
\]
In particular survival is precisely F(k),G(k)≥0 for every k≤d, on the equal-total-size event. It does not read L or K, even when w>0. Given the tails, the two pre-bridge paths are independent.

## 3. Exact endpoint relation and price

Put T=w²+Σ i(x_i+y_i), the size of the smaller Young diagram left after removing the first d rows and columns of A. Directly partitioning the two diagrams into their row/column unions gives
\[
  |A|-|B|=F(d)-G(d)+T.
\]
There are no cells outside the corresponding union in B. In geometric-array notation the common area reserve is J=Σ_{j≤d}j(L_j+K_j), and the area of B is
\[
  |B|=b_0(D,E)+J,\qquad
  b_0(D,E)=d^2+\sum_{j\le d}j\bigl((-D_j)^++E_j^+\bigr).
\]
This sign choice corresponds to checking A dominates B, not the reverse: X_B=L+(−D)^+ and Y_B=K+E^+. Therefore the exact conditional-on-sides Boltzmann weight of size n for both diagrams and ordered comparison is
\[
  \mathbf E\!\left[
    1_{\{F,G\ge0\text{ through }d\}}
    1_{\{G(d)-F(d)=T\}}
    p_{q^2,d}\bigl(n-b_0(D,E)\bigr)
  \right].
\]
Here p is the mass function of J (set it to zero at negative integers); the expectation is over the two independent signed arrays and the independent larger-side tails. This identity is exact before summing over sides or dividing by the two actual area probabilities. For w=0 the endpoint condition is exactly F(d)=G(d). Multiplying two *unconditioned* persistence probabilities would incorrectly discard both the endpoint match and the local area price.

Finally, since J is a sum of two independent weighted minimum rows, the largest atom of J is no larger than that of either row. The terminal geometric-block anti-concentration estimate at tilt q² consequently gives an O(M^(-3/2)) area price when d is comparable to M and q=exp(−1/M). That bound alone does not give the second, terminal-bridge price or the positive prefactor. The remaining analytic task is a local limit for the terminal heights under survival and the associated joint endpoint weight.
