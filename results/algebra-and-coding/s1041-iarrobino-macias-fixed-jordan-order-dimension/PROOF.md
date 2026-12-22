# Exact order dimension of generic Jordan types at fixed symmetric decomposition

Fix \(e\ge3\) and a field \(k\) of characteristic \(p\), with \(p=0\) allowed. At fixed local Gorenstein \(H\) and fixed symmetric decomposition \(D\), order the geometric generic Jordan types by dominance. The maximum possible order dimension, over such \((H,D)\) of socle degree \(e\), is exactly
\[
           e-2+\mathbf1_{\{p>0,\ p\mid e(e-1)\}}. \tag{1}
\]
This holds both for geometric generic **linear** multiplication in fixed quotient coordinates and for geometric generic multiplication by an arbitrary element of the maximal ideal. In the exceptional characteristics one fixed \((H,D)\) contains an induced \([0,n]^{e-2}\times\{0,1\}\) for each \(n\ge1\). The Hilbert function may depend on the characteristic; witnesses for the two notions of genericity are chosen separately. Geometric genericity means independent coefficient indeterminates, not an assertion of a rational point over a finite field.

This is a fixed-stratum extremal companion to the [all-characteristic grid and sharp growth theorem](iarrobino-macias-fixed-decomposition-jordan-capacity-all-characteristics.md) for [Iarrobino–Macias Marques §3.4 Question 3.24(iv)](https://arxiv.org/pdf/2112.14664#page=41). It does not assert an order-dimension bound for the joint invariant with varying \(D\), nor concern generic types of irreducible whole strata in Question 3.24(v).

## 1. The top coordinate

Write \(R_q=\operatorname{rk}(w^q:A\to A)\) for the geometric generic ranks and \(l=e-2\). The companion explains why dominance is coordinatewise power-rank order, and proves an induced grid of dimension \(l\) in all characteristics. The last two ranks \((R_{e-1},R_e)\) lie in a single four-point chain
\[
              (0,0),\ (1,0),\ (2,0),\ (2,1).
\]
Indeed they are at most two and one by the contraction degrees; \(R_e=1\) entails a Jordan string of length \(e+1\), hence \(R_{e-1}=2\). This gives the upper bound \(l+1\) universally.

Suppose \(e(e-1)\) is invertible. If \(R_e=0\), differentiate the vector-valued polynomial identity \(w^e=0\) in two independent coefficient directions \(x_i,x_j\), with the \(x_i\) the quotient-coordinate generators. One obtains \(w^{e-2}x_i x_j=0\) for all \(i,j\), so \(w^{e-2}\) kills \(\mathfrak m^2\). Its inverse-system contraction therefore has degree at most one, giving \(R_l\le2\). The first derivative also gives \(w^{e-1}\mathfrak m=0\), so \(R_{e-1}\le1\). If \(R_{e-1}=0\), the first derivative of \(w^{e-1}=0\) similarly gives \(R_l\le1\), since \(e-1\) is invertible. Conversely a nonzero \(w^{e-1}\) gives \(R_l\ge2\) from a Jordan string of length at least \(e\); nonzero \(w^e\) gives \(R_l\ge3\). These identities work for either multiplier convention by differentiating in the linear-coordinate directions. Thus the last pair is determined monotonically by \(R_l\): it is respectively \((0,0),(1,0),(2,1)\) when \(R_l\le1,\ R_l=2,\ R_l\ge3\). It adds no order coordinate. This proves (1) outside the exceptional characteristics.

For the exceptional lower bound we construct two graded same-Hilbert-function switches of socle degree \(e\):
* a **low-top switch**, having \(R_e=0\) on both sides, the same \(R_{e-1}\), and a strictly positive difference \(d\) at power \(l\);
* a **top switch**, with \(R_e\) from zero to one and \(R_{e-1}\) nondecreasing.

All alternatives have \(R_l\ge2\). Possible lower differences will be canceled in §4. In the calculations below, the quadratic top of \(w^l\circ F\) depends only on the linear coefficients and its apolar length is the quadratic rank plus two. Thus the pivotal lower-rank computations apply unchanged to intrinsic generic multipliers.

## 2. Characteristics dividing \(e\)

Use the homogeneous divided-power forms
\[
 P_m=\sum_{j=0}^{m-1}X_j U^{[e-1-j]}V^{[j]} .
\]
Here \(m=3\) or \(4\) as specified below. At an interior cut \(i\), the no-\(x\) derivatives have independent successive first \(X\)-coordinates \(X_j\) for \(0\le j\le\min(i,m-1)\); the one-\(x\) derivatives span the pure binary outputs of \(V\)-degree \(0,\ldots,\min(e-i,m-1)\). Hence
\[
                H_i(P_m)=\min(m,i+1)+\min(m,e-i+1)
                  \quad(1\le i\le e-1).
\]
Adding \(U^{[e]}\) to \(P_m\) preserves all these ranks: it changes only the binary part of the no-\(x\) derivatives with an already independent \(X\)-part. This gives the top switch, because every top-power coefficient of \(P_m\) has a factor \(e\) (the unique \(X\) occurrence), whereas \(U^{[e]}\) contributes a nonzero pure coefficient. For both sides \(R_{e-1}=2\) by evaluating at \(u\). For \(P_m\), the quadratic top of \(w^l\circ P_m\) has mixed \(m\)-by-two block and zero \(X\)-by-\(X\) block. At \(w=u\) the mixed terms are \(X_0U+X_1V\); generically the quadratic rank is exactly four.

If \(p\) is odd, or \(p=2\) and \(4\mid e\), take \(m=3\). Compare \(P_3\) to the sum in disjoint variables of the ternary and binary forms
\[
     U^{[e-2]}V^{[2]}+U^{[e-1]}W,\qquad
     U^{[e-2]}V^{[2]} .
\]
The ternary form has interior Hilbert values three: at cut \(i\) the no-\(v,w\) derivative has its unique \(W\)-part, the once-\(v\) derivative has a \(V\)-part, and the once-\(w\) derivative supplies the pure \(U\) direction (the twice-\(v\) derivative adds no further direction). The binary box contributes two next to the endpoints and three at the intervening cuts. Thus the sum has the same Hilbert function as \(P_3\). Its top-power coefficients vanish since both \(e\) and \(\binom e2\) vanish; \(R_{e-1}=2\) by the ternary \(u\)-axis. The ternary quadratic top has rank three at \(u\), from \(V^{[2]}+UW\). In the binary part take multiplier \(u+v\): the quadratic determinant is \(\binom l2-l^2=-l(l+1)/2\) as an integer, nonzero mod odd \(p\mid e\); in characteristic two with \(4\mid e\) it is odd since \(l\equiv2\bmod4\). Thus the generic quadratic rank of the sum is five, a gain of one over \(P_3\).

If \(p=2\) and \(e\equiv2\bmod4\), then \(e\ge6\). Take \(m=4\), and compare \(P_4\) to the sum of three binary forms in disjoint variables: two copies of \(U^{[e-1]}V\) and one copy of
\[
                       U^{[e-3]}V^{[3]}+U^{[e-1]}V .
\]
The last has interior Hilbert function \(\min(4,i+1,e-i+1)\): for \(i\le e/2\) the \(0\) to \(\min(3,i)\) \(V\)-derivative columns have distinct leading \(V\)-degrees from the first monomial, where all are nonzero since \(e-3\ge\lfloor e/2\rfloor\); use symmetry for the other half. The first two forms add four at every interior cut. Since \(\max(i+1,e-i+1)\ge4\), the Hilbert function is that of \(P_4\). The top powers vanish (odd \(V\) exponent and even \(e\)), and \(R_{e-1}=2\) on a tangent \(u\)-axis. Here \(4\mid l\), so \(\binom l1,\binom l2,\binom l3\) vanish, and the \(V^3\) summand contributes nothing to the \(l\)-th contraction. Each of the three \(U^{[e-1]}V\) terms contributes a nonzero \(UV\) block generically. The quadratic rank is six, a gain of two over \(P_4\).

## 3. Characteristics dividing \(e-1\)

Put \(q=e-2=l\). Take the twelve-variable form
\[
 U^{[q]}Q(X_1,\ldots,X_8)+U^{[q-1]}YZW,\qquad
 Q=X_1X_2+X_3X_4+X_5X_6+X_7X_8 .
\]
Compare it to the sum of four disjoint three-variable arms \(U_i^{[q]}X_iY_i\), and orient from the split arms to the displayed form. Both have Hilbert function with endpoints one, adjacent entries twelve, and all intervening entries sixteen. For the displayed form, at \(2\le i\le q\), there is the single pure-\(u\) derivative column, eight independent once-\(x\) derivatives, one pure \(U\) direction supplied by a paired twice-\(x\) derivative, and three each of once- and twice-\((y,z,w)\) derivatives. The outputs in the last two groups are the three pairwise products and the three single letters, times appropriate \(U\)-powers. All these columns are independent by their residual monomials, and exhaust the span. At cut one there are exactly twelve independent first derivatives, with the opposite cut following by symmetry. A single three-variable arm contributes three adjacent to the endpoints and four at each intervening cut, by the exponent box. When \(e=3\) there are no intervening cuts.

Every coefficient of the scalar \(e\)-th contraction vanishes: the two kinds of terms carry coefficients \(e(e-1)\) or \(e(e-1)(e-2)\). The \((e-1)\)-th linear contraction vanishes as well by differentiation, since \(e\) is invertible and the contraction is a linear form with all first derivatives zero. With an arbitrary multiplier, the only possible nonlinear correction to the \((e-1)\)-th contraction uses one quadratic term with coefficient \(e-1=0\), so \(R_{e-1}=0\) in both conventions. For each of the four split arms, the quadratic top at power \(q\) has generic rank two: it contains \(X_iY_i\) at \(u_i\), and has the generic multiplier in its radical by the vanished \((e-1)\)-th contraction. Their sum has rank eight. In the displayed twelve-variable form, the residual \(X\)-block has rank eight and the residual \(Y,Z,W\)-block is a nonzero multiple of the corresponding contraction of \(YZW\) by a generic linear form, since \(q\ne0\) in \(k\). The latter block has rank three for odd \(p\) (its determinant is twice a nonzero product) and rank two for \(p=2\). The whole form has the multiplier in its radical, so its rank is eleven for odd \(p\). For \(p=2\) the whole matrix is alternating: all residual variables have exponent at most one, and any \(U^{[2]}\) term would have to contract at least two distinct residual variables and so has coefficient divisible by \(q(q-1)\). Thus its rank is even and at most ten, giving rank ten. The power-rank gain is consequently three or two, respectively.

For the top switch take one arm \(U^{[q]}XY\) versus \(U^{[q]}XY+U^{[e]}\). Adding the pure power preserves the Hilbert function: at \(1\le i\le q\) it changes only the pure-\(u\) derivative column that already has the unique \(XY\)-part, and for \(i>q\) any newly contributed direction is pure \(U\), already supplied by an \(xy\) derivative. The new form has nonzero generic top power. On the old side \(R_{e-1}=0\) by the preceding argument, on the new side it is two.

## 4. Turn the switches into an induced product

Fix the characteristic and one multiplier convention. The companion provides isolated unit switches at all powers \(j<l\), graded-constituent connected sums of socle degree \(j+2<e\), hence unaffected at power \(e\). Add the required signed copies of these switches to the low-top switch to cancel all its differences below \(l\). This leaves a switch of step \(d\) at \(l\), fixed \(R_{e-1}\), and \(R_e=0\) on both sides. In this application the companion's connected-sum power formula gives exact addition of differences at the lower powers: both states of the degree-\(e\) seed have rank at least two at every \(1\le j\le l\), and the corrective factors have fixed rank categories \(0,1,\ge2\) because their generic top powers are nonzero. The \((e-1)\)-th ranks were identical before and remain so after these additions.

Make an auxiliary binary switch by flipping \(d\) independent copies of the top switch all together. Its difference at power \(l\) is now a multiple of \(d\), by the same rank-category argument. Cancel that difference with signed copies of the isolated low-top switch, then cancel every remaining lower difference with the isolated unit switches. All corrective factors have \(R_e=0\), so the total \(e\)-th rank still goes from zero to one. The \((e-1)\)-th rank cannot decrease: the top seeds' ranks there do not decrease, and the corrective factors have identical ranks there, so the connected-sum formula is nondecreasing.

Finally use \(n\) copies of the step-\(d\) switch at \(l\), \(n\) isolated unit switches at every \(j<l\), and one binary top switch, in a single connected sum. The Hilbert function and symmetric decomposition are independent of every choice, since each graded seed pair has fixed Hilbert function and the sum's positive rank rectangles add. At lower powers the switch differences add because all rank categories are fixed. At the two highest powers only the binary top choice matters, and the \(e\)-th rank strictly distinguishes its two states. Thus the product order is exactly that of the claimed grid. The grid contains a Boolean order of dimension \(l+1\), proving equality in (1). When required, the Hilbert function is nonsymmetric: for \(e\ge4\) the smaller-socle constituents make \(H_1>H_{e-1}\), and for \(e=3\) a fixed quadratic connected summand makes the same strict inequality without masking the top switch or altering any of the order comparisons.
