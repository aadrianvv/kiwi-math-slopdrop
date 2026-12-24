# All type-two pure O-sequences are unimodal

Let \(a,b\in\mathbb Z_{\ge0}^r\) be distinct and satisfy \(|a|=|b|=e\). At each rank \(j\), count the distinct monomials of degree \(j\) dividing \(x^a\) or \(x^b\). These counts form a unimodal sequence, for every \(r,e\). This answers [Boij–Migliore–Miró-Roig–Nagel–Zanello, *On the shape of a pure O-sequence*, Question 9.2](https://arxiv.org/pdf/1003.3825#page=75) (2010 preprint, 2012 memoir) in full. There is no field restriction: this is a finite integer counting theorem.

**Prior scope.** The exact two-box inclusion-exclusion formula is their Proposition 7.2; their Corollary 6.8 handles codimension three and Corollary 7.6 handles small overlap in every codimension. [Boyle, *The Unimodality of Pure O-Sequences of Type Two in Four Variables*](https://digitalcommons.sacredheart.edu/math_fac/33/) establishes strict unimodality in codimension four. [The AlphaProof paper, *Log-Concavity of Hilbert Sequences* subsection](https://arxiv.org/html/2605.22763v1) proves log-concavity in codimension exactly three, not arbitrary codimension; [Zanello, Theorem 8](https://arxiv.org/pdf/2210.09447#page=10) exhibits non-log-concavity of type two in every codimension at least four. The present conclusion is unimodality, not log-concavity or a Lefschetz property. The mechanism is a monotone ratio for the lower-half first differences of nested box polynomials after shifting by the cap-sum difference.

## 1. Log-concavity of primitive box ranks

For \(v\in\mathbb Z_{\ge0}^r\) put \(P_v(z)=\prod_i(1+z+\cdots+z^{v_i})\) and \(D=|v|\). Let \(p_v(j)=[z^j]P_v(z)\), zero outside \(0,\ldots,D\). Define its primitive coefficients \(m_v(j)=p_v(j)-p_v(j-1)\) for \(0\le j\le\lfloor D/2\rfloor\), and zero otherwise. The claim is that \(m_v\) is nonnegative, log-concave, and strictly positive exactly on the integer interval
\[
 0\le j\le \min\{\lfloor D/2\rfloor,D-\max_i v_i\}. \tag{1}
\]
For an empty vector, use \(\max_i v_i=0\). Ordinary \(p_v\) are symmetric and log-concave, since uniform intervals are log-concave and convolution preserves log-concavity of nonnegative sequences of interval support. For completeness, the Toeplitz matrix \((f(i-j))_{i,j}\) for such a sequence has nonnegative \(2\times2\) minors: the balanced pair of indices has the same sum as the extreme pair, and lies between them. The Toeplitz matrix of a convolution is their product, and the \(2\times2\) Cauchy–Binet formula proves the assertion. All sums here are finite.

To prove the primitive claim, let \(U(z)=P_v(z)\) have degree \(D\), write \(u_j=p_v(j)\), \(m_j=m_v(j)\), and append a cap \(c\ge0\). For \(0\le t\le\lfloor(D+c)/2\rfloor\), symmetry of \(u\) gives the exact window identity
\[
 m_{(v,c)}(t)=u_t-u_{t-c-1}
      =\sum_{p=t-c}^{\min(t,D-t)}m_p. \tag{2}
\]
Indeed \(u_t=u_{\min(t,D-t)}\) and \(t-c-1<D/2\); the lower window endpoint does not exceed the upper one in this range. If \(\min(t,D-t)<0\) the terms vanish by zero extension. For the empty product \(m_0=1\) and all other entries vanish. Given (1) for \(v\), the interval in (2) meets its positive support precisely when \(t\le D\) and \(t\le c+\min(\lfloor D/2\rfloor,D-\max v_i)\). Intersecting with the allowed \(t\)-range and noting \(c+\lfloor D/2\rfloor\ge\lfloor(D+c)/2\rfloor\) gives (1) for \((v,c)\).

For log-concavity, (2) agrees with the ordinary convolution \(m*\mathbf1_{[0,c]}\) through \(t=\lceil D/2\rceil\) whenever this rank is allowed: for odd \(D\), the extra possible index there already has \(m=0\). At that last rank the next true window is contained in the next convolution window, so the inequality at the seam follows from log-concavity of the convolution. Beyond that seam the window loses one index at each end at every step. For a window \([L,R]\) of mass \(S>0\) and its inward shrink \([L+1,R-1]\) of mass \(S'>0\), its fractional losses satisfy
\[
 \frac{m_L}{S}\le \frac{m_{L+1}}{S'},\qquad
 \frac{m_R}{S}\le \frac{m_{R-1}}{S'}.
\]
To see the first, if \(m_L>0\) then \(m_{L+1}>0\) since \(S'>0\), and log-concavity gives \(m_{L+1+k}/m_{L+1}\le m_{L+k}/m_L\) for \(k\ge0\), with zeros extended. Sum over the old window and then discard the last two new terms. A zero old endpoint is immediate, and the other inequality reverses the sequence. Hence the retention ratio \(1-(m_L+m_R)/S\) is nonincreasing through the shrinking stage. If the shrink empties the support there are no subsequent positive terms. This proves log-concavity through the seam and all the way to the end of (1). Truncation to the specified first-half range and zero extension preserve it.

## 2. A translated monotone-ratio theorem for nested boxes

Let \(A\ge C\) coordinatewise, \(q=|A|-|C|\), and take the integer ranks \(q\le t\le\lfloor|A|/2\rfloor\) where \(m_C(t-q)>0\). Then
\[
 \frac{m_A(t)}{m_C(t-q)}\quad\text{is nonincreasing in }t. \tag{3}
\]
First change one cap from \(c\) to \(a=c+d\) with \(d>0\) and keep the other cap polynomial \(U\) of degree \(D\). Within the indicated range (2) applies to both boxes. The two primitive coefficients are respectively \(u_t-u_{t-a-1}\) and \(u_{t-d}-u_{t-a-1}\), with positive denominator. For \(t\le(D+d)/2\) the ratio is at least one, by symmetry and unimodality of \(u\). In (2) the two sums have common lower endpoint \(L=t-a\); the denominator ends at \(t-d\), the numerator at \(K(t)=\min(t,D-t)\ge t-d\). The excess-to-denominator ratio is nonincreasing on these ranks. Indeed, increasing \(t\) by one moves the entire denominator interval one index right; the extra interval \([t-d+1,K(t)]\) moves one right and may lose indices at its right end, since \(K(t+1)\le K(t)+1\). For every extra index \(p\) and denominator index \(k\), \(p>k\), so
\[
 m_{p+1}m_k\le m_p m_{k+1}
\]
by the log-concavity from §1, including zeros. Sum this inequality over both intervals, and dropping any extra right-end terms can only improve it.

For \(t\ge(D+d)/2\) the ratio is at most one. Since \(u_{t-d}>0\) when the denominator is positive, write the ratio as
\[
 1-\frac{1-u_t/u_{t-d}}{1-u_{t-a-1}/u_{t-d}}.
\]
The inner ratio \(u_t/u_{t-d}\) is nonincreasing and \(u_{t-a-1}/u_{t-d}\) is nondecreasing by the ordinary log-concavity of \(u\), using positive denominators and zero extension. Thus the fraction subtracted from one is nondecreasing in this range; its numerator is nonnegative and its denominator positive. The seam between the two ranges is covered by the comparison to one. This proves (3) for one change.

For many changes, take a chain \(C=v_0\le v_1\le\cdots\le v_s=A\) adding one coordinate at a time, and put \(q_i=|v_i|-|C|\), \(t_i=t-q+q_i\). Then \(0\le t_i\le\lfloor|v_i|/2\rfloor\), because \(t\ge q\), \(t\le |A|/2\), and \(q_i\le q\). If the final numerator is positive, every intermediate denominator is positive: by (1), a zero at \(t_i\) could only mean \(t_i>|v_i|-\max v_i\); this persists in later steps as degree and rank increase equally and the maximum cap cannot shrink. On this positive interval the ratio is the product of the one-change ratios, each nonnegative and nonincreasing as \(t\) grows. If the final numerator vanishes, (1) gives zero at all subsequent permitted ranks. The original denominator support is an interval from (1), completing (3).

## 3. Application to the equal-degree union

Write \(C=a\wedge b\), \(s=|C|\), and \(q=e-s>0\). The Hilbert polynomial by inclusion-exclusion is \(H=P_a+P_b-P_C\). Its reverse polynomial is
\[
 z^e H(z^{-1})=P_a+P_b-z^qP_C
\]
by symmetry. In the first half of the reverse sequence, \(0\le t\le\lfloor e/2\rfloor\), the first difference is \(m_a(t)+m_b(t)-m_C(t-q)\). For \(t<q\) it is nonnegative. On the interval where \(m_C(t-q)>0\), its sign is that of
\[
 \frac{m_a(t)}{m_C(t-q)}+\frac{m_b(t)}{m_C(t-q)}-1,
\]
a nonincreasing function of \(t\) by (3). If \(t\ge q\) and \(m_C(t-q)=0\), then \(0\le t-q\le s/2\), so (1) forces \(t-q>s-\max C_i\). Both \(\max a_i\) and \(\max b_i\) are at least \(\max C_i\); thus \(t>e-\max a_i,e-\max b_i\) and both positive terms also vanish by (1). This proves the single sign change for the first half of the reverse sequence.

The remaining reverse differences are nonpositive, as may also be seen without invoking a general theorem on pure O-sequences. In the forward sequence \(H\), for \(j\le s/2\) the unshifted first difference of a box cannot decrease when a cap is enlarged, since the one-cap difference of those first differences is \(u_{j-c-1}-u_{j-c-d-1}\ge0\). These arguments are on the initial nondecreasing part of \(u\) (or below zero), as \(j\le (D+c)/2\). Iterate to see that either larger box contributes at least \(m_C(j)\). For \(s/2<j\le\lceil e/2\rceil\), the \(C\)-box does not increase, and the two \(e\)-boxes do not decrease, including the equal central pair when \(e\) is odd. Hence \(H\) is nondecreasing through \(\lceil e/2\rceil\). Together the two halves give unimodality, including either parity of \(e\).
