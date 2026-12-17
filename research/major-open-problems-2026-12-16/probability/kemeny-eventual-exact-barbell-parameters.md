# Exact parameters of the eventual Kemeny maximizer

As a companion to [eventual exact barbell shape](kemeny-eventual-exact-barbell.md), for all sufficiently large \(n\) the maximizing graph is unique up to isomorphism: it consists of cliques of the same order
\[
 a=b=\left\lfloor \frac{n+1}{3}\right\rfloor
\]
joined by a path of \(\ell=n-2a+1\) edges, with no extras. This selects the exact sizes inside the class identified by the shape theorem; it does not determine the least \(n\) for which the conclusion holds. Faught–Kempton–Knudson, [§3.1, Theorem 3.4 and Corollary 3.6](https://arxiv.org/pdf/2108.01061#page=8), give an exact equivalent formula for the family and state the optimal parameters when \(3\mid n\). The short proof below handles all residue classes for sufficiently large \(n\).

## Exact resistance formula

Let \(I=\ell-1=n-a-b\) be the number of internal path vertices, and let \(w_j=j^2-j+1\), \(D_j=2(j-1)^2/j\), \(T_j=[w_j^2-j^2-(j-1)^3]/j\). For a clique of order \(j\) in the barbell, these are respectively its degree mass, the degree-weighted resistance sum from its path attachment, and the degree-product-weighted resistance sum over its internal unordered pairs. The attachment has degree \(j\), the remaining \(j-1\) vertices have degree \(j-1\), and every distinct pair inside the clique has resistance \(2/j\). Direct circuit series and the weighted-resistance formula give
\[
\begin{split}
 K(n;a,b)&=\frac{N}{w_a+w_b+2I},\\
 N&=\ell w_a w_b+D_a w_b+D_b w_a+T_a+T_b\\
   &\hspace{1em}+(w_a+w_b)I\ell+2I(D_a+D_b)+\frac23 I\ell(\ell-2). \tag{1}
\end{split}
\]
The three groups in \(N\) count cross-clique and same-clique pairs, clique–corridor pairs, and pairs of internal corridor vertices. For example, each of the \(I\) internal path positions \(i\) has degree two and distances \(i,\ell-i\) to the attachment vertices; two corridor vertices have resistance their separation. This proves (1) without relying on a choice of indexing in the cited formula.

## Concentration at balanced clique sizes and integer comparisons

Put \(q=(a+b)/n\) and \(u=(a-b)/(2n)\), and let \(x=q/2,L=1-q\). The shape theorem and its companion imply that every maximizing barbell is in a fixed small neighborhood of \((q,u)=(2/3,0)\), for all sufficiently large \(n\). Interpret (1) as a smooth real rational formula there. As a function of \((q,u,1/n)\), \(n^{-3}K\) has no poles on a neighborhood of \((2/3,0,0)\): divide its numerator and denominator by \(n^5\) and \(n^2\), respectively, substitute \(a=n(x+u),b=n(x-u)\), and note that \(x\pm u>0\) and that the denominator at \(1/n=0\) is \(2(x^2+u^2)>0\). All expansions below therefore hold uniformly with two derivatives on a smaller closed neighborhood, or with any fixed finite number of derivatives.

The leading term is
\[
 F(q,u)=L\,\frac{(x^2-u^2)^2}{2(x^2+u^2)}.
\]
At \(u=0\), its second derivative in \(u\) is \(-3L<0\), and remains strictly negative throughout a sufficiently small neighborhood. Thus the rational formula for all large \(n\) is strictly concave in \(u\) at fixed \(q\) on this neighborhood. It is also even in \(u\). Any maximizing integer pair must have \(|a-b|\le1\), since a move toward zero imbalance holding \(a+b\) fixed stays in the neighborhood and improves the objective otherwise.

For either possible half-imbalance \(\delta=|a-b|/2\in\{0,1/2\}\), put \(s=a+b\). At \(u=\delta/n\) the first two orders of (1) are
\[
 K(n;a,b)=n^3 F_0(q)+n^2 F_1(q)+O(n),
 \qquad F_0(q)=\frac{Lq^2}{8},\qquad
 F_1(q)=\frac{x^2-Lx+L^2}{2}. \tag{2}
\]
For \(F_1\), the first two normalized numerator coefficients at \(u=0\) are \(Lx^4\) and \(x^4-2Lx^3+2x^2L^2\), and the corresponding denominator coefficients are \(2x^2\) and \(2(L-x)\). By evenness, replacing \(u=0\) by \(\delta/n\) has no effect on these two orders. The remainder in (2) also holds with its \(q\)-derivatives. Since \(F_0''(2/3)=-1/4\) and \(F_1'(2/3)=-1/12\), the continuous maximizing \(s\) on either fixed-\(\delta\) branch is \(s_*=2n/3-1/3+O(1/n)\). This follows by the implicit function theorem, or differentiating (2) and solving for \(q\) in a neighborhood on which \(F_0''\) is bounded away from zero. The actual rational formula on each branch is strictly concave in \(s\) there. Every discrete maximizer on the parity branch is therefore among the first grid point on either side of its continuous maximum (including the maximum itself if it lies on the grid). In particular all global maximizing \(s\) satisfy \(s-2n/3=O(1)\).

Compare bounded deviations \(h=s-2n/3\). Analytic Taylor expansion of (1), using \(F_{uu}(2/3,0)=-1\), gives
\[
  K(n;a,b)=\frac{n^3}{54}+\frac{n^2}{18}
   +n\left[C-\frac{(h+1/3)^2}{8}
                  -\frac{\mathbf 1_{\{s\text{ odd}\}}}{8}\right]+O(1). \tag{3}
\]
Here \(C\) is independent of \(h,\delta\): the \(n^{-2}\) coefficient of \(n^{-3}K\) at \((q,u)=(2/3,0)\) is a constant, \(n^3F_0\) contributes \(-nh^2/8\), \(n^2F_1\) contributes \(-nh/12\), and the transverse second derivative contributes \(-n\delta^2/2=-n\mathbf 1_{\{s\text{ odd}\}}/8\); complete the square. For \(n=3k\) or \(3k+1\) the penalty in (3) is uniquely smallest at \(s=2k\), so \(a=b=k\).

For \(n=3k+2\), the tied candidates \((a,b,\ell)\) are
\[
 f=(k,k,k+3),\quad g=(k,k+1,k+2),\quad h=(k+1,k+1,k+1).
\]
For exact comparison, write each (1) as \(\mathcal N/\mathcal D\) with \(\mathcal N=3abN\) and \(\mathcal D=3ab(w_a+w_b+2I)\). Substituting these parameters into (1) gives
\[
\begin{array}{c|c|c}
\text{difference}&\text{cross-multiplied numerator as a polynomial in }k
 &\text{denominator}\\
K_g-K_f & -30k^8+36k^7+150k^6+414k^5+24k^4-162k^3-432k^2 & \mathcal D_g\mathcal D_f\\
K_h-K_f & 12k^8+84k^7+516k^6+1128k^5+660k^4-780k^3-1188k^2-432k & \mathcal D_h\mathcal D_f .
\end{array}
\]
Both denominators have leading term \(36k^8\), so the differences converge to \(-5/6\) and \(1/3\), respectively. Thus \(h\) is the unique winner in this residue class, giving \(a=b=k+1\). Together the three cases prove the asserted parameters.
