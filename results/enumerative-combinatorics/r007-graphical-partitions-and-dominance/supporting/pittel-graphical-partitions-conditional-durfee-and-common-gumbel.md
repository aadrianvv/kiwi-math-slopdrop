# Graphical partitions: symmetric Gaussian fluctuations and an independent common Gumbel term

Let \(n\) be even, and let \(\lambda\) be uniform among graphical integer partitions of \(n\). Let \(D\) denote its Durfee side, \(\lambda_1\) its largest part, and \(\lambda'_1\) its number of parts. Use \(b=\log 2\) and
\[
  n=M^2\left(b^2+2\int_0^b\frac{x}{e^x-1}\,dx\right),
 \quad S=M^{3/2},\quad
 \sigma(x)=x/(2\sinh(x/2)),\quad \sigma(0)=1.
\]
Let \(X_i\) be the number of columns to the right of the Durfee square of height \(i\), and \(Y_i\) the number of rows below of length \(i\). Set
\[
  A_i=\min(X_i,Y_i),\qquad B_i=Y_i-X_i,\qquad
  U_M=(D-bM)/\sqrt M .
\]
The centered symmetric path \(H_M\) interpolates, at \(v=bi/D\) in \([0,b]\), the values
\[
  H_M(v)=S^{-1}\sum_{j\le i} j\left(X_j+Y_j-\frac{2}{e^{j/M}-1}\right).
\]
The following conclusions hold jointly.

* **The Durfee law is unchanged in total variation asymptotically.** Its laws under the graphical and the ordinary uniform partition measures have total variation distance tending to zero. More strongly, if \(p(n)\) is the graphicality probability under the ordinary measure, the conditional graphicality probability given \(D=d\), divided by \(p(n)\), tends to one uniformly for \(|d-bM|\le K\sqrt M\) at each fixed \(K<\infty\).
* **Unchanged symmetric Gaussian path.** \((U_M,H_M)\) has the same joint weak limit as for an ordinary uniform partition of \(n\): take \(U\sim N(0,1/4)\) and an independent Brownian path \(H\) of variance time \(2\int_0^v\sigma(x)^2\,dx\), and condition the pair on \(H(b)+4bU=0\). This pair is independent of the limiting antisymmetric and common-extreme variables below.
* **A common Gumbel in the two extremities.** The scaled sequence \((iB_i/M)_{i\ge1}\) (take zero past the Durfee side) has a joint limit \(Z=(Z_i)_{i\ge1}\) in product law. Its explicit density is not asserted. There is a standard Gumbel \(G\), independent of \(Z\), such that
\[
  M^{-1}\sum_{i\le D} A_i-\tfrac12\log M
     \ \Longrightarrow\ \tfrac12(G+\log(3/8)).
                                                               \tag{1}
\]
In particular
\[
 \left(\frac{\lambda'_1}{M}-\log M,\frac{\lambda_1}{M}-\log M\right)
 \ \Longrightarrow\
 \left(\tfrac12(G+\gamma)+\sum_{i\ge1}\frac{(Z_i)_+-1/2}{i},
       \tfrac12(G+\gamma)+\sum_{i\ge1}\frac{(-Z_i)_+-1/2}{i}\right), \tag{2}
\]
where \(\gamma\) is Euler's constant and the series converge in probability. The ordered limiting extremities differ strictly almost surely.

This is a conditional-law companion to [R007's graphical partition equivalent](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/enumerative-combinatorics/r007-graphical-partitions-and-dominance/equivalent.md), whose endpoint and lattice-transfer proof we use, not a second answer to Pittel's rate question. [Pittel 1997](https://doi.org/10.1006/aama.1996.0523) and [Pittel 2018](https://arxiv.org/abs/1603.00923) analyze ordinary uniform Ferrers diagrams and extremities; the latter also studies graphicality probabilities. The rare conditioning here is on graphicality itself. No explicit formula for the skew limit, or analogous conditional dominance theorem, is claimed.

## 1. Durfee local conditioning and the symmetric fluctuation

Under the Boltzmann measure with parameter \(M\), conditional on \(D=d\) the arrays \(X_i,Y_i\) are independent with geometric tails \(q_i^k\) where \(q_i=e^{-i/M}\). Write \(V_i^X=i(X_i-\mathbb E X_i)/M\) and similarly for \(Y\). The graphicality event \(B\) for even total size is exactly the Durfee tests
\[
       \sum_{i\le d}\min(k,i)B_i\ \ge k\qquad(1\le k\le d)
\]
by the Durfee form of Erdős–Gallai ([Melczer–Michelen–Mukherjee, Lemma 1](https://arxiv.org/abs/2003.12872)). Thus every comparison depends only on the differences. The exact size instead constrains \(S^{-1}\sum_{i\le d}i(X_i+Y_i-\mathbb E(X_i+Y_i))\) to \(z_M(d)=-4b(d-bM)/\sqrt M+o(1)\) in the wider side window, as in R007 equivalent §1.

Use the reference events \(A_{\mathrm{ref}}(D_0)\), reference weight \(Z_M=\Pr(A_{\mathrm{ref}}(0))\), low array cutoff \(m=\lfloor bM/2\rfloor\), and scaled size measure of R007 equivalent §§2–6. We distinguish the parameter \(D_0\) in those reference events from the Durfee side \(D\). In the graphical case those estimates apply also at a **fixed** \(d\) with \(|d-bM|\le\sqrt M\log M\). In the middle discrepancy and moment bounds there is no deterministic difference between two side lengths: there is only the negligible subtraction \(k\). The reserved-array local limit upper bound holds uniformly for all integer residual targets and every such \(d\). In particular the normalized reference-shell errors of §6 remain summable uniformly in \(d\), and throughout this wider window
\[
        S\,\Pr(B,\ |\lambda|=n\mid D=d)\le C Z_M.                 \tag{3}
\]
For the part inside a fixed first reference event this is the reserved-array estimate and the reference probability ratio. For its complement use the summable shell bound. Constants do not depend on \(d\).

Along any deterministic sides with \((d-bM)/\sqrt M\to u\) finite, reapply the joint endpoint convergence in R007 equivalent §5. The initial Gaussian sum noise is ordinary white noise, independent of the reference difference noise. In the limit it is also independent of the left discrete differences: the prefixes at fixed left indices are independent of the macroscopic sum noise after restricting the latter first to \([\varepsilon,b/2]\), and the omitted interval has vanishing maximal second norm. The right-end limits of the difference noise retain their tilted law. The terminal independent Gaussian increments split into independent sum and difference paths. Thus the exact size bridge in this limit simply gives a weight \(\phi_{2I}(-4bu)\) and replaces the symmetric path by its Gaussian bridge with endpoint \(-4bu\), where \(I=\int_0^b\sigma(x)^2\,dx\) and \(\phi_{2I}\) is the centered normal density of variance \(2I\). The limiting comparison tests, left and right, are entirely independent of this bridge and of \(u\). Here the side correction \(2v(u^+-u^-)\) in the macro tests vanishes identically since the two array sides are the same. The same compact truncation and atomless minimum argument as in §5 pass the comparisons and any bounded continuous finite-endpoint tests. Sum the reference shells as in §6; bounded tests leave the normalization and tail bound unchanged.

It follows, uniformly on compact \(u\) by this subsequence criterion, that
\[
 \frac S{Z_M}\Pr(B,\ |\lambda|=n\mid D=d)
       =C_0\phi_{2I}(-4bu)+o(1).
\]
The constant \(C_0>0\) is independent of \(u\); positivity follows from R007 equivalent §6, (3), and averaging over the sides. Without the graphical tests the same size local limit gives \(S\Pr(|\lambda|=n\mid D=d)=\phi_{2I}(-4bu)+o(1)\). Average with the Boltzmann side law of §1, \(u\Rightarrow N(0,1/4)\); (3) controls the tail in the window, and outside it the side tail is smaller than every inverse power. This proves \(p(n)\sim C_0 Z_M\) and the uniform local ratio. Letting \(K\to\infty\) in the central-window ratio proves total variation convergence of the two integer side distributions. The preceding factorization with bounded continuous path tests gives the asserted Gaussian law and its independence of any finite left skew variables. The path \(H_M\) may be evaluated with the time change \(v=bi/d\) rather than the piecewise-linear change of domain in §5: these maps differ uniformly by \(o(1)\), and the limiting paths are continuous. In particular \(\operatorname{Var}(U)=I/(4I+8b^2)\) after the bridge conditioning.

The same endpoint convergence and shell domination give convergence of every fixed collection of \(iB_i/M\) under \(B,|\lambda|=n\); use both arrays' joint left limits before imposing the finitely many left tests. The resulting finite-dimensional laws are consistent and yield the product-topology law of \(Z\).

## 2. Keep the common prefix independent through the lattice bridge

For each \(i\) the joint mass of \((A_i,B_i)=(a,z)\) conditional on the side is
\[
                  (1-q_i)^2 q_i^{\,2a+|z|}.
\]
Thus \(A_i\) has geometric tail \(q_i^{2a}\), is exactly independent of \(B_i\), and these pairs are independent over \(i\). Conditioning on the exact size is the only issue for preserving this independence.

Fix \(J\). In the R007 construction keep the original arrays as dummies for their reference coupling. Independently resample \(A_i^*\) with the same geometric law for \(i\le J\), keep every \(B_i\), and reconstruct the actual first \(J\) pairs using \(X_i^*=A_i^*+(B_i)_-\), \(Y_i^*=A_i^*+(B_i)_+\), where \(z_-=\max(-z,0)\). This exactly preserves the joint law of the actual arrays and leaves every comparison untouched. The only change in the normalized residual size for the reserved terminal array is
\[
               -2S^{-1}\sum_{i\le J} i(A_i^*-A_i)=o_{\mathbb P}(1).
\]
For fixed \(J\), the numerator has moment \(O_J(M)\) under every fixed reference event by the finite-block absolute continuity bound in R007 equivalent §2. The reserved terminal target is still on the same integral lattice; its index range contains consecutive integers. Apply the same uniform local limit and bridge convergence, with this \(o(1)\) target shift. The resampled variables are independent of all the preceding dummy quantities and reference events, and \((iA_i^*/M)_{i\le J}\) converge to independent rate-two exponentials. Thus the limiting scaled size measure factors into their exponential law times the old endpoint limit. The graphical tests are unchanged, their middle margins remain controlled by the unchanged comparison coupling, and the same shell bound applies since it reserves a terminal array with a uniformly bounded scaled local mass for *any* integer target. After removing the reference, the independence holds jointly with every finite skew prefix and the symmetric Gaussian pair. This proves asymptotic independence of the full limiting common-prefix field from \(Z\) and that pair.

## 3. Sum the prefix laws and insert the constants

For each of \(A_i,(B_i)_+,(B_i)_-\) use its Boltzmann mean given the side for centering. The tails of their centered sums divided by \(M\), from \(i>J\) through \(D\), tend to zero in probability as \(J\to\infty\), uniformly in the limit under graphicality and exact size. Here are bounds ensuring the relative-probability statement. On a low dyadic block \(L\le i<2L\) each centered term divided by \(M\) has \(L^p\) norm \(O_p(1/L)\) unconditionally (geometric tails); independence of the pairs across indices gives norm \(O_p(L^{-1/2})\) for its sum or a truncated subblock, \(p\ge2\). The local reference density estimate, R007 equivalent (5), and then the reserved-array bound give the corresponding \(L^2\) bound in the scaled size measure for each fixed reference parameter. Summing from \(L\ge J/2\) is \(O(J^{-1/2})\). For the terminal indices \(m<i\le d\), split in two consecutive positive-length fractions of the terminal range. Each half-sum's unconditional norm is \(O(M^{-1/2})\), and reserving one terminal array on the **other** half gives the same bound in the scaled size measure, since its consecutive-index lattice local limit upper bound is \(O(1/S)\). This avoids reserving an array on which the tested min or positive part itself depends. Finally truncate the summable reference shells before sending \(J\) to infinity, and divide by the positive graphical size asymptotic. These estimates also show that the infinite centered sums of limiting skew variables in (2) converge in probability, by the Cauchy criterion on finite prefixes.

With \(E_i^{(2)}\) independent rate-two exponentials, the centered common sum therefore converges to \(\sum_{i\ge1}(E_i^{(2)}-1/2)/i=(G-\gamma)/2\) in law, by the usual independent exponential spacings for maxima. It is independent of the entire limiting skew sequence and the symmetric Gaussian pair. Also, uniformly on the side window,
\[
 \frac1M\sum_{i\le d}\frac1{e^{2i/M}-1}
     -\tfrac12\log M \longrightarrow
       \tfrac12\left(\gamma+\log\!\frac{1-e^{-2b}}2\right).
\]
Subtract \(M/(2i)\) inside the sum and use the continuous Riemann integral of \((e^{2x}-1)^{-1}-(2x)^{-1}\), which equals \(\frac12\log((1-e^{-2b})/(2b))\) on \([0,b]\). Since \(e^{-b}=1/2\), this proves (1).

The mean of either \((B_i)_+\) or \((B_i)_-\) is \((e^{i/M}-1)^{-1}-(e^{2i/M}-1)^{-1}\). The same Riemann calculation makes its summed mean divided by \(M\), less \(\frac12\log M\), tend to \(\frac12(\gamma+\log(2/3))\). Now \(\lambda'_1=d+\sum(A_i+(B_i)_+)\) and \(\lambda_1=d+\sum(A_i+(B_i)_-)\). The deterministic terms \(b+\frac12\log(3/8)+\frac12\log(2/3)\) cancel, proving (2). The gap limit is the \(k=1\) skew test, without the vanishing threshold; it is nonnegative by the graphical inequalities and has no atom at zero by the left-end prefix absolute continuity argument in R007 equivalent §5, first for each fixed reference and then by shell domination. Thus it is strictly positive.
