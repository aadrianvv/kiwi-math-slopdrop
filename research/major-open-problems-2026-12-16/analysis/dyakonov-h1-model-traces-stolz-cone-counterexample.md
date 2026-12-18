# Dyakonov's \(H^1\) trace conjecture fails, and the trace on finitely many Stolz cones

## 1. Exact original conjecture and normalization

Let \(B\) be an interpolating Blaschke product with distinct zeros \(a_j\in\mathbb D\), and let \(h_j=1-|a_j|\). Write
\[
 K_B^1=H^1\cap B\overline{H^1_0},\qquad H^1_0=zH^1
\]
as a boundary-function definition. For values \(w_j\) put \(c_j=w_j/B'(a_j)\) and
\[
                  T(w)_k=\sum_j\frac{c_j}{1-a_j\overline{a_k}} .
\tag{1}
\]
Dyakonov conjectured that \(w_j=f(a_j)\) for some \(f\in K_B^1\) exactly when both \(\sum_j h_j|w_j|<\infty\) and \(\sum_k h_k|T(w)_k|<\infty\): see [*Interpolating by Functions from Model Subspaces in \(H^1\)*, arXiv:1802.06433](https://arxiv.org/abs/1802.06433), Conjecture 1 and formulas (8)–(10), also Hayman–Lingham, [*Research Problems in Function Theory*](https://doi.org/10.1007/978-3-030-25165-9) (2019), Problem 9.20. The author's necessity proof uses the Carleson embedding (his (11)) and the canonical model-space conjugate. This note refutes the proposed sufficiency even for zeros on one radius. It gives a replacement exact trace condition when the zeros approach finitely many boundary points in finitely many fixed Stolz cones. It does not give a full trace characterization by simple weights for arbitrary interpolating sequences.

The standard interpolating-product inequality
\[
                     (1-|a_j|^2)|B'(a_j)|\asymp 1
\tag{2}
\]
follows directly from the separation product (and the upper bound one). Thus the first conjectured condition is precisely \(c\in\ell^1\). In particular (1) converges absolutely at each \(a_k\).

Here is the residue identity, including the direction of conjugation. If \(f\in K_B^1\) has the designated trace, its canonical partner \(g=\overline z\,B\,\overline f\) on \(\mathbb T\) belongs to \(H^1\) by the definition of \(K_B^1\). Cauchy's formula gives
\[
    \overline{g(z)}
        =\frac{1}{2\pi i}\int_{\mathbb T}
                          \frac{f(\zeta)}
                        {B(\zeta)(1-\overline z\,\zeta)}\,d\zeta.
\tag{3}
\]
For the finite canonical partial product \(B_N\) in place of \(B\), the residue sum is
\[
     \sum_{j\le N}\frac{w_j}{B_N'(a_j)(1-a_j\overline z)}
       =\sum_{j\le N}
           \frac{c_j\, (B/B_N)(a_j)}{1-a_j\overline z}.
\tag{4}
\]
The residue computation is valid by first integrating circles of radius tending to 1 after all finite poles, since \(f\) has \(H^1\) boundary convergence and \(B_N\) is nonzero on the unit circle. For completeness, \(B_N\to B\) in \(H^2\): their norm difference squared is \(2[1-(B/B_N)(0)]\to0\) with canonical tail normalization. Thus along a subsequence they converge almost everywhere on the circle, and the integrands in (3) for \(B_N\) are dominated there by \(|f|/(1-|z|)\). Also \(|(B/B_N)(a_j)|\le1\) and for each \(j\) the tail tends to 1. The first conjectured condition is necessary by the quoted Carleson embedding, so \(c\in\ell^1\); dominated convergence on the right side is legitimate. Consequently
\[
                   g(z)=\sum_j\frac{\overline{c_j}}{1-\overline{a_j}z},
                 \qquad T(w)_k=\overline{g(a_k)}.
\tag{5}
\]

## 2. Explicit counterexample

Take \(a_j=1-2^{-j^2}\) and \(c_j=j^{-3}\), and define \(w_j=B'(a_j)c_j\). The product with these real zeros is interpolating: with \(h_j=2^{-j^2}\) we have \(h_{j+1}/h_j\le1/8\), so
\[
 \prod_{k\ne j}\left|\frac{a_j-a_k}{1-a_ja_k}\right|
        \ \ge\
          \prod_{m\ge1}\left(\frac{1-8^{-m}}{1+8^{-m}}\right)^2>0
\]
uniformly in \(j\), by bounding the smaller-to-larger ratio of \(h_j,h_k\) by \(8^{-|j-k|}\). The first conjectured condition follows from \(\sum c_j<\infty\) and (2). The second also holds: positivity and Tonelli give
\[
\begin{split}
 \sum_k h_k |T(w)_k|
 &= \sum_j c_j\sum_k\frac{h_k}{1-a_ja_k}\\
 &\le\sum_j c_j\left(j+\sum_{k>j}\frac{h_k}{h_j}\right)<\infty .
\end{split}
\tag{6}
\]
But (5) would give \(g(z)=\sum_j c_j/(1-a_j z)\). On the upper semicircle at radius \(0<r<1\), all imaginary terms are nonnegative. Integrating them exactly,
\[
 \int_0^\pi\operatorname{Im}g(r e^{i\theta})\,d\theta
   =\sum_j c_j\log\frac{1+a_jr}{1-a_jr}
   \ \longrightarrow\ +\infty
          \quad(r\uparrow1),
\tag{7}
\]
because \(\log(1/(1-a_j))=j^2\log2\). Thus \(g\notin H^1\), a contradiction. This disproves sufficiency with both original conditions satisfied.

## 3. Exact trace criterion for finitely many Stolz cones

Suppose, except for finitely many zeros, the sequence is partitioned into finitely many groups \(J_\ell\) associated to distinct points \(\xi_\ell\in\mathbb T\), with fixed \(A<\infty\) and
\[
                        |a_j-\xi_\ell|\le A h_j\qquad (j\in J_\ell).
\tag{8}
\]
Increasing \(A\) allows all finitely many remaining zeros to be assigned to a cone. For \(0<t<1\) define the complex tail \(S_\ell(t)=\sum_{j\in J_\ell:\,h_j<t}c_j\).

**Theorem.** Under (8) the trace condition is
\[
                     c\in\ell^1,\qquad
                 \int_0^1 |S_\ell(t)|\,\frac{dt}{t}<\infty
                                \quad\text{for every }\ell .
\tag{9}
\]
No requirement of convergence on boundary arcs meeting \(\xi_\ell\) is presumed.

For the kernel estimates fix a group, rotate its endpoint to \(1\) in the angular variable, and write \(z=r\xi e^{i\theta}\) for \(-\pi\le\theta\le\pi\). Uniformly in \(0\le r<1\),
\[
 |1-\overline{a_j}z|\gtrsim_A h_j+|\theta|,\qquad
 |1-\overline{\xi}z|=|z-\xi|\gtrsim|\theta|.
\tag{10}
\]
The first denominator is always at least \(h_j\); if \(|\theta|\) is a sufficiently large multiple of \(h_j\), use the second denominator and subtract an error at most \(Ah_j\). The elementary second bound is \(|1-r e^{i\theta}|\gtrsim|\theta|\), valid also when \(r\) is near zero.

In the \(g\)-series (5) restricted to this group, separate the **head** \(h_j\ge|\theta|\) and the **tail** \(h_j<|\theta|\). Bound each head kernel by \(h_j^{-1}\), whose angular integral over its head region is at most 2. In the tail replace \((1-\overline{a_j}z)^{-1}\) by \((1-\overline{\xi}z)^{-1}\). By (8)–(10) the difference is bounded by \(C_A h_j/|\theta|^2\); its angular integral over \(h_j<|\theta|\le\pi\) is \(O_A(1)\). Thus the head plus tail error has angular \(L^1\) norm at most \(C_A\sum_{j\in J_\ell}|c_j|\), uniformly in \(r\). The leading term is
\[
                     \frac{\overline{S_\ell(|\theta|)}}{1-\overline{\xi}z}.
\tag{11}
\]
The part \(|\theta|\ge1\) always costs \(O(\|c\|_{\ell^1})\).

For necessity, if a trace exists then \(c\in\ell^1\) and \(g\in H^1\) by (5). Away from the finitely many cone points, the kernel series converge uniformly on small closed arcs up to the boundary by (10). In a sufficiently small angular neighborhood of \(\xi_\ell\), the other groups are uniformly bounded by (10) with angular distance from their own endpoints bounded below. Accordingly the leading term (11) at \(r=1\) is in \(L^1\) there after subtracting the integrable errors. Since \(|1-e^{i\theta}|\asymp|\theta|\), this is exactly the tail integrability near zero in (9).

For sufficiency, define an analytic function by the locally uniformly convergent series of canceled-pole terms
\[
                       f(z)=\sum_j c_j\frac{B(z)}{z-a_j}.
\tag{12}
\]
The fundamental bound \(|B(z)/(z-a_j)|\le |1-\overline{a_j}z|^{-1}\) follows by removing the \(j\)-th Blaschke factor and holds at removable points by continuity. Local convergence and \(f(a_j)=B'(a_j)c_j\) follow. Prove \(f\in H^1\) by the exact same head/tail computation, now replacing \(B(z)/(z-a_j)\) by \(B(z)/(z-\xi)\) in the tail. The difference has magnitude
\[
    \left|\frac{B(z)(a_j-\xi)}{(z-a_j)(z-\xi)}\right|
                            \le C_A h_j/|\theta|^2
\]
by the fundamental bound and (10), and every head costs the same integral as before. The leading term is \(B(z)S_\ell(|\theta|)/(z-\xi)\), uniformly angular-\(L^1\) bounded by (9). This proves \(f\in H^1\); (10)–(11) also show that the \(g\)-series is in \(H^1\). At every boundary point other than \(\xi_\ell\) the normalized Blaschke product and both kernel expansions extend continuously from the disk (the canonical factors converge uniformly on compact boundary arcs by \(\sum h_j<\infty\), away from the accumulation points). There \(g=\overline z\,B\,\overline f\) termwise since \(\overline z/(\overline z-\overline{a_j})=1/(1-\overline{a_j}z)\). Hence \(f=B\,\overline{zg}\) almost everywhere, so \(f\in K_B^1\). This proves (9) without assuming norm convergence of truncated series in \(H^1\).

## 4. Radial gap classification and the maximum ideal trace subspace

If the zeros lie on one radius, rotate it to the positive real radius and write \(a_1<a_2<\cdots\uparrow1\). Uniform separation implies \(h_{j+1}/h_j\le q<1\): the distance of the consecutive pair is \((h_j-h_{j+1})/(h_j+h_{j+1}-h_jh_{j+1})\le1-h_{j+1}/h_j\). Put \(S_i=\sum_{j>i}c_j\) and \(D_i=\log(h_i/h_{i+1})\). Then (9) is precisely \(c\in\ell^1\) and \(\sum_i D_i |S_i|<\infty\). In contrast the second condition in Dyakonov's conjecture (given the first) is exactly \(\sum_i|S_i|<\infty\): in \(h_i T(w)_i-S_i\), the coefficient of \(c_j\) is bounded in absolute value by \(h_i/h_j\) for \(j\le i\) and \(h_j/h_i\) for \(j>i\). The column sums are therefore uniformly bounded, so this difference is in \(\ell^1\).

Thus, **for a fixed radial interpolating sequence**, the proposed characterization works for all data if and only if \(\sup_i D_i<\infty\). Sufficiency follows from the two equivalent norms (also \(D_i\ge-\log q>0\)). For unbounded \(D_i\), choose separated indices \(i_\ell\) at least two apart with \(D_{i_\ell}\ge \ell^2\), and set \(c_{i_\ell}=-\ell^{-2}\), \(c_{i_\ell+1}=\ell^{-2}\), all others zero. The unweighted tails then vanish except \(S_{i_\ell}=\ell^{-2}\), whereas their weighted sum diverges. This is another explicit way to see the exact obstruction of missing scales.

In the general finite-cone setting, the largest ideal subspace of the trace (Dyakonov's Problem 2) is
\[
            \left\{ w:\ \sum_j h_j\bigl(1+\log(1/h_j)\bigr)|w_j|
                                   <\infty \right\}.
\tag{13}
\]
Sufficiency and ideality follow by taking absolute values inside the tails of (9) and interchanging sum and integral. Conversely, in an ideal trace subspace one may replace \(w_j\) by \(B'(a_j)|c_j|\), of the same absolute values. Its tails in each group are nonnegative, so (9) and Tonelli give exactly \(\sum |c_j|(1+\log(1/h_j))<\infty\), which is (13) by (2). In particular for general radial sequences the logarithm can be much larger than the index; comparable geometric gaps give the familiar index weight. Nothing here asserts (13) for zeros with arbitrary tangential accumulation or infinitely many cone endpoints.
