# Polynomial fixed-degree bounds for Pouzet’s zero-product transversal problem
Research draft for independent mathematical and priority review. This is a quantitative partial toward Pouzet’s joint quadratic question, not a proof of the joint quadratic bound.

## 1. Statement and priority
For a field \(K\) of characteristic zero and a set \(E\), the set algebra consists of the \(K\)-valued functions on finite subsets of \(E\) with bounded degree support. Multiplication is \((fg)(Q)=\sum_{A\subseteq Q}f(A)g(Q\setminus A)\). A transversal of a support meets every member of that support. Write \(\tau(m,n)\) for the least universal upper bound on the size of one common transversal of \(\operatorname{supp}f\cup\operatorname{supp}g\) for nonzero homogeneous functions of positive degrees \(m,n\) with \(fg=0\).

For \(1\le m\le n\), we have the explicit upper bound
\[
 \tau(m,n)\le T_m(n),\qquad T_1(n)=2n,
 \qquad
 T_m(n)=(m+1)n+T_{m-1}(n)
       +\sum_{j=1}^n\sum_{t=1}^{m-1}T_t(mj)\quad(m\ge2). \tag{1}
\]
In particular \(\tau(2,n)\le2n^2+7n\). For every fixed \(m\), this gives \(\tau(m,n)=O_m(n^m)\); jointly it gives \(\exp[O(m^2\log(2+m)+m\log(2+n))]\) for \(m\le n\).

[Pouzet, RAIRO 42 (2008), pp.83–103, Theorem 1.3 and §1.3.1 p.87](https://www.numdam.org/item/10.1051/ita:2007054.pdf#page=5) proves finiteness via Ramsey theory, reports the large Ramsey bound even for \((2,2)\), and raises whether a much simpler, e.g. quadratic in \(m+n\), bound holds. The [2007 posting §0.3.1](https://arxiv.org/pdf/0704.1548#page=4) is the same question. His Theorem 3.4 and Lemma 4.1 give \(2n\) exactly for \(m=1\), and the lower bound \((m+1)(n+1)-2\), respectively. We use the exact degree-one theorem and the reduction principle of his Lemma 2.16, and replace the Ramsey portion by a nilpotence descent. Focused exact-title and set-algebra searches did not identify a previous fixed-degree polynomial bound. The two-variable polynomial or quadratic question remains open here.

Pouzet restricts the base to at least \(m+n\) elements, which makes no difference to the universal bound: for a smaller finite base, the entire base is a transversal with at most \(m+n-1\) vertices, no more than his known lower bound. We may thus always invoke the bound for smaller degrees on any restricted base.

## 2. Two elementary descent steps
For finite \(A\subset E\), write \(f=\sum_{T\subseteq A}x_T f_T\), where \(x_T=\prod_{i\in T}x_i\), the variables obey \(x_i^2=0\), and \(f_T(S)=f(T\cup S)\) for finite \(S\subset E\setminus A\). This notation is literal multiplication, including on an infinite base with infinitely many nonzero coefficients: each individual coefficient of a product is a finite sum. Restriction means deleting variables, and is an algebra homomorphism.

First suppose \(f g=0\), and select \(B\in\operatorname{supp}g\), with \(|B|=n\). Expand both functions over \(B\), and let \(H=f_\varnothing=f|_{E\setminus B}\). Successively,
\[
 H^{|T|+1}g_T=0\qquad(T\subseteq B).
\]
For \(T=\varnothing\) this is the constant coefficient of \(fg\) in the \(B\) variables. For general \(T\), its coefficient is
\(H g_T+\sum_{\varnothing\ne S\subseteq T}f_S g_{T\setminus S}=0\).
Multiplication by \(H^{|T|}\) kills the sum by the previous steps. Since \(g_B=g(B)\) is a nonzero scalar, this proves \(H^{n+1}=0\).

Second, if \(C\) is any transversal of \(\operatorname{supp}f\), one can add at most \(\tau(m-1,n)\) vertices to hit \(\operatorname{supp}g\) when \(m\ge2\). This is Pouzet’s [Lemma 2.16, pp.98–99](https://www.numdam.org/item/10.1051/ita:2007054.pdf#page=16); here is its contraction argument. Pick \(P\in\operatorname{supp}f\) minimizing \(|P\cap C|>0\), and \(x\in P\cap C\). Restrict to \(E'=(E\setminus C)\cup((P\cap C)\setminus\{x\})\) plus the variable \(x\). The restriction of \(f\) without \(x\) is zero by minimality, and the coefficient \(f'\) of \(x\) is nonzero on \(P\setminus\{x\}\). The coefficient of \(x\) in \(fg=0\) gives \(f'(g|_{E'})=0\). If the restricted \(g\) is zero, \(C\) already hits it globally; otherwise degree \(m-1\) supplies a transversal of the restriction, which can be added to \(C\).

## 3. Killing the support of a nilpotent homogeneous element
Suppose \(f\) has degree \(m\ge2\) and \(f^k=0\), \(k\ge2\). We show that its support has a transversal of size at most
\[
 m(k-1)+\sum_{j=1}^{k-1}\sum_{t=1}^{m-1}\tau(t,mj). \tag{2}
\]
If it is nonzero, keep a fixed supported \(m\)-set \(A\), expand over its variables, and delete variables only outside \(A\) for now. Write \(H=f_\varnothing\) as it changes under these deletions. If \(H^{k-1}=0\) at any stage, stop this step; putting \(A\) and the outside deletions into the transversal reduces the remaining problem to exponent \(k-1\).

Otherwise process the positive sizes \(s=1,\ldots,m-1\) in order. All smaller nonempty coefficients \(f_S\) have already been made identically zero by deletion. Thus for \(|T|=s\), the coefficient of \(x_T\) in \(f^k=0\) is exactly \(k f_T H^{k-1}=0\). One transversal of size at most \(\tau(m-s,m(k-1))\) kills all the \(f_T\) at this size: over \(K(z)\), take \(\sum_{|T|=s}z^{i(T)}f_T\) with distinct nonnegative powers. Its support is their union, because the coefficient at any outside set is a polynomial with distinct powers, and it annihilates \(H^{k-1}\). If the combined coefficient is zero, no deletion is required. This argument works without any finite-support assumption and uses a characteristic-zero field extension solely to make the noncancellation of supports exact.

If all sizes finish, the coefficient of \(x_A\) now gives \(k f_A H^{k-1}=0\), which forces \(H^{k-1}=0\) because \(f_A=f(A)\ne0\) is unchanged. At most \(m+\sum_{t=1}^{m-1}\tau(t,m(k-1))\) variables have been selected in this step. Iterate down to exponent one, where the residual function is zero. This proves (2). The proof invokes transversal bounds only with first degree strictly less than \(m\).

## 4. Completing the recursion
Start the induction on \(m\) with Pouzet’s \(\tau(1,n)=2n\). By the first step of §2 the restriction of \(f\) outside \(B\) has nilpotence exponent at most \(n+1\). Take the transversal from (2) along with \(B\), then use the second step of §2. Replacing all smaller-degree \(\tau\)’s by the inductive bounds yields exactly (1). For \(m=2\) the double sum is \(\sum_{j=1}^n4j=2n(n+1)\), and the other terms are \(5n\).

For clarity on the all-degree scale, take \(C_1=2\) and
\[
 C_m=C_{m-1}\bigl(m+2+(m-1)m^{m-1}\bigr).
\]
Since \(C_t\le C_{m-1}\) for \(t<m\), we have \(\sum_{j\le n}(mj)^t\le m^t n^{t+1}\le m^{m-1}n^m\) for \(1\le t<m\). Induction gives \(T_m(n)\le C_m n^m\), and \(\log C_m=O(m^2\log(2+m))\). Symmetry allows using the smaller degree in the role of \(m\). No sharpness is claimed for \(m\ge2\).