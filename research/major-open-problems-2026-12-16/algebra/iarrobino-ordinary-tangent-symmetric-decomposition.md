# Symmetric subquotient census for ordinary local complete intersections

Research manuscript, 19 December 2026 UTC. This is a companion to the [ordinary-tangent Hilbert classification](iarrobino-local-complete-intersection-ordinary-tangent-hilbert-profiles.md), with the same setup, split/infinite-field qualification, and uniform tangent evaluation flags \(E_j\subset K^N\) of ranks \(r_j\). Write \(\rho=\min\{j:r_j=N\}\) and \(b_s=\min\{j:r_j\ge s\}\). Let \(A=B/(h)\) with finite positive branch orders \(\nu_s\). No extra lower bound on \(\min_s\nu_s\) is imposed.

Let \(e=\nu_{\max}+\rho-1\) be the socle degree. For every integer \(v\) write \(n_>(v)=\#\{s:\nu_s>v\}\), \(n_\ge(v)=\#\{s:\nu_s\ge v\}\), and
\[
                        F_v(u)=\min(r_u,n_\ge(v))-\min(r_u,n_>(v)).
\]
For \(0\le i\le e-a\), put \(k=e-a-i\) and \(v=\nu_{\max}-a\). The complete numerical symmetric decomposition is
\[
                  \dim Q(a)_i=F_v(i)+F_v(k)-\#\{s:\nu_s=v\}.                  \tag{1}
\]
The grade is zero outside \(0\le i\le e-a\). In particular all layers not arising from a branch order are zero, and this numerical decomposition is determined by the ordinary Hilbert function within the fixed initial-degree stratum, since that function recovers the branch order multiset. The claim is about Hilbert functions of layers, not isomorphism types of the modules \(Q(a)\).

For a higher section, \(\min_s\nu_s\ge\rho\), one of \(i,k\) is at least \(\rho\) whenever the branch order \(v\) occurs. Thus (1) simplifies to \(F_v(\min(i,k))\): layer \(a\) is a sum of the \(0\)–\(1\) intervals \([\,b_s,\ v+\rho-1-b_s\,]\cap\mathbb Z\) with \(n_>(v)<s\le n_\ge(v)\). This includes the smooth-conic \((2,d)\) class with third generator of quotient order at least \(d\), in every characteristic. Formula (1) additionally applies to the low-order profiles in the generic leading-degree classes and any other uniform ordinary tangent case.

The symmetric decomposition is due to [Iarrobino](https://doi.org/10.1090/MEMO/0514). [Jelisiejew–Masuti–Rossi, introduction and Theorem 2](https://arxiv.org/pdf/2202.04021#page=3) asked about realizable symmetric decompositions for local complete intersections and proved determination in their \(h_1=h_2=3\) case. The new part here is the explicit valuation formula on the stated ordinary-tangent section class, not that earlier numerical stratum or arbitrary local algebras.

## 1. The fractional colon is a single diagonal cutoff

Use the injection into the product of branch rings \(T=\bigoplus_s K[[t]]\), with strict filtration \(\mathfrak m_B^j=B\cap t^jT\). The conductor \((B:T)\) is precisely \(t^\rho T\). Inclusion \(t^\rho T\subset B\) follows from full evaluation and completeness. Conversely the conductor is an ideal of \(T\), so any smaller exponent on a branch would put a nonzero single-coordinate \(t^u e_s\) in \(B\) for some \(u<\rho\). Its initial vector is excluded by uniformity: at such a degree \(r_u\le N-1\) and restriction to the other \(N-1\) coordinates is injective.

Write \(D_j=(B:\mathfrak m_B^j)\) in the product of branch fraction fields. For \(j\ge\rho\), since \(\mathfrak m_B^j=t^jT\), the conductor immediately gives \(D_j=t^{\rho-j}T\). For \(0\le j<\rho\) we claim
\[
                               D_j=B+t^{\rho-j}T .                             \tag{2}
\]
The indicated right side is contained in the colon, and \(D_j\subset T\) since \(t^\rho TD_j\subset B\) and the conductor is exact. For \(z\in D_j\) with leading coefficient vector \(w\) in degree \(u<\rho-j\), multiply by elements of \(\mathfrak m_B^{\rho-1-u}\), which is contained in \(\mathfrak m_B^j\). It follows that \(wE_{\rho-1-u}\subset E_{\rho-1}\), using coordinatewise multiplication (including when this degree coefficient vanishes).

The ranks of the complete-intersection tangent flags satisfy \(r_u+r_{\rho-1-u}=N\) for \(0\le u<\rho\): the differences of \(r_j\) give the symmetric Hilbert function of the graded Artinian complete intersection cut by \(t\), of socle degree \(\rho=\sum(d_i-1)\). Hence \(E_{\rho-1}\) is a hyperplane, with every coordinate of its defining covector nonzero by uniformity. This gives a nondegenerate diagonal pairing on \(K^N\), relative to which the orthogonal of \(E_{\rho-1-u}\) is exactly \(E_u\): inclusion follows by multiplying evaluations, and dimensions agree. Therefore \(w\in E_u\); subtract a lift in \(B\) of the initial coefficient and continue up to degree \(\rho-j\). This proves (2). If \(\rho=0\) only the conductor calculation is needed.

For a nonnegative vector \(c\), let \(V(c)=\{z\in B:\operatorname{ord}_t z_s\ge c_s\text{ on all branches}\}\). With \(C_j=(hB:\mathfrak m_B^j)\) inside \(B\), these fraction-colon identities give, for every \(j\ge0\),
\[
                      C_j=hB+V(c),\qquad c_s=(\nu_s+\rho-j)_+.                 \tag{3}
\]
In fact \(C_j=B\cap hD_j\); for \(j<\rho\) distribute the intersection over \(hB\subset B\), and for \(j\ge\rho\) note that \(hB\subset V(c)\).

## 2. Exact ranks before differencing

For any integer \(i\ge0\) the mixed jet cuts also obey
\[
                             V(c)+\mathfrak m_B^i
                                      =V(\min(c,i)),                           \tag{4}
\]
where the minimum is coordinatewise. To prove the reverse inclusion, fix a liftable prefix of jets through degree \(i-1\) respecting the truncated cut. The constrained sets \(U_u=\{s:c_s>u\}\) decrease with \(u\). If at every remaining degree the restriction \(E_u\to K^{U_u}\) is onto, extend the prefix one degree at a time until the cut ends. Otherwise some remaining degree has \(|U_u|>r_u\); every earlier restriction is then injective by nestedness and monotonicity of the ranks, so the prescribed prefix is globally zero. It has the zero lift. This proves (4).

Write \(\Phi(c)=\dim B/V(c)\), as computed in the companion by \(\sum_{u\ge0}\min(r_u,|\{s:c_s>u\}|)\). Choose a linear functional nonzero on the socle of \(A\), giving the perfect multiplication pairing, and denote its rank on \(\mathfrak m_A^i\times\mathfrak m_A^j\) by \(R_{i,j}\). The orthogonal of an ideal is its annihilator for this form: if the functional vanishes on \(uv\) for all \(v\) in that ideal, it also vanishes after multiplying \(v\) by every element of \(A\), and perfectness forces \(uv=0\). Thus
\[
    R_{i,j}=\dim B/C_j-\dim B/(C_j+\mathfrak m_B^i).
\]
Using (3)–(4) on the denominator, compute the image of \(hB\) modulo the indicated valuation cut by dividing by \(h\) branchwise. For the first quotient the image dimension is \(\Phi(((\rho-j)_+)_s)\); for the second it is \(\Phi(((\min(i-\nu_s,\rho-j))_+)_s)\). Thus the exact rank simplifies to
\[
 R_{i,j}
   =\sum_{u\ge i}\min(r_u,\#\{s:\nu_s+\rho-j>u\})
       -\sum_{0\le u<\rho-j}
             \bigl[r_u-\min(r_u,\#\{s:\nu_s<i-u\})\bigr],                     \tag{5}
\]
where the second sum is empty if \(j\ge\rho\). This step computes the rank even when both filtration degrees are low and the jets of \(h\) are not homogeneous.

## 3. Iarrobino layers

In Iarrobino's filtration, \(C(a)_i\) is the image in \(\mathfrak m_A^i/\mathfrak m_A^{i+1}\) of \((0:\mathfrak m_A^{e+1-a-i})\cap \mathfrak m_A^i\), and \(Q(a)=C(a)/C(a+1)\). With \(k=e-a-i\ge0\), the pairing gives
\[
            \dim Q(a)_i=R_{i,k}-R_{i+1,k}-R_{i,k+1}+R_{i+1,k+1}.
\]
Put \(v=i+k-\rho+1=\nu_{\max}-a\). From the first sum of (5), the adjacent difference in \(i\) retains just its \(u=i\) term, and the difference in \(k\) gives \(F_v(i)\). In the second sum the adjacent difference in \(i\) changes “\(\nu_s<i-u\)” to “\(\nu_s\le i-u\)”; differencing in \(k\) retains just its last index \(u=\rho-k-1\) if \(k<\rho\). This subtracts
\[
 \min\bigl(r_{\rho-k-1},N-n_>(v)\bigr)-\min\bigl(r_{\rho-k-1},N-n_\ge(v)\bigr).
\]
When \(k<\rho\), the identity \(r_{\rho-k-1}=N-r_k\) makes that expression \(\#\{s:\nu_s=v\}-F_v(k)\). When \(k\ge\rho\) the same expression is zero because \(r_k=N\) and the last index is absent. This proves (1).

For instance, take the \((2,2)\) ordinary conic model with four branch orders \(3,3,4,7\), so \((b_s)=(0,1,1,2)\), \(\rho=2\), and \(e=8\). The three nonzero layers have \(a=0,3,4\): respectively the interval \([0,8]\), the interval \([1,4]\), and the sum of \([1,3]\) with \([2,2]\). They sum to \(H_A=(1,3,4,3,2,1,1,1,1)\). Formula (5) and the lower-order correction in (1) also apply, for example, on a six-branch smooth conic model with \(\rho=3\) and orders \(2,2,4,5,5,7\): at the layer \(a=5\), its central grade \(i=2\) is zero, unlike blindly applying the high-section interval simplification.
