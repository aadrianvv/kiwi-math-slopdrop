# Arbitrarily presented Macaulay rings admit the long finite-chain extension

Let \(R\) be a standard graded Artinian quotient of a polynomial ring over an arbitrary field \(k\), with its given monomial images, and suppose \(R\) is Macaulay with some order in the sense of [Kuzmanovski, Definition 2.5.6](https://link.springer.com/article/10.1007/s10801-025-01472-w). Write \(a=\max\{i:R_i\ne0\}\). For every \(n>a\) the ring \(R[z]/(z^n)\) is Macaulay with some order on its monomial images. No linear independence of *all* monomial images, monomial presentation of the ideal, monomial-order hypothesis, or root of unity assumption is needed.

This proves [Beall et al., *Constructions of Macaulay Posets and Macaulay Rings*, Conjecture 7.4, EJC 33(2) (2026), p.38](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i2p52/pdf/#page=38), on the literal strict exponent condition. Their Example 7.3 is the valid shorter-chain counterexample, not affected here. The monomial-ideal case is a consequence of [Caviglia–Kummini, *Poset Embeddings of Hilbert Functions*, Theorems 3.3 and 3.25](https://arxiv.org/pdf/1009.4488#page=10): their segment construction gives monomial flags when the base embedding has monomial flags, and \(n>a\) forces \(x_i^n\) into the base ideal. Their Lemma 4.2 plus Theorem 3.3 also allow arbitrary ideals when the field contains a suitable primitive root of unity. We use the idea of infinite-variable stabilization and segments from that work. The new mechanism is to construct the infinite flags for a general graded module, identify the two canonical orders under graded duality, and glue two infinite flags to handle the finite cutoff without any extension of the field. Thus no novelty is claimed for the monomial consequence of the earlier theorem.

## 1. Minimal-growth flags and annihilator duality

For a finite graded \(R\)-module \(M=\bigoplus_i M_i\) supported in degrees \(0,\ldots,a\), a complete flag \(F_{i,k}\) in each grade (\(\dim F_{i,k}=k\), \(0\le k\le N_i=\dim M_i\)) will be called a minimal-growth flag system if
\[
 R_1 F_{i,k}= F_{i+1,f_{i,i+1}(k)},\qquad
 f_{i,i+1}(k)=\min_{\substack{U\subset M_i\\ \dim U=k}}\dim R_1 U.
\tag{1}
\]
For \(M=R\), Macaulayness is equivalent to such flags spanned by the initial slots of one order on monomial images. Indeed an arbitrary \(k\)-dimensional \(U\subset R_i\) generates an ideal with dimensions \(k,\dim R_1U\) in degrees \(i,i+1\). Compressing this ideal first gives prefix dimension \(k\) and \(\dim R_1 F_{i,k}\le\dim R_1U\). Applying the same procedure with \(U=F_{i,k}\) gives the exact image flag in (1). Conversely, (1) makes the degreewise prefix replacement of every ideal into an ideal of the same Hilbert function. The first \(N_i\) monomial slots of any Macaulay order are a basis, since all the corresponding prefix dimensions are attained; extra monomial images are immaterial and can be put after that basis.

For \(i<j\) put \(f_{ij}(k)=\dim R_{j-i} F_{i,k}\). Standard grading and (1) give \(R_{j-i}F_{i,k}=F_{j,f_{ij}(k)}\), monotone functions with \(f_{ij}=f_{hj}\circ f_{ih}\) for \(i<h<j\), and \(\dim R_{j-i}U\ge f_{ij}(\dim U)\) for arbitrary \(U\subseteq M_i\), by iteration. These statements require neither generation of \(M\) in degree zero nor that \(R_{j-i}M_i=M_j\).

The reversed graded dual \(M^\vee_v=(M_{a-v})^*\), with multiplication by \(x\in R_1\) the transpose of the corresponding multiplication in \(M\), has the annihilator flags
\[
             F^\vee_{a-i,k}=(F_{i,N_i-k})^\perp .
\tag{2}
\]
They are minimal-growth flags. In fact for \(W\subset M_j^*\) of dimension \(k\), the annihilator in \(M_i\) of \(R_{j-i}W\) is \(\{u:R_{j-i}u\subset W^\perp\}\). Its dimension is at most \(\max\{s:f_{ij}(s)\le N_j-k\}\) by (1) and iteration. Equality occurs for \(W^\perp=F_{j,N_j-k}\), when the annihilator is exactly \(F_{i,s}\) at that maximum. Hence the dual growth function is
\[
 f^\vee_{a-j,a-i}(k)=N_i-\max\{s:f_{ij}(s)\le N_j-k\}.
\tag{3}
\]
The same argument applies to a single adjacent pair of spaces and any family of multiplication maps (in particular the variables \(x_1,\dots,x_e,z\)); it transfers optimality and exact images back on dualizing twice.

## 2. A canonical order for the infinite extension of any such module

Choose basis vectors \(v_{i,k}\) for the slots of the complete flags. Order all slots \((i,k)\), \(1\le k\le N_i\), within a grade by increasing \(k\). For \(i<j\), prescribe
\[
           (j,\ell)\prec(i,k)
                 \quad\Longleftrightarrow\quad \ell\le f_{ij}(k).
\tag{4}
\]
This is a linear order. For three distinct grades a directed triangle is excluded by \(f_{ij}\) monotone and \(f_{ij}=f_{hj}\circ f_{ih}\); the two possible cyclic inequalities would assert simultaneously \(b>f_{ih}(k)\), \(c>f_{hj}(b)\), \(c\le f_{ij}(k)\), or all the reversed strict/non-strict inequalities. With two slots in the same grade, monotonicity excludes a cyclic triangle. A complete orientation with no cyclic triangle is transitive.

In degree \(d\) of \(M[z]\) use prefixes of (4) restricted to \(i\le d\), slot \((i,k)\) standing for \(v_{i,k}z^{d-i}\). We prove that the resulting flags satisfy (1) over \(R[z]\).

First, arbitrary subspaces in degree \(d\) can be replaced, for the purposes of upper-growth minimization, by **\(z\)-stable bigraded** subspaces \(U=\bigoplus_{i\le d}U_i z^{d-i}\), where \(R_1U_i\subseteq U_{i+1}\) for \(i<d\). Here is an elementary module version of the infinite stabilization in [Caviglia–Kummini, Lemma 4.1](https://arxiv.org/pdf/1009.4488#page=10). Start from the \(R[z]\)-submodule generated by the subspace in degree \(d\). In each total degree take its initial space in the weight selecting **smallest \(z\)-exponent**; this gives a bigraded submodule with the same dimensions, since a nonzero product of an initial component by a homogeneous generator is still an initial component. For a fixed \(x\in R_1\), define the \(R\)-linear triangular operator \(D_x\) by replacing \(z^j\) with \((z+x)z^{j-1}\) for \(j\ge1\), and keeping \(1\). It sends a bigraded submodule to a submodule: coefficient submodules \(I_j\subset M\) are nested increasingly with \(j\), multiplication by \(z\) advances the new basis factor except for \(z\cdot1=(z+x)-x\), and that exception uses just \(I_0\subseteq I_1\) and \(xI_0\subseteq I_0\). Then take the same weight initial again.

In each total degree the dimensions of intersections with the initial \(z\)-exponent ranges \(\{0,\ldots,j-1\}\) cannot decrease under this operation. The triangular bijection \(D_x\) preserves the filtration, and taking initials can only add to these cumulative dimensions. If \(u z^j\) belongs to the old bigraded submodule and \(xu z^{j-1}\) does not, the initial of \(D_x(uz^j)\) adds a dimension in the indicated prefix: initials from the image of the old prefix itself have their exponent-\((j-1)\) coefficient in its old coefficient space, by triangularity, whereas \(xu\) does not. Conversely if all such moves are already present in the degree, \(D_x\) preserves the degree subspace and taking weight initials has no effect on it. Cycle through a basis of \(R_1\). In degrees \(d,d+1\) the finitely many cumulative dimensions increase only finitely often. After a full cycle with no increase, all moves hold simultaneously in those degrees. We obtain a \(z\)-stable degree-\(d\) subspace of the same dimension whose upper shadow dimension is no more than that of the original: it lies in the resulting degree-\((d+1)\) submodule space, whose dimension has stayed that of the original upper shadow. All operations and this finite two-degree argument work over \(k\), any characteristic.

For a \(z\)-stable \(U\) in degree \(d\), its upper shadow has dimension \(\dim U+\dim R_1U_d\), where \(U_d\subset M_d\) is the highest base-degree coefficient. The other coefficients are copied by \(z\) and already contain all incoming \(R_1 U_{i-1}\). Let \(C\) be the proposed prefix of dimension \(\dim U\), with \(r_i\) slots at grade \(i\). It is \(z\)-stable by (4). It also has \(r_d\le\dim U_d\). Indeed, writing \(b=\dim U_d\), stability and iterated minimum growth give \(f_{i,d}(\dim U_i)\le b\) for each \(i<d\). If \(b<N_d\), all the corresponding lower-grade slots and the first \(b\) grade-\(d\) slots occur before slot \((d,b+1)\), by (4). Thus \(C\) does not reach that slot. If \(b=N_d\) the bound is automatic, including when \(M_d=0\). Its upper shadow dimension is therefore at most \(\dim U+f_{d,d+1}(b)\le \dim U+\dim R_1U_d\). This proves minimum growth.

Continuity holds as well. The shadow of \(C\) copies all its old slots and adds the first \(f_{d,d+1}(r_d)\) slots of grade \(d+1\). Each selected old slot \((i,k)\) has \(f_{i,d+1}(k)\le f_{d,d+1}(r_d)\), since all \(f_{i,d}(k)\) slots precede it when \(i<d\); the case \(i=d\) is monotonicity. For any unselected old slot \((i,k)\), \(f_{i,d+1}(k)\ge f_{d,d+1}(r_d)\): if \(r_d>0\), the last selected grade-\(d\) slot precedes \((i,k)\), and if \(r_d=0\) the claim is automatic. In these formulas take \(f_{d,d}(k)=k\). By (4) no omitted new slot precedes a selected old slot, and no omitted old slot precedes an included new slot. Hence the enlarged set is a prefix, as required.

## 3. Glue the two infinite flags at the cutoff

Under the index correspondence \((i,k)\leftrightarrow(a-i,N_i+1-k)\) for dual basis slots, (4) for \(M^\vee\) is the exact reverse of (4) for \(M\). Indeed for \(i<j\) the slot dual to \((i,k)\) precedes that dual to \((j,\ell)\) precisely when
\[
 N_i+1-k \le
 N_i-\max\{s:f_{ij}(s)\le\ell-1\},
\]
by (3). This says exactly \(\ell\le f_{ij}(k)\), which means that the original \((j,\ell)\) precedes \((i,k)\). Within a grade reversal is built into the correspondence.

Now take \(M=R\) and \(m=n-1\ge a\). In degrees \(d\le m\), give \(S=R[z]/z^{m+1}\) the infinite forward flags of §2. In degrees \(d\ge a\), give it the annihilator of the infinite flags of \(R^\vee[z]\) at degree \(d'=a+m-d\le m\). The dual space identification pairs the slot \(v_{i,k}z^{d-i}\) with \(v_{i,k}^*z^{m-(d-i)}\); multiplication by \(R_1\) and by \(z\) matches the transpose under this identification, with the cap enforced at both finite ends. When \(a\le d\le m\), every base grade appears in both forward and reflected degrees. The two flags agree by the exact reverse slot order just proved. Each adjacent transition of \(S\) is in one of these two ranges, since \(m\ge a\). Forward transitions have minimum growth and continuity by §2; reflected transitions have them by the same theorem and annihilator duality of §1. The glued flags are spanned by monomials (in the reflected range take the complementary slots of the original basis). Thus they give one Macaulay order on the whole finite extension. This proves the claimed all-field result, including \(m=a\) where the overlap is a single rank.
