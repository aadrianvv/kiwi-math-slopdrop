# Exact dimension of the finite truncated-Toeplitz unitary model locus

Research proof, 17 December 2026. Both the rank induction and exact modular certificates have been independently checked.

**Theorem.** Let \(\mathcal T_n\subset \operatorname{Sym}_n(\mathbb C)\) be the set of complex symmetric matrices unitarily equivalent to a single truncated Toeplitz operator on an \(n\)-dimensional Hardy model space. This set is real semialgebraic, and for every \(n\ge2\)
\[
 \dim_{\mathbb R}\mathcal T_n=
 \min\left\{n(n+1),\ \frac{n(n-1)}2+6n-7\right\}. \tag{1}
\]
The locus has nonempty interior exactly up to dimension \(7\); for \(n\ge8\), a dense open set of irreducible complex symmetric matrices is not unitarily equivalent even to a direct sum of truncated Toeplitz operators. In dimensions \(2,\ldots,7\) the statement is only a nonempty interior assertion, not density or universality.

The representation question is [Garcia–Poore–Ross, Questions 1–3, particularly Question 3](https://arxiv.org/abs/1012.4820) and [Garcia, 2012](https://link.springer.com/article/10.1007/s00020-011-1931-y) (use the explicit [Garcia–Ross survey, §9](https://facultystaff.richmond.edu/~wross/pdf/rptto.pdf#page=28) for the irreducible form). The important prior step is [O'Loughlin, arXiv:2607.14019v2](https://arxiv.org/abs/2607.14019), Proposition 4.6 and Theorem 4.3: an upper bound \(n(n-1)/2+7n-6\) for the larger skew-rank-two locus, implying generic nonrepresentation for \(n\ge10\). The present theorem uses the exact model locus and gives both bounds at every size. It does not claim a first counterexample without a dimension restriction, and does not change O'Loughlin's result on complex orthogonal similarity.

## 1. Exact real Clark parametrization

Let \(D=\operatorname{diag}(t_1,\ldots,t_n)\) with pairwise distinct \(t_i\in\mathbb R\), \(u\in(0,\infty)^n\), \(z,a\in\mathbb C^n\), and define the symmetric matrix \(A\) by
\[
 A_{ii}=a_i,\qquad A_{ij}=u_i u_j\frac{z_i-z_j}{t_i-t_j}\quad(i\ne j).
 \tag{2}
\]
Then \(\mathcal T_n\) consists exactly of \(OAO^{T}\) for \(O\in O(n,\mathbb R)\) and these parameters. Equivalently, \(A\) satisfies \([D,A]=x u^T-u x^T\) for \(x_i=u_i z_i\). The entries in (2) are real rational in the real and imaginary parameters, hence the parameter image is semialgebraic by Tarski–Seidenberg.

Here are the model-space details. A finite Blaschke product \(B\) of degree \(n\) can be taken to satisfy \(B(0)=0\) by the Crofoot unitary, which carries the whole TTO space spatially to the new one; see [Garcia–Ross, §7.1](https://facultystaff.richmond.edu/~wross/pdf/rptto.pdf#page=21). We may also rotate the output so the chosen Clark value is \(1\) and its fiber avoids the geometric point \(1\in\mathbb T\). Let \(U\) be its Clark unitary, and \(\zeta_i\) its \(n\) distinct eigenvalues, with Clark masses \(\mu_i>0\), \(\sum_i\mu_i=1\). In the conjugation-real orthonormal Clark basis \(e_i=\zeta_i^{-1/2}\sqrt{\mu_i}\,k_{\zeta_i}\), canonical conjugation is ordinary coordinate conjugation, \(U=\operatorname{diag}\zeta_i\), and the constant \(1=k_0\) has coordinates \(v_i=\zeta_i^{1/2}\sqrt{\mu_i}\). Indeed \(C_B k_{\zeta_i}=\bar\zeta_i k_{\zeta_i}\), and \(\langle 1,k_{\zeta_i}\rangle=1\). The relative phases obey \(\zeta_i\bar v_i=v_i\).

By [Sarason, Theorem 4.1](https://files.ele-math.com/articles/oam-01-29.pdf#page=10), \(A\) is a TTO exactly when \(A-S_B A S_B^*\) has the form \(r v^*+v s^*\). Replacing \(S_B\) by \(U\) preserves the condition because \(U-S_B\) has range \(\mathbb Cv\), and the difference \(U A U^*-S_B A S_B^*\) has the same row/column form. In a canonical-real basis a TTO is symmetric. Multiplying the condition by \(U\) and using \(\bar v_i\zeta_i=v_i\), the vanishing diagonal of the commutator gives \( [U,A]=Xv^T-vX^T \) for some \(X\in\mathbb C^n\), and conversely that commutator implies the condition. Write \(\zeta_i=(t_i-i)/(t_i+i)\) and choose \(\zeta_i^{1/2}=(t_i-i)/\sqrt{1+t_i^2}\). Then
\[
 \frac{v_i v_j}{\zeta_i-\zeta_j}
 = \frac{\sqrt{\mu_i\mu_j}\sqrt{1+t_i^2}\sqrt{1+t_j^2}}{2i(t_i-t_j)}.
\]
Use \(u_i=\sqrt{\mu_i}\sqrt{1+t_i^2}\) and absorb \(1/(2i)\) into \(X_i/v_i\). This gives (2). Conversely any distinct \(t_i\) and positive \(u_i\) give the probability masses proportional to \(u_i^2/(1+t_i^2)\); the common scale is absorbed into \(z\). They are realized by the finite Blaschke product \(B=(H-1)/(H+1)\), \(H(w)=\sum_i\mu_i(\zeta_i+w)/(\zeta_i-w)\). This rational function has unit boundary modulus away from its removable boundary poles, degree \(n\) (its Clark fiber at \(1\) has the \(n\) distinct \(\zeta_i\), and rational degree is at most \(n\)), and \(B(0)=0\). The preceding commutator equivalence then realizes every \(a,z\).

Finally, unitarily similar complex symmetric matrices are similar by a real orthogonal matrix, as in O'Loughlin v2, Lemma 3.2 and Theorem 6.2. One proof: if \(C,J\) are the two transferred conjugations implementing complex symmetry for a fixed \(A\), then \(JC\) is a linear unitary commuting with \(A\). Since \(C(JC)C=(JC)^*\), the \(JC\)-eigenspaces are \(C\)-invariant. Choose a unitary square root \(W\) by spectral calculus; it commutes with \(A\), satisfies \(CWC=W^*\), and \(WCW^*=J\). This adjusts the original similarity to commute with coordinate conjugation. Thus (2), allowing real orthogonal similarity, captures the whole locus.

## 2. Seven genuinely independent parameters in each fiber

The smooth rational parameter map \(F_n:(O,t,u,z,a)\mapsto OAO^T\) has real domain dimension \(q_n=n(n-1)/2+6n\). For \(n\ge3\), its kernel at every point contains the following seven independent tangent vectors.

* Two translation parameters in \(z\), and one rescaling \(u\mapsto \gamma u,\ z\mapsto\gamma^{-2}z\).
* Three real projective transformations \(t_i\mapsto (\alpha t_i+\beta)/(\gamma t_i+\delta)\) of positive determinant near the identity. Replace \(u_i\) by \(u_i/(\gamma t_i+\delta)\) and \(z\) by \((\alpha\delta-\beta\gamma)z\), using local choices of positive denominators. They preserve (2); their \(t\) derivatives span the evaluations of \(1,t,t^2\), independent for \(n\ge3\).
* Keep the physical matrix fixed and replace its auxiliary \(D\) in (2) by \(D_\xi=D+\xi u u^T\). The commutator remains \(x_\xi u^T-u x_\xi^T\) since \(A=A^T\). For \(|\xi|\) small, diagonalize \(D_\xi\) with analytic orthonormal eigenvectors and transport \(u,x_\xi,A\) into this moving basis. Positivity of the new \(u_i\) persists, and division gives new \(z_i\). Change \(O\) by the same basis update, so \(F_n\) is fixed. The \(O\)-derivative here is nonzero (each off-diagonal eigenvector derivative is a nonzero signed \(u_i u_j/(t_i-t_j)\)), whereas it vanishes for the previous six directions.

The first three directions are independent by their \(u,z\) coordinates, regardless of whether \(z\) itself is constant. Thus the everywhere differential rank is at most \(q_n-7\); the semialgebraic image has dimension at most that number by smooth semialgebraic rank stratification, or the real analytic rank stratification on these coordinates. For \(n=2\) take the ambient bound, which equals \(q_n-7=6\). The ambient dimension is \(n(n+1)\).

## 3. Full Jacobian witnesses at sizes \(2,\ldots,7\)

The appended exact verifier checks six rational points at \(O=I, t_i=i\) (indices \(0,\ldots,n-1\)); all \(u_i\) are positive. It uses Gaussian elimination modulo the prime \(104729\) for the ordinary derivative columns of (2) and the orthogonal-similarity derivative \([K,A]\) for each elementary real skew \(K=E_{ab}-E_{ba}\). Full row ranks \(6,12,20,30,42,56\) modulo that prime imply full row ranks over \(\mathbb R\): an invertible modular minor is a rational minor with all denominators prime to \(104729\). In particular at \(n=7\) the rank equals \(q_7-7=56\).

## 4. Induction of the maximum differential rank in every size \(n\ge7\)

Assume under (2) there is a size-\(n\) differential of rank \(q_n-7\). We may work at \(O=I\) since conjugating the target by a fixed \(O^T\) preserves the rank. Having an old nonzero minor of that size is an open nonvanishing rational condition on the real parameters. We may choose the old parameters generically within it.

Write the old \(A=B+iC\), with \(B,C\) real symmetric, and \(y_i=\operatorname{Im}z_i\). Append one last entry \(t_*=T\ne t_i,\ u_*=\varepsilon>0,\ z_*=X+iY,\ a_*=\alpha+i\beta\). Let
\[
 w_i=\frac{u_i}{t_i-T},\quad
 v_i=\frac{u_i(y_i-Y)}{t_i-T},\quad
 \widetilde v_i=\frac{u_i(y_i-Y)}{(t_i-T)^2}. \tag{3}
\]
Choose fixed real \(T,Y\) distinct as required or, equivalently, choose them together with the old parameters. For example, on any three distinct \(t_i\), choosing \(y_i-Y=(0,1,1)\) shows \(w,v,\widetilde v\) can be independent. Their independence is a nonempty Zariski-open condition after denominators are cleared. Changing the old imaginary diagonal entries independently changes \(Cw\) by arbitrary vectors because every \(w_i\ne0\). Thus the four vectors
\[
                    w,\quad v,\quad\widetilde v,\quad Cw \tag{4}
\]
have rank four on a nonempty Zariski-open set, which meets any nonempty open old-minor set in the real parameter domain. This uses only that a nonzero polynomial cannot vanish on a nonempty open set (already take \(T\) larger than the largest \(t_i\) in the example, and \(u_i>0\)). Fix old parameters and \(T,Y\) having (4).

Retain \(q_n-7\) independent old Jacobian columns. As \(\varepsilon\to0\) their values tend to the old independent columns supported entirely on the old upper block. Include the two last-diagonal derivatives, giving two independent last-diagonal entries. Include also the \(n\) elementary mixing rotations between the old and new coordinates, and the four derivatives in \(u_*,t_*,\operatorname{Re}z_*,\operatorname{Im}z_*\), rescaling the last three by \(1/\varepsilon\) before taking the limit. These \(n+4\) limit columns are supported entirely on the complex cross block. The mixing rotations give the columns \(((\alpha I-B)b,(\beta I-C)b)\), \(b\in\mathbb R^n\). The other four are of the form
\[
        (v_{\rm R},v),\quad(\widetilde v_{\rm R},\widetilde v),
                   \quad(-w,0),\quad(0,-w), \tag{5}
\]
where the unknown real-part vectors are fixed by the choice of \(X\) and the old real \(z_i\), and do not involve \(\alpha\). This follows by differentiating \(A_{i*}=\varepsilon u_i (z_i-z_*)/(t_i-T)\) directly.

Choose \(\alpha>\|B\|\). Quotient out the \(n\) independent mixing columns by the linear map \((r,s)\mapsto s-(\beta I-C)(\alpha I-B)^{-1}r\) on the real and imaginary cross blocks. As \(\alpha\to+\infty\), the images of the first, second and fourth columns in (5) approach \(v,\widetilde v,-w\), and the image of the third multiplied by \(\alpha\) approaches \((\beta I-C)w\). They are independent by (4). Thus first fix sufficiently large finite \(\alpha\) so all \(n+4\) cross columns are independent, and then choose sufficiently small positive \(\varepsilon\) so all retained/rescaled columns remain independent. This yields rank at least
\[
             (q_n-7)+2+(n+4)=q_{n+1}-7.
\]
(The scalings are only for perturbation limits; each column at positive \(\varepsilon\) is an actual derivative times a nonzero scalar.) This completes the induction.

Combining the lower and upper ranks proves (1); a nonzero minor yields an immersed local image of dimension at least that rank by fixing the other coordinates, which justifies the lower dimension assertion. For dimensions \(n\ge8\) the semialgebraic closure still has smaller dimension than the ambient space, so its complement is open dense. The irreducible symmetric matrices are open dense, for example their complement is given by the existence of a nontrivial common reducing projection for \(A,A^*\), is closed, and has empty interior (a real symmetric matrix with simple eigenvalues and an imaginary symmetric matrix with all off-diagonal entries nonzero in its eigenbasis give irreducibility on a dense set). On an irreducible matrix a direct-sum representation would necessarily have just one summand.

## 5. Exact small-rank replay

Save as a JavaScript file and run with Node. All arithmetic here stays in the exact integer range of Number (even the unmodded product in an entry of (2) has fewer than 53 bits). The six input arrays are in the order \(u,\operatorname{Re}z,\operatorname{Im}z,\operatorname{Re}a,\operatorname{Im}a\).

~~~javascript
"use strict";
const p = 104729;
for (let d=2; d*d<=p; ++d) if (p%d===0) throw Error("not prime");
const m=x=>((x%p)+p)%p;
function inv(a) {
  a=m(a);
  if (!a) throw Error("zero denominator");
  let v=1;
  for(let b=p-2;b;b>>=1,a=m(a*a)) if(b&1) v=m(v*a);
  return v;
}
const data=[
 [[78,246],[180,115],[12,63],[153,98],[21,67]],
 [[52,154,184],[115,36,137],[182,15,184],[228,32,186],[216,157,58]],
 [[27,83,215,183],[121,199,150,80],[11,106,139,245],[60,24,34,19],[107,110,1,161]],
 [[242,77,19,192,88],[90,119,66,230,230],[217,49,107,152,92],[60,210,195,3,175],[92,62,226,231,195]],
 [[94,109,167,216,138,113],[97,58,236,94,192,163],[94,46,188,221,214,43],[157,197,108,207,153,43],[128,142,188,43,216,63]],
 [[6,4,94,132,99,63,45],[166,171,200,132,93,165,121],[140,32,15,247,235,20,142],[128,229,48,185,147,167,99],[78,249,96,88,82,191,220]]
];
function rank(A) {
  let k=0;
  for(let j=0;j<A[0].length&&k<A.length;j++){
    let i=k; while(i<A.length&&!A[i][j]) i++;
    if(i===A.length) continue;
    [A[k],A[i]]=[A[i],A[k]];
    const s=inv(A[k][j]);
    for(let q=j;q<A[0].length;q++) A[k][q]=m(s*A[k][q]);
    for(let l=k+1;l<A.length;l++) if(A[l][j]){
      const t=A[l][j];
      for(let q=j;q<A[0].length;q++) A[l][q]=m(A[l][q]-t*A[k][q]);
    }
    k++;
  }
  return k;
}
for(const [u,zx,zy,ax,ay] of data) {
  const n=u.length, t=Array.from({length:n},(_,i)=>i);
  const W=(i,j)=>m(u[i]*u[j]*inv(t[i]-t[j]));
  const A=[zx,zy].map((z,f)=>t.map(i=>t.map(j=>
    i===j?(f?ay:ax)[i]:m(W(i,j)*(z[i]-z[j])))));
  const cols=[];
  for(let a=0;a<n;a++) for(let b=a+1;b<n;b++)
    cols.push((f,i,j)=>m((i===a?A[f][b][j]:0)-(i===b?A[f][a][j]:0)
                       -(j===b?A[f][i][a]:0)+(j===a?A[f][i][b]:0)));
  for(let l=0;l<n;l++){
    cols.push((f,i,j)=>i===j?0:m(-(Number(i===l)-Number(j===l))*A[f][i][j]*inv(t[i]-t[j])));
    cols.push((f,i,j)=>i===j?0:m(A[f][i][j]*(i===l?inv(u[i]):j===l?inv(u[j]):0)));
    for(const h of [0,1]){
      cols.push((f,i,j)=>f!==h||i===j?0:m((Number(i===l)-Number(j===l))*W(i,j)));
      cols.push((f,i,j)=>f===h&&i===l&&j===l?1:0);
    }
  }
  const rows=[];
  for(const f of [0,1]) for(let i=0;i<n;i++) for(let j=i;j<n;j++)
    rows.push(cols.map(F=>F(f,i,j)));
  const r=rank(rows);
  if(r!==n*(n+1)) throw Error("rank failure at n="+n+", got "+r);
  console.log(n,r);
}
~~~

## Priority and scope

The classical Clark representation already supplies the exact local matrix space for each fixed model, and the semialgebraic observation plus the \(n\ge10\) obstruction are O'Loughlin's. The new conclusions are the exact dimension of the actual unitary model locus at all sizes, including the first size at which generic nonrepresentation occurs, and the all-size rank-induction mechanism. No exact dimension or \(n=8\) threshold overlap was located in targeted public searches. The proof does not identify the minimum size admitting even a single exceptional irreducible counterexample, nor claim that the model locus is dense where it has interior.