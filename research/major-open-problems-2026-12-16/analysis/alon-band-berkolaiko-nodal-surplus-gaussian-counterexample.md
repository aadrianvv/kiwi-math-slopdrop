# A two-port chain refutes the universal Gaussian law for quantum-graph nodal surplus

[Alon, Band and Berkolaiko, *Universality of Nodal Count Distribution in Large Metric Graphs*, arXiv:2106.06096, Conjecture 3.1, (3.1) and (3.4)](https://arxiv.org/pdf/2106.06096#page=5) conjecture a standard Gaussian limit for standardized nodal surplus on every sequence of standard connected metric graphs with first Betti numbers tending to infinity and arbitrary rationally independent lengths. There is a bounded-degree counterexample. The variance of our example still grows linearly; the result does not refute their separate variance-growth assertion (3.2).

For the stronger version with nearly equal lengths, see the [near-equilateral companion](alon-band-berkolaiko-nodal-surplus-near-unit-lengths.md).

**Theorem.** There are connected standard Kirchhoff metric graphs of maximum degree four, with first Betti number \(2m\), and rationally independent edge lengths, whose nodal surplus law satisfies
\[
    \frac{\sigma_m-m}{\sqrt m}
      \ \Longrightarrow\ \tfrac12 N(0,v_a)+\tfrac12 N(0,v_c),
 \qquad
    \frac{\operatorname{Var}\sigma_m}{m}\longrightarrow (v_a+v_c)/2,
                                                                         \tag{1}
\]
where \(v_a>0.37\) and \(0.21<v_c<0.35\). The unequal positive variances yield a nonnormal limit also after standardizing by the actual variance. Here \(N(0,v)\) denotes a centered normal with variance \(v\).

We use the Barra–Gaspard sectional measures exactly as in ABB §3.3, Proposition 6.1 and Lemma 6.7. Earlier work by [the same authors, *Nodal Statistics on Quantum Graphs*, §§4–5](https://arxiv.org/pdf/1709.10413), already develops bridge decomposition and proves binomiality for disjoint simple cycles. ABB Remark 3.5 also mentions concatenation of small graphs. ABB already observe after their Lemma 3.9 that uniform extremal Gaussianity together with asymptotically matching extremal variances is necessary and sufficient (they omit the necessary-direction lower bound). The new feature here is an explicit fixed asymmetric genus-two block with certified different surplus variances from its two ports; concatenation realizes the variance mismatch at linear scale, so ABB's exact convex combination of edge sections mixes rather than averages two normal laws. Targeted priority searches for a quantum-graph counterexample via asymmetric bridge chains and long terminal edges located no such result. This is not the distinct model of random magnetic signings of discrete graphs.

## 1. Terminal sections and an independent Cauchy load at a bridge

For a graph with all edges nonloops, use ABB's notation \(W_e\) for the extremal surplus law associated to edge \(e\). Their Proposition 6.1, (6.5), says that the surplus law for rationally independent positive lengths is exactly \(\sum_e \ell_e W_e/\sum_e\ell_e\). Their Lemma 6.7, (6.12), says that under the normalized generic section for \(W_e\), the phases of all edges other than \(e\) are independent uniform angles modulo \(2\pi\). For the specific terminal sections below we will also show that their nodal surplus does not depend on the choice of the terminal phase over the other phases.

For phases \(\theta_e=k\ell_e\pmod{2\pi}\) at an eigenvalue \(k^2\), assume for now that no sine denominator vanishes, the eigenvalue is simple and the eigenfunction is nonzero at every vertex. The vertex data \(u\) are in the kernel of the real symmetric matrix \(M\) with \(-\cot\theta_e\) added at each endpoint's diagonal of edge \(e=xy\), and \(\csc\theta_e\) added at \(xy,yx\). With \(b_e={\bf1}_{u_xu_y\sin\theta_e<0}\), the surplus is
\[
           \sigma=\sum_e b_e-n_+(M),                                    \tag{2}
\]
where \(n_+\) is the number of positive eigenvalues. Indeed, the number of interior edge zeros equals \(\lfloor k\ell_e/\pi\rfloor+b_e\) by alternation and endpoint sign. Conditional on vertex values, extend along edges by the unique solutions of \(-u''=k^2u\). These extensions and the edgewise Dirichlet functions are orthogonal for the quadratic form of \(-\Delta-k^2\); the value of the form on extensions is \(-k u^\mathsf T M u\). Thus the number of eigenvalues strictly below \(k^2\) is the total of the floors plus \(n_+(M)\), giving (2). One may also apply this calculation to phases directly by realizing them as positive metric lengths at energy 1. When the minor deleting the root is invertible, \(n_+(M)\) equals the positive index of that minor, since the scalar root Schur complement vanishes on the secular equation.

Consider a bridge from an upstream vertex \(x\) to a downstream root \(y\), with angle \(\theta\). After eliminating the remaining downstream vertices, let \(F\) be the effective diagonal at \(y\) of the downstream graph (not including this bridge). The \(y\)-block pivot after adding the bridge is \(F-\cot\theta\). The ratio \(u_y/u_x=\csc\theta/(\cot\theta-F)\) shows that the bridge extra zero indicator equals \({\bf1}_{F-\cot\theta>0}\). This cancels exactly the positive pivot in (2). The remaining contribution at \(x\) is the scalar load
\[
  -\cot\theta+\frac{\csc^2\theta}{\cot\theta-F}
       =\tan(\theta+\arctan F).                                           \tag{3}
\]
Under an independent uniform phase \(\theta\), this load is a standard Cauchy variable independent of all downstream data, including their surplus. A nonmarked terminal edge is the same calculation with \(F=0\) at its leaf. On the marked terminal edge, the final secular equation is \(F_{\rm root}+\tan\theta_e=0\) and the two roots modulo \(2\pi\) give the same surplus by the same bridge cancellation. Thus for \(W_e\) on a terminal edge we can sample all the other phases by independent Haar and evaluate the surplus of the remaining graph, discarding the marked terminal edge itself.

For the chain used below these calculations hold almost surely. The matrices and vertex solutions are rational in real half-angle coordinates wherever defined. The relevant determinants and vertex values are not identically singular: take all nonmarked phases small and positive, so the root-deleted matrix, after multiplying by the common small phase, is near the negative Dirichlet graph Laplacian and all the root-normalized values are near 1. The same argument works for each rooted connected portion used in the eliminations. The required sine and cosine exclusions at the marked leaf hold outside null sets (the rooted Schur complement is not the zero rational function: when all the other phases are small and positive its deleted minor is negative definite and the form on constant vertex values is strictly positive). For an individual block with an independent load its exceptional sets are likewise null, by the same specialization with load near zero. All inertia additions are by real congruence.

## 2. The asymmetric two-port theta

Take the block with vertices \(a,b,c\): edges 1 and 2 straight from \(a\) to \(b\), edge 3 from \(a\) to \(c\), edge 4 from \(c\) to \(b\). The ports are \(a,c\). At the incoming port normalize the vertex value to 1. At the other port add a standard Cauchy load \(X\) to the diagonal. Four phases of the block are independent uniform. In (2) keep the block edges only and use the positive index of the two-by-two minor obtained by deleting the incoming port, with the load present. Denote the resulting surplus by \(\sigma_a\) or \(\sigma_c\) depending on the incoming port.

Each block variable takes values in \(\{0,1,2\}\). One can infer this from the standard nodal surplus bound on the same block with two terminal edges: realize the given load by one terminal phase, and tune the other terminal phase to make the secular equation hold. Both terminal contributions cancel as in (3). Alternatively, for any choice of nonzero vertex values solving the equations away from the incoming port, choose its diagonal to annihilate that vector; after conjugation by the diagonal of the vertex values the negative of the resulting matrix is the signed graph Laplacian with edge weights \(u_xu_y\csc\theta_e\). On deleting the incoming port the Laplacian form is the restriction of the diagonal edge form to the cut subspace of codimension two. Their negative inertia difference is between 0 and 2 and equals (2) for the block. Negating the phases and the load preserves their law and the vertex ratios but reverses the signs of all sine factors and of the minor. Thus \(\sigma_a,\sigma_c\) are both symmetric about 1. In particular their variances \(v_a,v_c\) are exactly \(\Pr(\sigma_a\ne 1),\Pr(\sigma_c\ne1)\).

We next give explicit scalar integrals showing these probabilities are different. Write each \(\theta_i\) modulo \(\pi\) in \((0,\pi)\), put \(t_i=\cot\theta_i\) and \(h_i=\epsilon_i\sqrt{1+t_i^2}\), with \(h_i\) retaining the signed cosecant. Thus \(t_i\) are independent standard Cauchy and the signs \(\epsilon_i\) are independent and fair. Gauge signs at the vertices so \(h_3,h_4>0\); the direct-edge signs \(\epsilon_1,\epsilon_2\) are still independent and fair and do not affect \(t_i\). Let
\[
  A=t_1+t_2,\qquad B=h_1+h_2,\qquad \epsilon=\epsilon_1\epsilon_2.
\]
The exceptional case \(B=0\) has probability zero.

For transparency, the conditional parity calculation comes first. Let \(S\) be the loaded port and \(T=b\). After deleting the incoming port the minor is
\(\begin{pmatrix} L+X&D\\ D&C\end{pmatrix}\), where \(e_S,e_T\) are the two entries connecting the incoming port to \(S,T\). Define \(a_*=D^2/C-L,\ b_*=D e_S/e_T-L,\ Q=D e_T-C e_S\). The determinant is \(C(X-a_*)\), and the two vertex ratios are \(Q/\det\) and \(-e_T(X-b_*)/\det\). Counting the edge indicators modulo two uses only the two odd-degree vertices \(a,b\): the parity of the edge sum is the sign \(\epsilon\operatorname{sgn}(u_a u_b)\); the parity of the positive index of the two-by-two minor is the sign of its determinant. Thus:
- For incoming \(a\), \(D=h_4,\ e_S=h_3,\ e_T=B,\ L=-t_3-t_4\), and \((-1)^{\sigma_a}=\epsilon\operatorname{sgn}(-B(X-b_*))\) with \(b_*=t_3+t_4+h_3h_4/B\). Averaging over \(X\) gives conditional probability of even surplus \(1/2+(\epsilon/\pi)\operatorname{sgn}(B)\arctan b_*\).
- For incoming \(c\), \(D=B,\ e_S=h_3,\ e_T=h_4,\ L=-A-t_3,\ C=-A-t_4\). In this case the parity is
\[
 (-1)^{\sigma_c}
   =\epsilon\,\operatorname{sgn}(B)\operatorname{sgn}(b_*-a_*)
          \operatorname{sgn}\frac{X-b_*}{X-a_*},
 \quad a_*=A+t_3-\frac{B^2}{A+t_4},\qquad
       b_*=A+t_3+B h_3/h_4.
\]
For the sign in this display, use \(b_*-a_*=-D Q/(C e_T)\). The conditional probability of even surplus is therefore
\[
 \frac12+\frac{\epsilon\,\operatorname{sgn}(B)}2
  \left[\operatorname{sgn}(b_*-a_*)-\frac2\pi
                              (\arctan b_*-\arctan a_*)\right].         \tag{4}
\]
Because surplus is 0, 1 or 2, even means noncentral throughout.

## 3. Reduction to monotone integrals

Put \(\varphi(z)=(2/\pi)\arcsin(\min(1,\max(0,z)))\), and let \(U,V\) be independent uniform angles in \((0,\pi/2)\), independent of the other variables. Write
\[
 J(r)=\Pr(\sin U<r\sin V)=\mathbb E\,\varphi(r\sin V),
 \qquad J(r)+J(1/r)=1\quad(r>0).                                      \tag{5}
\]
For \(B_0>0\), define
\[
\begin{split}
 F(B_0)&=\mathbb E_{Y,V}\,\varphi\!\left(
     \frac1{B_0\sqrt{\sin^2 V\,s(Y)^2+\cos^2 V\,s(Y)^{-2}}}\right),
       \quad s(Y)=\frac{|Y|+\sqrt{Y^2+4}}2,\\
 G(A,B_0)&=J\!\left(\frac{\sqrt{1+A^2}}{B_0}\right)
    +\mathbb E_Y\,J\!\left(\frac{\sqrt{1+(Y-A)^2}}{B_0}\right),
\end{split}                                                            \tag{6}
\]
with \(Y\) standard Cauchy.

For the incoming \(a\) expression, reflecting \(\theta_3,\theta_4\mapsto\pi-\theta_3,\pi-\theta_4\) reverses \(t_3+t_4\) but not \(h_3h_4\). Consequently the averaged Cauchy arctangent term without the coefficient \(\epsilon\) is half the probability that
\(|Y-t_3-t_4|<h_3h_4/|B|\).
Multiply by \(\sin\theta_3\sin\theta_4\). Given \(Y,\theta_4\), the expression inside the absolute value becomes
\((Y\sin\theta_4-\cos\theta_4)\sin\theta_3-\sin\theta_4\cos\theta_3\).
Its coefficient norm is \(\sqrt{(Y\sin\theta_4-\cos\theta_4)^2+\sin^2\theta_4}\). Averaging \(\theta_3\) uniform over a length-\(\pi\) interval gives \(\varphi(1/(|B|\text{ coefficient norm}))\). The coefficient norm is the norm of a determinant-one shear applied to a uniform unit vector; the shear's singular values are \(s(Y)\) and \(1/s(Y)\) from the trace \(Y^2+2\) of its Gram matrix. This gives \(F\) in (6), after reducing the period by reflection.

For (4), simultaneous reflection \(t_1,t_2,t_3,t_4\mapsto-t_1,-t_2,-t_3,-t_4\) keeps the cosecants and \(\epsilon\) fixed. The \(\arctan a_*\) term then averages to zero. For \(b_*\) the same pairing leaves half the probability that
\(|Y-A-t_3|<|B|h_3/h_4\). Multiplying by \(\sin\theta_3\), then averaging the two angles, gives \(J(|B|/\sqrt{1+(Y-A)^2})\): the expression on the left becomes \(|(Y-A)\sin\theta_3-\cos\theta_3|\), with coefficient norm \(\sqrt{1+(Y-A)^2}\), and the right becomes \(|B|\sin\theta_4\). In the sign term of (4), use \(b_*-a_*=B(h_3/h_4+B/(A+t_4))\); after pairing the two reflected samples, \(\operatorname{sgn}(B)\operatorname{sgn}(b_*-a_*)\) averages to the indicator of
\(|A\sin\theta_4+\cos\theta_4|>|B|\sin\theta_3\).
Its angle average for fixed \(A,B\) is \(J(\sqrt{1+A^2}/|B|)\). These pairings can be made inside the full expectation; the \(b_*\) pairing is not asserted pointwise for an unpaired fixed \(A\). Applying \(J(r)+J(1/r)=1\) and \(\mathbb E\epsilon=0\) gives the displayed \(G\).

Specifically, write \(H_i=\sqrt{1+t_i^2}\), \(B_+=H_1+H_2\), \(B_-=|H_1-H_2|\). Equal direct signs have \(\epsilon=1,|B|=B_+\); opposite signs have \(\epsilon=-1,|B|=B_-\), and the two cases each occur with probability \(1/2\) independently of the \(t_i\). We have proved the exact formulas
\[
 \begin{split}
 v_a&=\tfrac12+\tfrac14\mathbb E[F(B_+)-F(B_-)],\\
 v_c&=\tfrac12+\tfrac14\mathbb E[G(A,B_+)-G(A,B_-)].
 \end{split}                                                          \tag{7}
\]
Use the limits \(F(0)=1,G(A,0)=2\), with both zero at \(B_0=\infty\) for fixed \(A\). \(F,G\) are decreasing in \(B_0\). \(G\) is even and nondecreasing in \(|A|\): its second term has that monotonicity because \(|Y-A|\) increases stochastically with \(|A|\) for the symmetric unimodal Cauchy density. Indeed, differentiate \(\Pr(|Y-A|\le z)\) in \(A>0\) and use \(f(A+z)\le f(A-z)\).

### A deterministic strict certificate

The exact numerical inequalities used here are
\[
 v_a>0.37,\qquad 0.21<v_c<0.35.                                       \tag{8}
\]
Here are rigorous integration and arithmetic details; the standalone replay below returns containing intervals approximately \([.373078,.409491]\) and \([.219696,.336377]\). There is no statistical error in these bounds.

For a function on \([0,1]\) of total variation \(V_0\), its normalized midpoint rule with \(n\) equal intervals has error at most \(V_0/(2n)\): in each half interval compare values to the midpoint using the variation on that half, and integrate. For \(J\) the angle integrand is monotone of variation at most 1. Tabulate it for \(r=j/1024\) from 0 to 1 using 128 angle midpoints and use monotonicity and (5) for other arguments. In \(F\), write \(|Y|=\tan(\pi u/2)\), \(V=\pi v/2\) with independent uniform \(u,v\in(0,1)\). For fixed \(u\) the integrand is monotone in \(v\). For fixed \(v\) it is unimodal in \(u\): \(s\) increases, and \(s^2\sin^2 V+s^{-2}\cos^2 V\) has at most one minimum. Thus a \(96^2\) product midpoint grid has error at most \(3/(2\cdot96)\), uniformly in \(B_0\). Tabulate \(F\) on \((33/32)^j\) for \(-192\le j\le192\); monotonicity controls all other arguments. For the second term of \(G\), parametrize \(Y=\tan(\pi(u-1/2))\); the integrand decreases then increases as \(Y\) crosses \(A\), so 128 midpoints have error at most \(1/128\). These error bounds apply independent of the width of any intervals for arithmetic used in evaluating the sample terms.

For the outer expectation in (7), use 64 equal folded-Cauchy probability intervals for each \(|t_i|\). Conditional on the magnitudes, \(|A|=|t_1+t_2|\) is the sum or the absolute difference with probabilities \(1/2,1/2\). Use the rectangular endpoints and monotonicity for \(F,G\); cells touching infinity use the full respective difference ranges \([-1,0],[-2,0]\). Symmetry permits traversing just half the square with the stated weights. All endpoint intervals are outward-rounded. The inverse-sine values in \(\varphi\) use lower and upper inverse lookup of a 1024-step sine table, not a platform inverse trig evaluation. Sines use 13 Taylor terms on \([0,\pi/2]\) (the next term has modulus less than \(10^{-20}\)), together with the displayed interval for \(\pi\). Arithmetic is IEEE binary64 with the explicit outward padding for each basic operation in the code; all numerical scales here are bounded away from overflow. An approximate square-root candidate is used only with the squared-endpoint checks; the relative factors in those checks exceed the possible two roundings of a normal binary64 product. Inputs to the angle routine may be rational midpoints rounded in the preceding calculation; the interval padding at its input carries those roundings as well. This fully specifies the certified strict separation.

## 4. The two different normal limits and the real length choice

Take \(m\) copies of the block, indexed in order, and put a bridge \(c_i a_{i+1}\) for \(1\le i<m\). At \(a_1,c_m\) add distinct terminal leaf edges \(e_L,e_R\). The graph is connected, has no loops, maximum vertex degree four and Betti number \(2m\). Under \(W_{e_L}\) all phases other than \(e_L\) are independent Haar. The far terminal edge gives an independent Cauchy load in the last block; moving from that block back toward the marked edge, (3) independently regenerates the Cauchy load at each bridge and cancels the bridge surplus. The conditional surplus of each block, given all downstream data, therefore has the same \(\sigma_a\) law and is independent of those data. This proves \(W_{e_L}=\mathcal L(\sigma_a)^{*m}\) exactly. Likewise \(W_{e_R}=\mathcal L(\sigma_c)^{*m}\). Both have mean \(m\) and the variances \(m v_a,m v_c\). There is no conditional independence assumption about adjacent block effective diagonals; the uniform bridge phase and its tan translation provide the independence at each step.

Choose actual rationally independent positive lengths in the open box where the two terminal lengths lie in \((1,1+1/m)\) and each other length lies in \((0,m^{-5})\). Such choices exist by avoiding the countable union of proper rational linear hyperplanes. The two terminal weights in the exact ABB mixture tend to \(1/2\). The remaining total weight is \(O(m^{-4})\). It contributes \(o(1)\) to the weak limit and \(O(m^2 m^{-4})\) to the second moment about \(m\), using \(0\le\sigma\le2m\); every sectional law also has mean \(m\) by ABB (6.7). The classical iid CLT applied separately to the two convolutions yields (1). After dividing by the square root of the actual variance, the fourth moment of the limiting normal mixture exceeds 3, since \(v_a\ne v_c\); in particular the limiting law is not \(N(0,1)\). This provides one sequence of actual rationally independent metrics, not just a failure of a uniform bound for individual fixed graphs.

If simple combinatorial graphs are desired, subdivide one of the two parallel edges in each block, splitting its metric length while leaving the total length fixed. Degree-two Kirchhoff matching does not change the operator on the underlying metric graph. For given independent original totals, generic splits keep the refined list rationally independent and avoid the interior zeros of all originally generic eigenfunctions: the new integer relations are countably many proper affine hyperplanes of split parameters, and the excluded zero locations are countable on each edge. Original nongeneric eigenfunctions cannot become generic after subdivision. Thus the exact same surplus law can also be obtained for simple degree-four graphs. Parallel edges are already allowed in ABB's statement.

### Standalone certificate (JavaScript, no dependencies)

```js
console.log(JSON.stringify((() => {
"use strict";
const e=2**-48, U=x=>x+(Math.abs(x)+1)*e,D=x=>x-(Math.abs(x)+1)*e;
const zero=[0,0],one=[1,1], PI=[D(3.141592653589793),U(3.141592653589793)];
function add(x,y){return [D(x[0]+y[0]),U(x[1]+y[1])]}
function sub(x,y){return [D(x[0]-y[1]),U(x[1]-y[0])]}
function mulp(x,y){return [Math.max(0,D(x[0]*y[0])),U(x[1]*y[1])]}
function divp(x,y){if(!(y[0]>0))throw "zero denom";return [Math.max(0,D(x[0]/y[1])),U(x[1]/y[0])]}
function nonneg(x){return [Math.max(0,x[0]),Math.max(0,x[1])]}
function abs(x){return [Math.max(0,x[0],-x[1]),Math.max(x[1],-x[0])]}
function sq(x){let a=abs(x);return mulp(a,a);}
function sqrtp(x){
 const l=Math.max(0,D(Math.sqrt(x[0]))),u=U(Math.sqrt(x[1]));
 if((l>0&&(l*l)*(1+2**-49)>x[0])||(u*u)*(1-2**-49)<x[1])throw "sqrt check "+JSON.stringify([x,l,u]);
 return [l,u];
}
function prob(x){return [Math.max(0,x[0]),Math.min(1,x[1])]}
function sinfrac(f){
 if(f===0)return zero;if(f===1)return one;
 let x=mulp(PI,[Math.max(0,D(f/2)),U(f/2)]),x2=mulp(x,x),cur=x,sum=x;
 for(let k=1;k<=12;k++){let z=(2*k)*(2*k+1);cur=divp(mulp(cur,x2),[z,z]);sum=k%2?sub(sum,cur):add(sum,cur);}
 return prob(add(sum,[-1e-20,1e-20]));
}
function tanfrac(f){return divp(sinfrac(f),sinfrac(1-f))}
const Q=1024,JG=1024,JN=128,FN=96,GN=128,FG=384,FH=192,N=64;
const Sl=[],Su=[];for(let i=0;i<=Q;i++){let v=sinfrac(i/Q);Sl.push(v[0]);Su.push(v[1]);}
function asinIndexLo(x){if(x<=0)return 0;if(x>=1)return Q;let a=0,b=Q;while(b-a>1){let c=(a+b)>>1;if(Su[c]<=x)a=c;else b=c;}return a;}
function asinIndexHi(x){if(x<=0)return 0;if(x>=1)return Q;let a=0,b=Q;while(b-a>1){let c=(a+b)>>1;if(Sl[c]>=x)b=c;else a=c;}return b;}
const jSin=[];for(let i=0;i<JN;i++)jSin.push(sinfrac((i+.5)/JN));
const jLo=[],jHi=[];
for(let k=0;k<=JG;k++){
 let t=k/JG,s=0,T=0;for(let u of jSin){s+=asinIndexLo(D(t*u[0]));T+=asinIndexHi(U(t*u[1]));}
 jLo.push(Math.max(0,D(s/(Q*JN)-1/(2*JN))));
 jHi.push(Math.min(1,U(T/(Q*JN)+1/(2*JN))));
}
function jBound(x,up){ // x >= 0 is a single exactly representable number
 if(x===0)return 0;
 if(x<=1)return up?jHi[Math.ceil(x*JG)]:jLo[Math.floor(x*JG)];
 if(up){let a=Math.max(0,D(1/x));return Math.min(1,U(1-jLo[Math.floor(a*JG)]));}
 let a=Math.min(1,U(1/x));return Math.max(0,D(1-jHi[Math.ceil(a*JG)]));
}
const fSin=[],fCos=[],fGrid=Array(FG+1),fLo=[],fHi=[],RRl=[],RRu=[];
for(let i=0;i<FN;i++){let a=(i+.5)/FN;fSin.push(sq(sinfrac(a)));fCos.push(sq(sinfrac(1-a)));}
for(let i=0;i<FN;i++){
 let y=tanfrac((i+.5)/FN);
 let s2=sq(mulp(add(sqrtp(add([4,4],sq(y))),y),[.5,.5]));
 for(let j=0;j<FN;j++){
  let inv=divp(one,sqrtp(add(mulp(fSin[j],s2),divp(fCos[j],s2))));
  RRl.push(inv[0]);RRu.push(inv[1]);
 }
}
fGrid[FH]=one;let fac=[33/32,33/32];
for(let i=FH+1;i<=FG;i++)fGrid[i]=mulp(fGrid[i-1],fac);
for(let i=FH-1;i>=0;i--)fGrid[i]=divp(fGrid[i+1],fac);
for(let i=0;i<=FG;i++){
 let a=0,b=0,x=fGrid[i][0],z=fGrid[i][1];for(let j=0;j<RRl.length;j++){
  a+=asinIndexLo(D(RRl[j]/z));b+=asinIndexHi(U(RRu[j]/x));
 }
 // Absolute midpoint error of product quadrature <= 3/(2FN).
 fLo.push(Math.max(0,D(a/(RRl.length*Q)-U(3/(2*FN)))));
 fHi.push(Math.min(1,U(b/(RRl.length*Q)+U(3/(2*FN)))));
}
function fBound(b,up){
 if(b===0)return 1;if(b===Infinity)return 0;
 if(up){if(b<fGrid[0][1])return 1;if(b>=fGrid[FG][1])return fHi[FG];let a=0,z=FG;
  while(z-a>1){let m=(a+z)>>1;if(fGrid[m][1]<=b)a=m;else z=m;}return fHi[a];}
 if(b>fGrid[FG][0])return 0;if(b<=fGrid[0][0])return fLo[0];let a=0,z=FG;
 while(z-a>1){let m=(a+z)>>1;if(fGrid[m][0]>=b)z=m;else a=m;}return fLo[z];
}
const Y=[];for(let i=0;i<GN;i++){let u=(i+.5)/GN-.5,y=tanfrac(2*Math.abs(u));Y.push(u>0?y:[-y[1],-y[0]]);}
function gBound(A,B,up){
 if(B===0)return 2;if(B===Infinity)return 0;
 function Jof(m){let x=divp(sqrtp(add(one,sq(m))),[B,B]);return jBound(up?x[1]:x[0],up);}
 let a=[A,A],s=0;for(let y of Y)s=up?U(s+Jof(sub(y,a))):D(s+Jof(sub(y,a)));
 return up?Math.min(2,U(Jof(a)+Math.min(1,U(s/GN+1/GN)))):Math.max(0,D(Jof(a)+Math.max(0,D(s/GN-1/GN))));
}
let t=[],c=[];for(let i=0;i<N;i++){let a=tanfrac(i/N);t.push(a);c.push(sqrtp(add(one,sq(a))));}
const h=[zero,zero]; // signed expectations of the differences for A and C
function accum(j,a,b,w){h[j]=add(h[j],mulpSigned([a,b],w));}
function mulpSigned(x,w){return [D(x[0]*w),U(x[1]*w)]}
for(let i=0;i<N;i++)for(let j=0;j<=i;j++){
 let w=(i===j?1:2)/(N*N);
 if(i===N-1){accum(0,-1,0,w);accum(1,-2,0,w);continue;}
 let bpl=add(c[i],c[j])[0],bph=add(c[i+1],c[j+1])[1],bml=nonneg(sub(c[i],c[j+1]))[0],bmh=nonneg(sub(c[i+1],c[j]))[1];
 accum(0,D(fBound(bph,false)-fBound(bml,true)),U(fBound(bpl,true)-fBound(bmh,false)),w);
 for(let sg=0;sg<2;sg++){
  let al=sg?nonneg(sub(t[i],t[j+1]))[0]:add(t[i],t[j])[0],ah=sg?sub(t[i+1],t[j])[1]:add(t[i+1],t[j+1])[1];
  accum(1,D(gBound(al,bph,false)-gBound(ah,bml,true)),U(gBound(ah,bpl,true)-gBound(al,bmh,false)),w/2);
 }
}
const ans=h.map(x=>add([.5,.5],mulpSigned(x,.25)));
if(!(ans[0][0]>.37&&ans[1][0]>.21&&ans[1][1]<.35))throw new Error(JSON.stringify(ans));
return ans;
})()));
```