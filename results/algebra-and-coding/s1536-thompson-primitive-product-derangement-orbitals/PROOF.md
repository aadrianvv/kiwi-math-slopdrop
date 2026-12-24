# Thompson's missed derangement orbital in primitive product actions

For a transitive permutation group \(G\) on \(\Omega\), form the graph on \(\Omega\) with edge \(a\ne b\) when **no derangement** sends \(a\) to \(b\). The graph is undirected by inversion. Thompson's question from [Kourovka Notebook 8.75 (1982)](https://alglog.org/21tkt.pdf), asking whether this graph is empty for primitive \(G\), was answered negatively by [Peter Müller, Archiv der Mathematik 126 (2026), 551–556](https://doi.org/10.1007/s00013-026-02240-3) using one almost-simple group. His introduction explicitly singles out product type as an unlikely source of counterexamples. We show product action transfers the obstruction, and determine the exact missed graph for every transitive-top product power of his example.

## 1. Transfer and detection for all full-base products

Let \(G\) be transitive on \(\Omega\), and \(G^k\le W\le G\wr P\), with the product action on \(\Omega^k\) for a coordinate-permuting group \(P\). The missed graph of \(W\) is empty **if and only if** that of \(G\) is empty. If the base graph is empty, to send distinct tuples \(\boldsymbol a\) to \(\boldsymbol b\) choose a coordinate where they differ and use a derangement in that coordinate's transporter, completing other coordinates by transitivity. This base element cannot fix any tuple.

Conversely take a missed pair \((\alpha,\beta)\) in \(G\). Put \(H=G_\alpha\) and \(C=Hx\) with \(\alpha^x=\beta\) (right actions). The entire double coset \(D=HxH\) consists of nonderangements: \(h_1xh_2\) is conjugate to \(h_2h_1x\in C\), as also noted in [Müller, Remark 3(b)](https://doi.org/10.1007/s00013-026-02240-3). Consider \(\boldsymbol a=(\alpha,\ldots,\alpha)\), \(\boldsymbol b=(\beta,\alpha,\ldots,\alpha)\). Any element of the full wreath product sending \(\boldsymbol a\) to \(\boldsymbol b\) has exactly one coordinate factor from \(C\) and all others from \(H\), irrespective of its top permutation. A wreath element fixes a tuple iff along each cycle of the top permutation the cyclic product of its coordinate factors fixes some base point: pick a starting coordinate and propagate it along the cycle, checking its value on return. Here every cycle product lies in \(H\) or \(D\), so all fix a base point and the element is not a derangement. Thus this missed pair persists in every subgroup of the wreath product in this action (and transitivity of \(W\) follows when it contains the base).

If \(G\) is faithful primitive nonregular and \(P\) transitive, the full product \(G\wr P\) is primitive. For completeness, any intermediate subgroup \(M\) strictly containing \(H^k\rtimes P\), the stabilizer of \(\alpha^k\), has \(M\cap G^k\) projecting beyond \(H\) in some coordinate. Since \(H\) is maximal, this projection is \(G\), and conjugation by transitive \(P\) makes all projections full. The intersection already contains each coordinate copy of \(H\). Conjugation by lifts of all \(G\) in each projection gives that coordinate's normal closure of \(H\), which is \(G\): \(H\) is maximal, nontrivial and core-free, so not normal. Thus \(M=G^k\rtimes P\). This also gives the standard product-action criterion in the direction needed here.

## 2. Exact missed graph for the Müller example

Use Müller's \(G={}^3D_4(2)\), \(H=\langle s,y\rangle=C_{13}\rtimes C_4\), primitive coset action of degree \(4\,064\,256\), and literal matrices \(x,s,y\) of his Lemma 2.1 and §2.1. He proves \(HxH\) is a missed double coset, and reports in Remark 3(b) that it is the only missed double coset among the nonidentity orbitals. The base missed graph is 13-regular. Indeed \(x\) normalizes \(\langle y\rangle\), since \(y^{-1}xy=x^{-1}\), \(x^2=y^2\), and each has order 4, giving \(x^{-1}yx=y^{-1}\). If \(H\cap x^{-1}Hx\) contains an element of order 13, it must belong to the unique Sylow 13 subgroup both of \(H\) and of its conjugate. Then \(x\) normalizes that Sylow subgroup \(S\), but \(N_G(S)=H\) by maximality of \(H\) and simplicity of \(G\). This contradicts \(x\notin H\). Hence the intersection has order 4 and the missed suborbit has length \(52/4=13\).

For \(C=Hx\), the following two words are derangements:
\[
 g_2=(sx)(syx)\in C^2,\quad |g_2|=28;\qquad
 g_3=(sx)(syx)(sy^2x)\in C^3,\quad |g_3|=14. \tag{1}
\]
Their orders (replayed below) do not divide 52. As \(x^{-1}=x^{-2}x\in C\), the identity belongs to \(C^2\), so \(C^m\) contains a derangement for every \(m\ge2\).

Let the top permutation group be any transitive \(P\) on the \(k\) coordinates, \(k\ge2\). Normalize the starting tuple to \(\alpha^k\) by the base group. If any differing target coordinate is not a missed base pair, an element in the base realizes the target by a derangement. Otherwise all differing coordinates lie in the unique missed suborbit, and the source stabilizer \(H^k\) lets us take their common target value to be \(\beta=\alpha^x\). If there are at least two differing coordinates, choose a top permutation sending one of them to another; its cycle contains \(m\ge2\) differing coordinates. Put identity factors at its nondiffering coordinates and choose the \(m\) factors in \(C\) so their cyclic product is a derangement, possible by (1). Complete arbitrarily on other cycles in the appropriate transporters. That wreath element is a derangement realizing the target. The single differing, missed coordinate is the obstruction from §1. We have proved that the missed graph on \(\Omega^k\) is exactly the **Cartesian power of the base missed graph**, of valency \(13k\), with a single missed orbital since \(P\) is transitive. This gives arbitrarily large primitive actions of product type exhibiting the obstruction. Base uniqueness here is explicitly imported from Müller's reported enumeration, not from the small replay.

## 3. Replaying only the two new order checks

This uses Müller's displayed \(8\times8\) matrices over \(\mathbf F_8\), with \(\omega\) a root of \(\omega^3+\omega+1=0\). Encode coefficients by the three binary digits of \(1,\omega,\omega^2\). The known group order \(211341312\) is used only for inverse powers. The nonidentity entries for the order checks are \(g_2^{14}[1,3]=1,\ g_2^4[1,1]=6,\ g_3^7[1,1]=6,\ g_3^2[1,1]=7\), with one-based indices. The checks at powers 28 and 14, respectively, give the identity.

~~~javascript
const addMul = (a,b) => { let z=0; while (b) {
  if (b&1) z^=a; b>>=1; a<<=1; if (a&8) a^=11;
} return z; };
const I = () => Array.from({length:8},(_,i) =>
  Array.from({length:8},(_,j) => +(i===j)));
const mul = (a,b) => a.map((r,i) => r.map((_,j) =>
  r.reduce((v,z,k) => v^addMul(z,b[k][j]),0)));
const prod = (...xs) => xs.reduce(mul,I());
const pow = (a,n) => { let g=I(); while (n) {
  if (n%2) g=mul(g,a); a=mul(a,a); n=Math.floor(n/2);
} return g; };
const P = (a,n) => pow(a,n<0?211341312+n:n);
const xR=I();
for (const [i,j] of [[1,2],[3,4],[3,5],[3,6],[4,6],[5,6],[7,8]]) xR[i-1][j-1]=1;
const n=[3,1,7,5,4,2,8,6].map(k=>Array.from({length:8},(_,j)=>+(j===k-1)));
const omega=k=>{let r=1;while(k--)r=addMul(r,2);return r;};
const a=mul(xR,n), b=I();
[4,3,3,1,6,4,4,3].forEach((k,i)=>b[i][i]=omega(k));
const x=prod(b,P(prod(P(a,2),P(b,2),a),2),P(b,-2),a,P(b,-2));
const t=prod(P(a,-3),b,P(prod(b,a),2),P(b,-2),P(a,2),b);
const y=prod(P(t,-1),x,t), s=prod(a,P(b,-1),a,b);
const g2=prod(s,x,s,y,x), g3=prod(g2,s,P(y,2),x);
const identity=g=>g.every((r,i)=>r.every((v,j)=>v===+(i===j)));
for (const [g,m] of [[g2,28],[g3,14]])
  if (!identity(P(g,m)) || identity(P(g,m/2)) || identity(P(g,m/7)))
    throw Error('order check failed');
console.log('orders 28 and 14');
~~~

**Priority.** The 1982 existential question already has Müller's 2026 negative answer. The new claims are the type-PA transfer/detection with arbitrary base, the resulting primitive product-action families, and their exact Cartesian missed graph in this example. The standard wreath-product criterion and the cyclic fixed-point test are not novelty claims by themselves. Focused later searches did not locate these product-action conclusions for Thompson's property.

**Dating clarification.** Müller's almost-simple counterexample appeared in his [2023 preprint](https://arxiv.org/abs/2304.08459) before the 2026 journal publication. Neither this appendix nor the product theorem claims his original negative answer as new.
