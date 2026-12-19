# Singer cycles with nonisomorphic absolute-order intervals

Huang, Lewis and Reiner explicitly asked whether all Singer cycles of a fixed \(\mathrm{GL}_n(\mathbf F_q)\) have isomorphic intervals from the identity in absolute order ([2015 preprint, Question 6.4](https://arxiv.org/pdf/1506.03332#page=21); [2017 journal version, Question 6.4](https://www-users.cse.umn.edu/~reiner/Papers/absgl_journal.pdf#page=23), [DOI](https://doi.org/10.1112/jlms.12013)). The answer is **no**, already in \(\mathrm{GL}_3(\mathbf F_3)\). The original Remark 6.5 distinguishes a Singer cycle from a regular elliptic element that is **not** a Singer cycle; both elements here are Singer cycles. Their Theorem 4.2 gives identical flag numbers for these two intervals. A focused search found no earlier answer with two Singer cycles.

## 1. The two cycles

Use companion matrices
\[
 c_0=\begin{pmatrix}0&0&2\\1&0&1\\0&1&0\end{pmatrix},
 \qquad
 c_1=\begin{pmatrix}0&0&2\\1&0&2\\0&1&1\end{pmatrix}.
\]
Their characteristic polynomials over \(\mathbf F_3\) are \(t^3+2t+1\) and \(t^3+2t^2+t+1\), respectively. Neither has a root in \(\mathbf F_3\), so each matrix acts as multiplication by a generating field element \(\theta\) of \(\mathbf F_{27}\) over \(\mathbf F_3\). The field norm \(\theta^{1+3+9}\) is the determinant \(2\ne1\); hence the multiplicative order is not \(1\) or \(13\). It is not \(2\), as \(\theta\notin\mathbf F_3\). These exhaust the proper divisors of \(26\), proving that both matrices are Singer cycles.

The rank is minimal: for \(n=1\) the interval of any fixed rank is a chain; for \(n=2\) it has endpoints and one antichain of cardinality \(q^2-1\) by Huang–Lewis–Reiner Theorem 4.2. In \(n=3,q=2\) all primitive field exponents in \((\mathbb Z/7)^\times\) are related by the maps \(e\mapsto 2e\) and \(e\mapsto -e\), giving conjugacy or inversion, both of which preserve the interval isomorphism type.

## 2. Canonical incidence matrix

Absolute order is \(g\le h\) if \(\ell(g)+\ell(g^{-1}h)=\ell(h)\), with \(\ell(g)=\operatorname{rank}(g-I)\) in the general linear group. For \(\operatorname{Fix}(c)=0\), [Huang–Lewis–Reiner Proposition 5.2](https://www-users.cse.umn.edu/~reiner/Papers/absgl_journal.pdf#page=21) identifies the interval elements with pairs \((U,W)\) such that \(V=U\oplus W=cU\oplus W\), the rank being \(\dim U\). The element acts by \(c\) on \(U\) and the identity on \(W\). The order is \(U\subseteq U'\) and \(W\supseteq W'\): the same proposition applied to a two-step chain gives necessity and obtains sufficiency from the decomposition \(U\oplus(U'\cap W)\oplus W'\).

For rank one, enumerate each projective point \(u\) and projective covector \(b\) with \(b(u)\ne0\) and \(b(cu)\ne0\); the pair is \((\langle u\rangle,\ker b)\). For rank two, enumerate each projective covector \(a\) and point \(z\) with \(a(z)\ne0\) and \(a(cz)\ne0\); the pair is \((\ker a,\langle cz\rangle)\). The two tests say \(cz\) is in neither \(\ker a\) nor \(c\ker a\). Thus the incidence entry of row \((u,b)\) and column \((a,cz)\) is 1 exactly when \(a(u)=0\) and \(b(cz)=0\). Projective vectors and covectors are represented uniquely by a first nonzero coordinate equal to 1.

The two \(78\)-by-\(78\) integer incidence matrices have respective ranks \(66\) and \(65\) over \(\mathbf F_2\). A poset isomorphism preserves height and permutes rows and columns, so it preserves this rank. This proves the claimed negative answer.

## 3. Exact replay

The following plain JavaScript uses only arithmetic modulo 3 for incidence and bitwise row reduction over \(\mathbf F_2\). Output: `[[78,66],[78,65]]`.

```javascript
const C = [
  [[0,0,2],[1,0,1],[0,1,0]],
  [[0,0,2],[1,0,2],[0,1,1]]
];
const P = [];
for (let i=0;i<3;i++)
  for(let k=0;k<3**(2-i);k++){
    const u=Array(i).fill(0).concat(1);
    for(let j=i+1,m=k;j<3;j++,m=Math.floor(m/3))u.push(m%3);
    P.push(u);
  }
const dot=(u,v)=>u.reduce((s,x,i)=>s+x*v[i],0)%3;
function incidence(c){
  const R=[],S=[];
  for(const u of P){
    const v=c.map(r=>dot(r,u));
    for(const b of P)if(dot(b,u)&&dot(b,v)){
      R.push([u,b]);
      S.push([b,v]);
    }
  }
  return R.map(([u,b])=>S.reduce((m,[a,v],j)=>
    dot(a,u)||dot(b,v)?m:m|(1n<<BigInt(j)),0n));
}
function rank(rows){
  const pivots=Array(rows.length).fill(0n);
  let r=0;
  for(let z of rows)for(let j=rows.length-1;j>=0;j--)
    if(z&(1n<<BigInt(j))){
      if(pivots[j])z^=pivots[j];
      else {pivots[j]=z;r++;break;}
    }
  return r;
}
const out=C.map(c=>{const rows=incidence(c);return [rows.length,rank(rows)];});
if(JSON.stringify(out)!=="[[78,66],[78,65]]")throw Error("unexpected incidence ranks");
console.log(JSON.stringify(out));
```
