# A projected, flip-compatible semigroup and the lower column packet

This is an auxiliary exact representation lemma for the bounded-index Bessenrodt–Bowman 10.3 program. It is not a complete bounded-index coverage proof.

Work over \(\mathbb C\). Put \(A=\mathbb C^L\), with ordered basis \(e_1,\ldots,e_L\), and realize \(S^\lambda\) as the highest-weight space of weight \(\lambda\) in \(A^{\otimes |\lambda|}\) (equivalently the span of the ordinary column-alternating words). Pair the two word alphabets. If \(E\subseteq A\otimes A\) is spanned by a collection of pair letters and is invariant under exchange of the alphabets, denote by \(W_E(\lambda)\) the image of \(S^\lambda\otimes S^\lambda\) under projecting each paired position onto \(E\). This is an \(S_{|\lambda|}\)-module with commuting flip, for the same word projection as [OpenAI, *Universal Tensor Squares for Symmetric Groups*, Lemma 5.1](https://mathcommunity.github.io/oai-math-revised/papers/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf#page=16) on any chosen packet. That lemma's global projection is itself flip-equivariant: the output on a pair \((a,b)\) is \(a+b-1\), unchanged by flip, and both layers use the same packet positions.

**Projected semigroup.** If \(W_E(\lambda)\) supplies \(\mu\) in flip sign \(\varepsilon\) and \(W_E(\lambda')\) supplies \(\mu'\) in sign \(\varepsilon'\), then \(W_E(\lambda+\lambda')\) supplies \(\mu+\mu'\) in sign \(\varepsilon\varepsilon'\). Here \(+\) denotes componentwise addition of parts, not conjugation.

**Proof.** By simultaneous Schur–Weyl, take a highest-weight vector of weights \((\lambda,\lambda,\mu)\) in \(\operatorname{Sym}^{|\lambda|}(A\otimes A\otimes B)\), where the third ordered space is large enough, with flip \(\varepsilon\). The symmetric tensor is equivalently the diagonal permutation invariant in the triple tensor model, and the weight conditions in each of the three alphabets are the Specht highest-weight spaces. Under this identification the local word projection is precisely the degree component of the algebra map
\[
  \operatorname{Sym}(A\otimes A\otimes B)\longrightarrow
  \operatorname{Sym}(E\otimes B)
\]
induced by the linear letter projection in the first two factors. It acts identically on the \(B\) word factor. Taking invariants of the finite diagonal permutation group is exact, so if \(W_E(\lambda)\) contains the claimed eigentype, a vector can be chosen with nonzero image in this algebra. Conversely a nonzero image of such a highest-weight vector is exactly a surviving multiplicity. For the other source choose an analogous vector. Multiply the two ambient highest-weight vectors: weights add and flip signs multiply. Their projections multiply as well, and both images are nonzero in the polynomial algebra \(\operatorname{Sym}(E\otimes B)\), an integral domain. No equivariance of \(E\) under either ambient Borel is needed. This proves the assertion. \(\square\)

## The staircase inside the bounded alphabet

Let \(E_k\) be the span of letters \((a,b)\) with \(a+b-1\le k\). On the positions of the Ferrers staircase \(\rho_k\), the coordinate pair word giving \((i,j)\) at cell \((i,j)\) has staircase content in both layers and survives projection to \(E_k\). Apply [the sign-twisted coordinate-line description, Lemma 5.2 in the same paper](https://mathcommunity.github.io/oai-math-revised/papers/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf#page=17) in both layers. The dual orbit of this surviving coordinate line contains the row-alternating polytabloid paired with the column-alternating one. The two intertwiners are the same in both layers; hence their tensor product commutes with flip and the two representation-theoretic sign twists cancel. This identifies the flip-stable orbit with the cyclic staircase module \(W_k\).

The reflected-row description of \(W_k\) used in [the signed staircase proof](kronecker-refined-all.md) gives the same orbit: a cell in row \(i\) and column \(j\) has reflected column \(k+2-i-j\), and the ordered pairs of original/reflected columns run exactly once through all \((a,b)\) with \(a+b\le k+1\). This is exactly the same column-block incidence as row/column pairing in the Ferrers diagram, up to relabeling and an overall scalar. Taking duals preserves the flip signs and irreducible symmetric-group labels. It follows that \(W_{E_k}(\rho_k)\) supplies all the **cyclic** signed types, not automatically the complete ambient staircase square. In particular the cyclic theorem for \(k\ge8\) supplies both signs above two rows except at sign and possibly the critical hook \((k,1^{N_k-k})\). The latter's ambient proof does not enter this lemma.

For small \(k\), one uniform guaranteed double type is \((2,1^{N_k-2})\) when \(k\ge4\), \(N_k=k(k+1)/2\). Indeed the \(j=2\) packet construction in §2 of the signed staircase note selects trivial on the merged first two columns (size \(2k-1\)), the middle packet modules of sizes \(k-2,\ldots,3\), and \((2,1)\) on the last two columns. The transpose \((N_k-1,1)\) contains \((2,1)\) with skew remainder one row of length \(N_k-3\), supplying the other factors via Young's rule. No small-\(k\) uniform numerical estimate is required.

## Consequence for the bottom component

In the candidate source of the OpenAI band/balance proof, let \(b=\lfloor r/2\rfloor,\ s=1+(r\bmod2)\). The column packet
\[
 C_k=(1^s,2^{b+1},3,4,\ldots,k)
\]
(in column-size notation, sorted) is the Ferrers partition \(\rho_k+(b+s-1,b)\), with zeros omitted. For \(k\ge3\), the full square on the short two-row partition \((b+s-1,b)\) uses letters \(1,2\) only in each layer, so its outputs already lie in \([1,3]\subseteq[1,k]\). Thus if \(\mu\) is a cyclic double type for \(\rho_k\) and \(\eta\) is any ordinary constituent of the short square, the bottom packet projected to \(E_k\) supplies \(\mu+\eta\) in **both** flip signs. The columns of the supplied label are the sorted union of the columns of \(\mu,\eta\). The ordinary two-row support of \(\eta\) is explicit by [Bessenrodt–Bowman, Theorems 7.8 and 7.11](https://arxiv.org/pdf/2202.03066#page=28): at \(s=1\) either at most four even rows, or four odd rows; at \(s=2\) every target of height at most four. The size-zero case is understood as a one-dimensional trivial module.

This gives a flexible double-signed bottom packet without needing to make the staircase sign representation itself doubly supported. It can be combined with independent middle and top packets by the flip-compatible output-separation lemma.


## Small cyclic base

For \(\rho_3=(3,2,1)\) the cyclic module supplies both signs on the six labels
\[
 (4,1,1),\ (3,3),\ (3,2,1),\ (3,1,1,1),\ (2,2,1,1),\ (2,1,1,1,1).
\]
Here is a short exact character-projector verification, also used to seed the bounded index-10 profile test. If \(u=e_p\otimes e_q\) is the cyclic generator in the row-tabloid realization, the central idempotent on type \(\lambda\) is \(d_\lambda/6!\) times the character-weighted diagonal group sum. A positive value of the unnormalized quantity
\[
 \sum_{g\in S_6}\chi^\lambda(g)\langle u,g(1\pm F)u\rangle
\]
is therefore exactly a nonzero projection to the requested cyclic signed type. The two unnormalized values for the six labels in the displayed order are \((540,1680),(270,540),(2142,1230),(900,2760),(1530,2520),(2070,2700)\). The replay below evaluates the characters by direct skew-shape Murnaghan–Nakayama and the matrix coefficients as finite sums of row tabloids. The values in this low-dimensional check do not require any ambient-square-to-cyclic inference.

```python

import itertools, functools, math
@functools.cache
def parts(n,k):
 if n==0:return ((),)
 return tuple((j,)+r for j in range(min(n,k),0,-1) for r in parts(n-j,j))
@functools.cache
def ch(a,p):
 if not p:return 1
 v=0
 for b in parts(sum(a)-p[0],sum(a)-p[0]):
  if len(b)>len(a) or any(t>a[i] for i,t in enumerate(b)):continue
  rows=[]
  for i,t in enumerate(a):
   s=b[i] if i<len(b) else 0
   if s<t:rows.append((i,s+1,t))
  if any(v!=u+1 or min(i,j)!=max(k,l) for (u,k,i),(v,l,j) in zip(rows,rows[1:])):continue
  v+=(-1)**(len(rows)-1)*ch(b,p[1:])
 return v
def perm_sign(p):
 return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def polytabloid(shape,reflection):
 n=sum(shape)
 cells=[(i,j) for i,length in enumerate(shape) for j in range(length)]
 loc={s:i for i,s in enumerate(cells)}
 cols=[[loc[(i,shape[i]-1-j if reflection else j)] for i,b in enumerate(shape) if j<b] for j in range(shape[0])]
 col_perm=[list((p,perm_sign(p)) for p in itertools.permutations(range(len(c)))) for c in cols]
 d={}
 for v in itertools.product(*col_perm):
  a=[None]*n
  for c,(p,s) in zip(cols,v):
   for j,l in enumerate(p):
    a[c[l]]=j
  a=tuple(a)
  assert a not in d
  d[a]=math.prod(s for _,s in v)
 return d
def ct(sig):
 n=len(sig); used=set();l=[]
 for i in range(n):
  if i not in used:
   j,t=i,0
   while j not in used:
    used.add(j); t+=1; j=sig[j]
   l.append(t)
 return tuple(sorted(l,reverse=True))
def inner(Q,sig,R):
 return sum(s*Q.get(tuple(word[j] for j in sig),0) for word,s in R.items())
def calc(shape):
 n=sum(shape);p=polytabloid(shape,0);q=polytabloid(shape,1)
 kp={};kf={}
 for g in itertools.permutations(range(n)):
  a=ct(g)
  kp[a]=kp.get(a,0)+inner(p,g,p)*inner(q,g,q)
  kf[a]=kf.get(a,0)+inner(p,g,q)*inner(q,g,p)
 for l in parts(n,n):
  O=sum(ch(l,a)*w for a,w in kp.items());F=sum(ch(l,a)*w for a,w in kf.items())
  print(l,O+F,O-F)
calc((3,2,1))

```
