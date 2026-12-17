# Reflection-symmetrized three-deck reconstruction in all finite abelian groups

Research proof, 17 December 2026. Companion to the cyclic classification. Write \(C_n=\mathbb Z/n\mathbb Z\).

For \(A\subseteq G\) in a finite abelian group, let
\[
 D_A(s,t)=\sum_{x\in G}1_A(x)\bigl(1_A(x+s)1_A(x+t)+1_A(x-s)1_A(x-t)\bigr).
\]
The allowed equivalences are only \(x\mapsto u+x\) and \(x\mapsto u-x\); other group automorphisms are not identified.

**Theorem.** A finite abelian group has the property that \(D_A\) always determines \(A\) up to these equivalences if and only if it is one of:
1. \(C_n\) where \(n\) is prime or \(n\in\{1,4,6,8,9,10,12,14,15,16,22,25\}\);
2. \(C_2^r\) for \(r=2,3,4\), \(C_3^2\), or \(C_5^2\);
3. \(C_4\times C_2\), \(C_6\times C_2\), or \(C_{10}\times C_2\).

The theorem concerns sets and the third deck, not arbitrary weighted functions in composite groups and not exact minimum higher deck orders. In particular there are no new reconstructible groups of order greater than \(25\), apart from cyclic prime order.

## 1. Three reusable reductions

Use the usual Fourier transform on the character group \(\widehat G\). As in the cyclic result, the double transform of \(D_A\) is twice the real part of \(\widehat{1_A}(\chi_1)\widehat{1_A}(\chi_2)\widehat{1_A}(\chi_3)\) on triples of characters summing to zero (writing the character group additively).

**Subgroup inheritance of failure.** If \(A,B\subset H\le G\) have a deck collision in \(H\), their decks in \(G\) still coincide: any offset outside \(H\) gives zero, and otherwise only \(x\in H\) contributes. If they are nonempty, any translation or inversion in \(G\) carrying \(A\) to \(B\) must have translation term in \(H\). Thus a bad subgroup makes \(G\) bad. The same statement holds for ordinary second-deck collisions.

**A full fiber and a chiral partial fiber.** Suppose \(H\le G\) has a proper nonempty subset \(T\) that is not a translate of \(-T\), and \(G/H\) contains \(\bar x\ne-\bar x\). Put \(A=(x+H)\cup T\), \(B=(-x+H)\cup T\). Off \(H^\perp\) the complete fiber contributes zero, so both Fourier transforms equal the transform of \(T\), viewed as depending only on the restriction of characters to \(H\). On \(H^\perp\) the partial contribution is real and the transforms are conjugate. In a zero-sum frequency triple exactly one frequency off \(H^\perp\) is impossible. If two are outside, their product is real since their restrictions to \(H\) are opposite. Therefore mixed triples and triples wholly inside or outside \(H^\perp\) all give equal real bispectra. A dihedral equivalence must preserve the unique partial fiber \(H\), so its translation term belongs to \(H\). Then a translate cannot exchange the two full fibers, and an inversion would make \(T\) equivalent to its inverse.

In a group of odd order at least seven, such a chiral three-set exists: fix \(x\ne0\) and choose \(y\notin\{0,x,-x,2x,x/2\}\). Multiplication by two is bijective, so an inversion \(t-\cdot\) can fix only one site of \(\{0,x,y\}\); if it preserves the set it must fix one site and exchange the other two, precisely among the excluded cases. In \(C_b\) for every \(b\ge6\) the triple \(\{0,1,3\}\) is chiral because its three cyclic gaps are distinct. Also \(\{(0,0),(1,0),(0,1)\}\) is chiral in \(C_4\times C_2\): an inversion fixing all three is impossible because \((1,0)\) has order four, and checking each of the three possible fixed sites shows that its required translation term \(t\) (twice the fixed site) does not exchange the other two.

**Antipodal selectors.** In \(C_2\times H\), let
\(S_C=(\{0\}\times C)\cup(\{1\}\times C^{\mathrm c})\). Its even-parity Fourier sector vanishes except at the trivial character, and the odd sector is \(\widehat{2\,1_C-1}\). Any zero-sum frequency triple with two odd entries has zero product unless the even frequency is trivial, in which case the odd frequencies are opposite. Thus equality of ordinary second decks of \(C,E\subseteq H\) implies equality of the third decks of \(S_C,S_E\), even before symmetrization. A dihedral equivalence of the selectors would require \(C\) to be a translate of \(E,-E,E^{\mathrm c}\) or \(-E^{\mathrm c}\). An ordinary second-deck collision between equal-size, non-equivalent subsets of \(H\) with size different from \(|H|/2\) therefore suffices. The selector lemma is a direct proof in this setting of a known implication: every selector is self-complementary by first-coordinate flip, and [Jan Simon, *Reconstructing Colourings of Finite Groups* (2017), Corollary 3.4](https://publications.rwth-aachen.de/record/698365/files/698365.pdf#page=108) proves that equal second decks then give equal ordinary third decks. The contribution here is its use with the chiral-fiber criterion and the complete third-order classification.

## 2. Odd groups and elementary abelian two-groups

For a composite odd order, let \(p\) be its smallest prime factor. There is a quotient onto \(C_p\): \(G/pG\) is a nonzero vector space over \(\mathbb F_p\), and admits a nonzero linear functional. Its kernel \(H\) has size at least seven unless \(|G|\in\{9,15,25\}\). Indeed \(|H|\) is odd and all its prime factors are at least \(p\); the only possibilities below seven are three or five, leading to the displayed exceptions. Such an \(H\) has a chiral triple and its odd quotient has a non-involution. Hence all other composite odd groups fail. At order \(15\) the group is cyclic; the two noncyclic possibilities in the remaining orders are \(C_3^2,C_5^2\), certified positive in §5. Prime orders are cyclic and handled by the preceding manuscript.

For \(C_2^r\), the cases up to \(r=4\) are certified positive in §5 (the cyclic cases \(r=0,1\) are immediate). To see failure for \(r\ge5\), on \(H=C_2^4\) consider the two sets \(C_j=\{x:q_j(x)=1\}\) for
\[
 q_1=x_1x_2+x_3x_4,\qquad q_2=x_1x_3+x_2x_4
\]
over \(\mathbb F_2\). The Walsh transforms of the signs \((-1)^{q_j}\) have magnitude \(4\) everywhere, by the two-variable identity \(\sum_{x,y\in\mathbb F_2}(-1)^{xy+a x+b y}=2(-1)^{ab}\) and product factorization. The means of both signs are \(4/16\), so both sets have size six. Their indicator Fourier moduli thus agree, and their second decks coincide. Translating either quadratic or adding \(1\) preserves its quadratic part, whereas the two parts are distinct. Inversion is the identity here. They are non-equivalent and not half-sized. The antipodal selectors give a collision in \(C_2^5\), and subgroup inheritance handles larger ranks.

## 3. Other even groups

Write \(G=C_E\times J\) by invariant factors, with \(E\) the exponent. The cyclic classification eliminates any \(E\) for which \(C_E\) is bad. The noncyclic even cases not already treated have \(J\ne0\) and \(E\in\{4,6,8,10,12,14,16,22\}\).

- If \(E=4\) and \(J\) has order-four elements, \(G\) contains \(C_4^2\), which is bad by §4. If \(J=C_2^s\) with \(s\ge2\), \(G\) contains \(C_4\times C_2^2\), also bad. Only \(C_4\times C_2\) remains, and it is positive by §5.
- If \(E\in\{8,16\}\), nontrivial \(J\) has an element of order two, so \(G\) contains the bad \(C_8\times C_2\) from §4.
- For \(E\in\{6,10,12,14,22\}\), if \(J\) has an element not equal to its inverse, the cyclic factor \(C_E\) has a chiral triple and the full-fiber construction applies with quotient \(J\). It remains to take \(J=C_2^s\), \(s\ge1\).
  * For \(E=12\), take the subgroup \(C_4\times C_2^s\) and quotient \(C_3\). The subgroup contains a chiral triple as above.
  * For \(E=14,22\), use the fixed pair of six-sets \(\{0,1,2,6,8,11\},\{0,1,6,7,9,11\}\) from Mandereau et al. Theorem 2.10 in the cyclic factor. Their ordinary difference multisets agree; one has three consecutive sites and the other does not. Six is not half of fourteen or twenty-two. The selector construction makes \(C_E\times C_2\) bad.
  * For \(E=6,10\), the cases \(s=1\) are positive by §5. For \(s\ge2\) it suffices to produce a collision in \(C_E\times C_2^2\). For \(E=6\) the two subsets
\[
 \{(2,0),(3,0),(2,1),(4,1),(5,1)\},\qquad
 \{(0,0),(5,0),(2,1),(4,1),(5,1)\}
 \quad\text{of }C_6\times C_2
\]
have equal second decks. The two two-site rows have the same internal pair data, the three-site rows are identical, and a count of the cross-row differences in both directions gives multiplicity \(2\) for each of the six first-coordinate displacements. Any equivalence must preserve the rows since their sizes differ; the common three-site row has three distinct gaps \(2,1,3\), so the only dihedral symmetry on that row is the identity. The different two-site rows prevent equivalence. Five is not half of twelve, so the selector gives the claimed collision. For \(E=10\) take the ordinary homometric pair \(\{0,1,3,4,8\}\) and its complement in \(C_{10}\), embedded into one row of \(C_{10}\times C_2\). They have equal second decks because each is half of \(C_{10}\); one has three consecutive sites and the other does not, so they are not equivalent in \(C_{10}\) or after the embedding. Five is not half of twenty, so again the selector applies.
This exhausts the even cases.

## 4. Small negative witnesses

Use mixed-radix indices: for \(C_{m_1}\times\cdots\times C_{m_j}\), \((x_1,\ldots,x_j)\) has index \(x_1+m_1x_2+\cdots+(m_1\cdots m_{j-1})x_j\). The following are the small binary collisions used above:
\[
\begin{array}{c|l|l}
G&A&B\\\hline
C_4^2 &1,2,6,7,8,11,14,15&0,1,6,7,10,11,14,15\\
C_4\times C_2^2 &0,1,4,7,8,11,14,15&1,2,6,7,8,11,14,15\\
C_8\times C_2 &0,3,4,10,11,13,14,15&0,4,7,10,11,13,14,15
\end{array}
\]
The exact enumeration below finds these collisions, and a separate direct evaluation of the defining \(D_A(s,t)\) for every ordered offset pair, followed by all translate and reflected-translate tests, likewise verifies them.

## 5. Reproducible finite checks

The computation ranges over every subset of size at most half the ambient order. This suffices by expansion of the complement deck and the fact that the lower-order correlations are determined by \(D_A\), exactly as in the cyclic proof. For every nonempty orbit its maximal integer bit mask contains the largest-index site (translate an occupied site to it). The program visits those masks, rejecting a candidate whenever a translation or translated inversion has a greater mask. Only moves taking an occupied site to the largest site can beat the candidate, so the early tests do not discard any competitors. The empty set is separate and its size makes it unique.

The pair key records cardinality and pair intersection counts for one displacement in each \(\{s,-s\}\). A triple of distinct sites is classified by choosing one of the three anchors to send to \(0\), sorting the other two points by their numerical indices, and allowing simultaneous inversion; its key is the least resulting pair code. This is precisely a dihedral orbit of three sites. The sorted-key histogram and pair key together are equivalent to the full \(D_A\): each occurrence in a triple orbit contributes its fixed placement multiplicity; repeated offsets use only the pair key. Bytes are exact, since a triple orbit has at most \(2|G|\le50\) subsets in the cases checked. The byte permutation tables merely apply the indicated translations or inversion to each set bit, and string keys retain all entries exactly.

The positive counts of half-size-or-smaller orbit representatives, including the empty set, are:
\[
\begin{array}{c|rrrrrrrr}
G&C_2^2&C_2^3&C_2^4&C_3^2&C_5^2&C_4\times C_2&C_6\times C_2&C_{10}\times C_2\\\hline
\#&5&30&2603&24&337600&22&146&15995.
\end{array}
\]
Run the following JavaScript with Node.js. The finite masks used by the program all fit in \(25\) bits.

```js
function classify(factors) {
  const n=factors.reduce((a,b)=>a*b), full=(1<<n)-1, h=n>>1, nb=Math.ceil(n/8);
  const a=Array.from({length:n},(_,i)=>factors.map((d)=>([i%d,i=Math.floor(i/d)][0])));
  function idx(q){let j=0;for(let i=factors.length-1;i>=0;i--)j=j*factors[i]+q[i];return j}
  let neg=a.map(q=>idx(q.map((x,j)=>(factors[j]-x)%factors[j])));
  let add=a.map(q=>a.map(r=>idx(q.map((v,j)=>(v+r[j])%factors[j]))));
  const pairSh=[];
  for(let i=1;i<n;i++)if(i<=neg[i])pairSh.push(i);
  const genPerm=inds=>Array.from({length:nb},(_,k)=>{
    let tbl=new Uint32Array(256);
    for(let b=1;b<256;b++){
      let i=31-Math.clz32(b&-b);
      tbl[b]=tbl[b&(b-1)]|((8*k+i<n)?1<<inds[8*k+i]:0);
    }
    return tbl;
  });
  const trs=add.map(genPerm), rev=genPerm(neg);
  function pm(x,m){
    const y=m[0][x&255]|m[1]?.[(x>>>8)&255]|m[2]?.[(x>>>16)&255]|m[3]?.[(x>>>24)&255];
    return y;
  }
  function pc(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return ((((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24)}
  function pairkey(x,k){let u=[k];for(const j of pairSh)u.push(pc(x&pm(x,trs[j])));return String.fromCharCode(...u)}
  let tripIndex=new Int16Array(n*n*n);
  for(let i=0;i<n;++i)for(let j=i+1;j<n;++j)for(let k=j+1;k<n;++k){
    const s=[i,j,k]; let z=n*n;
    for(let p=0;p<3;p++){
      let u=add[neg[s[p]]][s[(p+1)%3]],v=add[neg[s[p]]][s[(p+2)%3]];
      const m=Math.min(u,v), M=Math.max(u,v);z=Math.min(z,m*n+M);
      u=neg[u];v=neg[v];z=Math.min(z,Math.min(u,v)*n+Math.max(u,v));
    }
    tripIndex[(i*n+j)*n+k]=z;
  }
  function tripkey(x) {
    const s=[],b=new Uint8Array(n*n);for(let j=0;j<n;j++)if((x>>>j)&1)s.push(j);
    for(let i=0;i<s.length;i++)for(let j=i+1;j<s.length;j++)for(let k=j+1;k<s.length;k++)
      b[tripIndex[(s[i]*n+s[j])*n+s[k]]]++;
    return String.fromCharCode(...b)
  }
  const seen=new Map();
  let num=1,coincidences=0,witness=null;
  next: for(let x=1<<(n-1);x<=full;++x){
    const k=pc(x); if(k>h) continue;
    for(let move=1;move<n;move++)if(((x>>>add[neg[move]][n-1])&1)&&pm(x,trs[move])>x)continue next;
    let y=pm(x,rev);
    for(let move=0;move<n;move++)if(((y>>>add[neg[move]][n-1])&1)&&pm(y,trs[move])>x)continue next;
    ++num;
    const pk=pairkey(x,k), old=seen.get(pk);
    if(old===undefined){seen.set(pk,x);continue}
    ++coincidences;
    const tk=tripkey(x);
    if(typeof old==='number') {
      const t0=tripkey(old); if(t0===tk){witness=[old,x];break}
      seen.set(pk,new Map([[t0,old],[tk,x]]));
    } else {
      const y=old.get(tk);
      if(y!==undefined){witness=[y,x];break}
      old.set(tk,x);
    }
  }
  function points(x){return a.filter((v,i)=>(x>>>i)&1)}
  return {factors,n,num,coincidences,witness:witness&&witness.map(points)}
}

for (const f of [[2,2],[2,2,2],[2,2,2,2],[3,3],[5,5],[4,2],[6,2],[10,2]]) {
  const r=classify(f);
  if(r.witness) throw Error("unexpected collision: "+f);
  console.log(JSON.stringify(r));
}
for (const f of [[4,4],[4,2,2],[8,2]]) {
  const r=classify(f);
  if(!r.witness) throw Error("missing collision: "+f);
  console.log(JSON.stringify(r));
}

```

## 6. Prior context

As in the cyclic manuscript, J. Mandereau et al., [*Discrete phase retrieval in musical structures*](https://doi.org/10.1080/17459737.2011.608820), 2011, use the generalized-dihedral reflection convention and identify the third-order real-part difficulty, as well as examples and a finite table for cyclic groups. Their Theorem 2.10 supplies an ordinary second-deck input used here; the selector construction also uses the known self-complementary implication credited in §1. Directed reconstruction on all finite abelian groups, such as Pebody's work, uses the full complex spectrum and has different congruence and uniqueness claims. Domina and Ceriotti, [*Using large language models to probe the limits of atom-centered structural descriptors*](https://doi.org/10.1063/5.0354408), October 2026, §III A, use the same reflection-symmetrized transform and give cyclic collisions through the seventh deck, not the third-order classification. The theorem here determines the generalized-dihedral third-deck threshold for every finite abelian group; the qualitative method uses both explicit reductions and small binary checks. Targeted searches did not locate an earlier equivalent all-abelian classification.

[Edidin–Katz, *The reflection invariant bispectrum*, Theorem 2.6 and Proposition 3.1](https://arxiv.org/abs/2408.09599v4) prove generic reconstruction of real or complex cyclic signals with these invariants. Generic signal recovery does not give the present universal finite-subset classification; their Example 4.5 in particular gives nongeneric real-signal collisions in order five.

See also the [infinite abelian classification](infinite-abelian-reflection-three-deck.md).
