# The short-side and rectangular range for caret squares

Use the notation of [the Durfee companion](caret-linear.md), especially the reflection cyclic module $W(D)$. This argument for a different range does not use the unrestricted staircase theorem. The inputs needed from the 2026 cyclic method are the strict-cut induction in §1 of that note, the odd two-row path calculation ([Slonim, Lemma 4.3](https://arxiv.org/pdf/2612.02906#page=5)), and elementary Schur–Weyl tests as in [OpenAI, *Universal tensor squares*, Lemmas 2.1, 4.5, 5.4 and 5.5](https://mathcommunity.github.io/oai-math-revised/papers/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf).

**Theorem.** For every $k\ge2$ and $\lambda\vdash 3k^2$,
$$
 \min\{\lambda_1,\ell(\lambda)\}\le \lfloor96k/55\rfloor
 \quad\Longrightarrow\quad
 g(\gamma_k,\gamma_k,\lambda)>0.
$$
This includes **every rectangular target**, since $96/55>\sqrt3$. More generally a target in either orientation need only dominate the packet list constructed below. This is again a partial result on [Pak–Panova–Vallejo, Conjecture 3.2](https://arxiv.org/pdf/1304.0738#page=6), not a claim about arbitrary targets. Here short side refers to the target, not the source.

## 1. Making a four-row block

Write $H_4(n)$ for all partitions of $n$ of length at most four. Each strict drop cut of the reflected cyclic module supplies induction of the two reflected cyclic factors. Consequently we may cut the caret into the top pairs
$$
 (s_i,s_i-2),\qquad s_i=3k-1-4i,\quad 0\le i<p=\lfloor k/2\rfloor,
$$
one singleton $k+1$ if $k$ is odd, the singleton $k$, and the duplicated blocks $(j,j)$ for $1\le j<k$. The induced factors can then be grouped in any order. "Supplies" below means containment of a constituent, not a simultaneous lower bound on its multiplicity in different constructions.

**Two-path lemma.** $W((s,s-2))$ supplies every $\alpha+\beta$ with $\alpha\in H_4(t_1)$, $\beta\in H_4(t_2)$, where
$$t_1=2\lceil s/2\rceil-1,\qquad t_2=2\lfloor s/2\rfloor-1.$$
Here $s\ge5$. In the tensor-word model each layer is in $(\mathbb C^2)^{\otimes(2s-2)}$, with each column a copy of the alternating product of the first one or two basis vectors. Pairing layers gives letters in $E=\mathbb C^2\otimes\mathbb C^2$. If the positions are upper $a_1,\ldots,a_s$ and lower $b_1,\ldots,b_{s-2}$, the two systems of column pairs join $a_i$ to $b_i$ and $b_i$ to $a_{i+2}$, respectively. Thus the product tensor on the two parity classes is the product of two odd-path tensors: each is the reflected generator for $(u,u-1)$ with $u=\lceil s/2\rceil$ or $\lfloor s/2\rfloor$. The single odd path supplies all of $H_4(2u-1)$ by the cited path calculation (for $u=2$ this is also immediate).

For clarity, the horizontal product step used here is on **disjoint tensors**, not an assumption of closure under an arbitrary merge of cyclic modules. If a tensor's orbit contains $\alpha$, some ordering of its positions has a nonzero contraction with the column-alternating dual tableau of shape $\alpha$ in some ordered basis of $E^*$. Conversely such a contraction detects that constituent: the orbit of the dual tableau spans the Specht representation and its $\mathrm{GL}(E)$-translates fill the dual isotypic space by Schur–Weyl. The two chosen contractions are nonzero polynomials in the entries of the *same* basis change, so both are nonzero at some common basis. Put both sets of columns together and sort by height; the combined contraction is their product and detects $\alpha+\beta$.

**Even lemma.** $W((j,j))$ supplies every even-row partition of $2j$ with at most four rows. The paired generator is a product of $j$ copies of the nondegenerate symmetric tensor $H$ on $E$ obtained by pairing two copies of $e_1\wedge e_2$; reflection merely permutes the column blocks. In a basis with $H$ the identity matrix, put each copy of $H$ on corresponding cells of two equal-height columns. These pairings exist for every even-row partition. Contracting with the dual column-alternating tableau gives a factor $h!$ for each such column pair of height $h$, because the two permutations must agree. In particular $(j,j)$ can always contribute a trivial factor of size $2j$.

**Trigger lemma.** If $j\ge2$ and $3(j+2)\le\min(t_1,t_2)$ then inducing $W((s,s-2))$ with the trivial factor of size $2j$ supplies all of $H_4(2s-2+2j)$. In fact, for any such target, take a prefix of its columns whose total $S_1$ is nearest to $t_1+j$; the error is at most two because each column height is at most four. The complementary group has total $S_2$ within two of $t_2+j$. Then $a_i=S_i-t_i$ is nonnegative, at most $j+2\le t_i/3$, hence at most $S_i/4$. We can shorten $a_i$ distinct columns of group $i$ by one. Order equal-height columns of the original target so the shortened ones are last in each tie. The result is a partition after deleting zero parts, and the deleted cells form a horizontal strip of size $2j$. The remaining columns split into the two required odd weights, so apply the two-path lemma and Pieri. This proof works whenever the two groups can be chosen with $0\le S_i-t_i\le\#\{\text{columns in group }i\}$, which will be used in the small cases.

**Annexation.** Having obtained all of $H_4(n)$ for $n\ge4$, we can induce with any further duplicated block $(a,a)$ to obtain all of $H_4(n+2a)$. Indeed round the four rows of a desired target down to even lengths; this loses at most four boxes, so an even subpartition of size $2a$ exists (halve the rounded lengths, take a subpartition of size $a$, then double). The even lemma supplies it. There is a nonzero Littlewood–Richardson coefficient with this subpartition and some partition of $n$; by containment this latter partition has at most four rows, as required.

## 2. Assigning the triggers and keeping the packets balanced

A factor supplying $H_4(n)$ may be replaced for support purposes by four trivial factors with sizes differing by at most one and summing to $n$, dropping zeros. Indeed Young's rule for that balanced list gives exactly $H_4(n)$, and induction is additive and transitive.

Suppose $k\ge12$, write $k=2p+\epsilon$, $\epsilon\in\{0,1\}$, and set $d=\lceil p/8\rceil$. On $0,\ldots,p-1$ let $\pi$ exchange the first two consecutive blocks of $d$ indices by translation, fixing all later indices. To pair $i$ assign the trigger
$$ j_i=p+1-\pi(i). $$
These are exactly $2,\ldots,p+1$. We have $3j_i+4i\le3k-9$: for $i\ge2d$ the left side is at most $4p+2$, and otherwise it is at most $3p+2+4d$; both bounds work for $p\ge6$. Hence $3(j_i+2)\le s_i-2\le\min(t_1,t_2)$ for this pair.

Annex to pair $i$ each of
$$ 2i+\epsilon,\quad 2i+1+\epsilon $$
which lies in $[p+2,k-1]$. This assigns all the remaining labels except $1$, which separately contributes the trivial factor of size two. Write $J_i$ for the sum of the labels assigned to $i$, including the trigger. Its four balanced parts have maximum
$$ A_i=\left\lceil\frac{3k-2-4i+J_i}{2}\right\rceil. $$
If no extra label was annexed then $4i+\pi(i)\ge d$, so the numerator before division is at most $3k+p-1-d$ and $A_i\le55k/32$. Otherwise $i\ge p/2\ge2d$ (the integer inequality $i\ge2d$ suffices), and the numerator is at most $3k+p-i+2\epsilon\le3k+p/2+2\epsilon$. Thus $A_i\le55k/32$ for $k\ge16$, and taking the ceilings directly for $k=12,13,14,15$ gives bounds $20,22,23,25$ respectively (use $p-i\le\lfloor p/2\rfloor$ to sharpen as necessary). The singleton and size-two factors satisfy the same bound.

Consequently any target of length at most $\lfloor96k/55\rfloor$ dominates the resulting full list: the average of its first $u$ rows for $u$ up to its length is at least $3k^2/\ell(\lambda)\ge55k/32$. Young's rule finishes, and conjugation gives the other orientation.

## 3. Small verification

For $k=2,\ldots,11$ the following deterministic check verifies the same conclusion. Each entry in a row of the table is a list of labels for the corresponding top pair, trigger first. All unused duplicated blocks supply trivial factors; a label in a list after the trigger is annexed. It suffices to check for each trigger and every four-row target that there is a division of its columns satisfying the last condition of the trigger lemma. Enumerating column multiplicities and a submultiset of the columns is enough.

```js
const tab = [
 [[1]], [[1]], [[2],[1]], [[2],[3]], [[1],[2],[3]], [[1],[3],[2]],
 [[1],[2],[4],[3]], [[2],[5],[3],[4]], [[1],[2],[4],[5],[3,9]],
 [[1],[2],[3],[4],[5,10]]
];
function need(v){ if(!v) throw Error("failed"); }
function test(s,j){
 const t=2*Math.ceil(s/2)-1, u=2*(s-1)-t, n=t+u+2*j;
 for(let d=0;4*d<=n;d++) for(let c=0;4*d+3*c<=n;c++)
 for(let b=0;4*d+3*c+2*b<=n;b++) {
   let a=n-4*d-3*c-2*b, l=a+b+c+d, ok=false;
   for(let D=0;D<=d&&!ok;D++) for(let C=0;C<=c&&!ok;C++)
   for(let B=0;B<=b&&!ok;B++) for(let A=0;A<=a&&!ok;A++){
     let h=A+2*B+3*C+4*D, m=A+B+C+D;
     ok=0<=h-t && h-t<=m && 0<=n-h-u && n-h-u<=l-m;
   }
   need(ok);
 }
}
for(let k=2;k<=11;k++){
 let used=new Set(), cap=Math.floor(3*k*k/Math.floor(96*k/55));
 need(k+(k%2)<=cap);
 need(tab[k-2].length===Math.floor(k/2));
 tab[k-2].forEach((js,i)=>{
   let s=3*k-1-4*i; test(s,js[0]);
   let n=2*s-2;
   for(let j of js){ need(j>=1&&j<k&&!used.has(j)); used.add(j); n+=2*j; }
   need(Math.ceil(n/4)<=cap);
 });
 for(let j=1;j<k;j++) need(used.has(j)||2*j<=cap);
}
```

The [standalone copy](caret-rectangular-check.js) contains the same exact small-case verification. An independent replay also checked the trigger assignment, coverage and balanced packet bound for every $12\le k\le1000$.
