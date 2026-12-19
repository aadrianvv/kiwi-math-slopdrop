# Kimble split dimension of every product of three chains

**Research draft, 19 December 2026.** The **full Kimble split** \(S(P)\) of a poset \(P\) has a minimal copy \(x^-\) and a maximal copy \(x^+\) of every \(x\in P\), with \(x^-<y^+\) exactly when \(x\le_P y\). For any three chains \(A,B,C\), each with at least two elements, we prove
\[
 \dim S(A\times B\times C)=
 \begin{cases}
 3,&\text{one factor has size two and a different factor has size at most three},\\
 4,&\text{otherwise}.
 \end{cases}
\]
The chains can be infinite. Here the original product has order dimension three, so this is an exact characterization of when the Kimble split adds one, not a result on adding a chain factor to an arbitrary poset.

**Scope and priority.** [Trotter–Moore, *Characterization problems for graphs, partially ordered sets, lattices, and families of sets*, Discrete Math. 16 (1976), p. 374, after Theorem 5](https://trotter.math.gatech.edu/papers/14.pdf#page=14) ask for conditions ensuring \(\dim S(X)=1+\dim X\). We answer it for products of three nontrivial chains. The [earlier manuscript](trotter-moore-kimble-split-dimension-paths-and-grids.md) already handles both the all-binary and all-size-at-least-three cases in every dimension; we use its ternary argument below and make no new claim for those cases. The new steps are a uniform realizer of the split of a \(2\times3\) grid times an arbitrary chain, and an explicit finite obstruction at \(2\times4\times4\). Neither Bergman's stabilization question about adding a chain factor nor unrestricted three-dimensional posets are covered. Targeted searches for later Kimble split and chain-grid classifications did not locate the mixed result.

## 1. One three-order template for every \(2\times3\times C\)

Use row types \(r_{ij}\) and column types \(c_{ij}\) for \(i=0,1,\ j=0,1,2\), each type carrying a level \(z\in C\). A signed block of types lists the levels in the order of \(C\) for sign \(+\), and in reverse order for sign \(-\); at one level it lists the types in the displayed order. This means a lexicographic order, and does not require that \(C\) be well ordered. Concatenate the following blocks in each order:
\[
\begin{array}{ll}
L_0:&-(r_{01},r_{00})\mid -(c_{01})\mid +(r_{02},c_{02})\mid -(c_{00})
     \mid +(r_{10},c_{10})\mid -(r_{11})\mid -(r_{12})\mid -(c_{12},c_{11}),\\[2pt]
L_1:&-(r_{11},r_{10})\mid +(r_{00},c_{10},c_{00})\mid +(r_{01})\mid +(c_{11})
     \mid +(r_{12},r_{02},c_{12})\mid -(c_{02})\mid +(c_{01}),\\[2pt]
L_2:&-(r_{02},r_{12})\mid +(r_{00},r_{01},r_{10},r_{11},c_{01},c_{02},c_{11},c_{12})
     \mid -(c_{10})\mid +(c_{00}).
\end{array}
\]
For two specified types, both the three order comparisons and the required split relation depend only on whether their two levels are equal, or which is smaller. Consequently the following finite check at levels zero and one proves the realizer for **every** \(C\), not merely up to a size tested. The check compares all 552 ordered pairs of distinct copies; exactly 54 must be ordered in the common intersection.

~~~js
const blocks = [
  ["- r01 r00","- c01","+ r02 c02","- c00","+ r10 c10","- r11","- r12","- c12 c11"],
  ["- r11 r10","+ r00 c10 c00","+ r01","+ c11","+ r12 r02 c12","- c02","+ c01"],
  ["- r02 r12","+ r00 r01 r10 r11 c01 c02 c11 c12","- c10","+ c00"]
];
const V = ["r","c"].flatMap(s => [0,1].flatMap(i =>
  [0,1,2].flatMap(j => [0,1].map(z => s+i+j+z))));
const orders = blocks.map(B => B.flatMap(b => {
  const [sign,...types] = b.split(" ");
  return (sign==="+" ? [0,1] : [1,0]).flatMap(z => types.map(t => t+z));
}));
for (const L of orders)
  if (L.length!==24 || new Set(L).size!==24 || V.some(v=>!L.includes(v)))
    throw Error("not a permutation");
let comparable = 0;
for (const a of V) for (const b of V) if (a!==b) {
  const target = a[0]==="r" && b[0]==="c" && [1,2,3].every(i=>a[i]<=b[i]);
  if (target !== orders.every(L=>L.indexOf(a)<L.indexOf(b))) throw Error(a+" "+b);
  if (target) comparable++;
}
if (comparable!==54) throw Error("bad count");
~~~

Any product with one binary factor and a separate factor of size at most three is an induced suborder of this one (up to permuting factors). Splitting commutes with induced restriction. The standard example from the three singleton-coordinate reversal pairs gives the lower bound three.

## 2. A small certificate in the split of \(2\times4\times4\)

Write an element as three digits \(btz\), with \(b\in\{0,1\}\) and \(t,z\in\{0,1,2,3\}\). A request \(u<v\) in the lists below is to place the two incomparable copies in that order in at least one of the proposed three linear extensions. If \(u<v\) and \(u'<v'\) are two requests, they cannot both be placed in one extension when
\[
 v\le_{S(P)}u' \quad\text{and}\quad v'\le_{S(P)}u
\]
(the weak inequalities include equality). This condition gives a directed cycle and is all that will be needed. We do not assume the reverse implication, since larger alternating cycles also obstruct reversibility.

For each coordinate \(i\), take all consecutive threshold pairs \(a=(k+1)e_i\), \(b'\) equal to the all-maximum vector except for coordinate \(i\) equal to \(k\). The request \(b'^+<a^-\) belongs to coordinate \(i\). Requests belonging to distinct coordinates conflict by the displayed rule. Since there are three coordinates and exactly three proposed orders, orders can be named \(0,1,2\) by their coordinates: **every** request of coordinate \(i\) must then be assigned order \(i\), because the other two orders already contain threshold requests of the other coordinates. The seven named anchors in the replay below are exactly these requests.

The remaining 26 requests use 24 distinct split vertices together with the anchors (22 underlying points). They have no assignment of one of three colors avoiding even the displayed two-request conflicts with the seven anchor colors fixed as above. Here is a complete finite replay: at each vertex choose a request with the fewest eligible colors, and try every eligible color. It checks incomparability of all the requests, and ends after 26 search nodes, with only two terminal branches, both contradictions.

~~~js
const anchors = [
  ["033+","100-",0],
  ["103+","010-",1],["113+","020-",1],["123+","030-",1],
  ["130+","001-",2],["131+","002-",2],["132+","003-",2]
];
const rows = [
  "111- 000-","003- 001-","012- 001-","012+ 003-","102+ 003-","021- 010-",
  "030- 010-","102+ 010-","021+ 012-","103+ 012-","120+ 012-","123+ 012+",
  "131+ 012-","012+ 021-","112+ 021-","130+ 021-","132+ 021+","021+ 030-",
  "120+ 030-","113+ 102+","012+ 111-","021+ 111-","022+ 111-","102+ 111-",
  "120+ 111-","132+ 120+"
].map(w=>w.split(" "));
const le = (a,b) => a===b || (a[3]==="-" && b[3]==="+" && [0,1,2].every(i=>a[i]<=b[i]));
for (const [a,b] of [...anchors,...rows])
  if (le(a,b)||le(b,a)) throw Error("not incomparable");
const conflict = ([a,b],[c,d]) => le(b,c) && le(d,a);
let visits = 0, dead = 0;
function search(pending, assigned) {
  visits++;
  if (!pending.length) return true;
  let best = -1, choices;
  for (let i=0;i<pending.length;i++) {
    const free = [0,1,2].filter(k=>assigned.every(A=>A[2]!==k || !conflict(pending[i],A)));
    if (!free.length) { dead++; return false; }
    if (best<0 || free.length<choices.length) { best=i; choices=free; }
  }
  const rest = pending.filter((_,i)=>i!==best);
  return choices.some(k=>search(rest,[...assigned,[...pending[best],k]]));
}
if (search(rows,anchors) || visits!==26 || dead!==2) throw Error("bad obstruction");
~~~

The three orders of a hypothetical realizer would supply such an assignment: choose any one witnessing order for each of the 26 requests. Conflicting requests cannot be assigned the same order. The contradiction proves dimension at least four.

## 3. Exhausting the possibilities

The case with no binary factor contains \(Q=\{0,1,2\}^3\). Recall the earlier short obstruction in its split. Let \(x=(0,0,0),\,y=(1,1,1),\,a_i=2e_i\), and let \(b_i,c_i\) be the all-two vector with coordinate \(i\) replaced, respectively, by 1 and 0. The requests \(b_i^+<a_i^-\) must be in distinct orders by the two-request conflict. The request \(c_i^+<y^-\) cannot use order \(j\ne i\), since \(y\le b_j\) and \(a_j\le c_i\). It must use order \(i\), where \(x\le c_i\) forces \(x^-<y^-\). This holds in every order, contradicting incomparability of the two rows.

If there is a binary factor but the condition in the theorem fails, the other factors have at least four elements each, and §2 applies by induced inclusion. The upper bound four is Kimble's bound. Here it also follows directly: choose a linear extension \(L\) of the original product (e.g. lexicographic), and give row and column copies of each point an extra coordinate in the ordered sum \(L^{\mathrm{op}}+L^{\mathrm{op}}\), the row in the first summand and column in the second. The split embeds in the resulting product of four chains: the extra coordinate prevents any comparison within a copy while it allows every required row-to-column comparison. This works for infinite chains as well. Together with §1, it completes the classification.
