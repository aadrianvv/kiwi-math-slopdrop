# The Flynn–Poonen–Schaefer conjecture for at most three denominator primes

Research manuscript. Independently checked, including an exact replay using linear elimination over the three exponent residues.

**Theorem.** Let \(c\in\mathbb Q\) have at most three distinct prime divisors of its reduced denominator. Every rational periodic point of \(f_c(x)=x^2-c\) has exact period at most three. Equivalently, the same holds for \(x^2+c\) on replacing \(c\) by \(-c\).

**Additional necessary condition for period six.** For any rational parameter \(c\), a rational six-cycle forces \(2,3,5\) to divide \(\operatorname{den}(c)\), and also forces either \(7\) or another prime not congruent to \(1\) or \(-1\) modulo \(7\) to divide \(\operatorname{den}(c)\). In fact \(16\cdot3^2\cdot5^2\) divides \(\operatorname{den}(c)\).

This extends the at-most-two-prime case of [Eliahou–Fares, *Some results on the Flynn–Poonen–Schaefer conjecture*, Canad. Math. Bull. DOI 10.4153/S0008439521000588](https://doi.org/10.4153/S0008439521000588), [preprint arXiv:1903.08865](https://arxiv.org/abs/1903.08865). The original conjecture is stated by [Flynn, Poonen and Schaefer, Duke Math. J. 90 (1997), 435–463](https://people.maths.ox.ac.uk/flynn/arts/art11.pdf). This is not the original unrestricted conjecture. In particular [Stoll's exclusion of all rational six-cycles](https://arxiv.org/abs/0803.2836) uses automorphy/functional equation and weak BSD for a specific Jacobian, not assumptions used here.

## 1. Reductions and the period bound

Use the notation \(f_c=x^2-c\). For a rational periodic point, the reduced denominator of \(c\) is a square \(d^2\), and all periodic points can be written in lowest terms \(x_i=X_i/d\), where \(d>0\) and \(\gcd(X_i,d)=1\). For a cycle of length \(n\ge3\), \(4\mid d\). Moreover, with \(s=\omega(d)\),
\[
 n\le 2^s+2,\qquad
 p\mid (X_i+X_j)\ \Longrightarrow\ p\mid d\quad(i\ne j),\qquad
 X_i\equiv\pm X_0 \pmod {p^{v_p(d)}}\quad(p\mid d).
\]
These are respectively Proposition 2.1, Theorem 2.12, Corollary 3.11, Corollary 2.6(i), and Proposition 3.2 of the linked Eliahou–Fares preprint. The support claim also follows by taking the product of \((f_c(x_i)-f_c(x_j))/(x_i-x_j)=x_i+x_j\) over unordered pairs; this is \(\pm1\) since \(f_c\) cyclically permutes the cycle, so \(\prod_{i<j}(X_i+X_j)=\pm d^{\binom n2}\). No sum is zero, since two opposed cycle points would have the same successor.

For \(s\le3\), it remains to rule out \(n=6,\ldots,10\): periods 4, 5 were excluded by Morton and Flynn–Poonen–Schaefer, respectively, as recalled in Eliahou–Fares Theorems 1.3–1.4. Let \(p\nmid d\) be a good prime, so \(c\) and every \(x_i\) are \(p\)-adic integers. Let \(m\) be the reduced period and \(u=(f_c^m)'(x_i)\bmod p\). We apply Zieve's theorem in the form of Eliahou–Fares Theorem 2.11: if \(u=0\) then \(n=m\); otherwise \(n=m\), \(mr\), or \(mr p^e\), where \(r\) is the multiplicative order of \(u\) in \(\mathbb F_p^\times\) and \(p^{e-1}\le 2/(p-1)\). In particular there is no exceptional \(p^e\) term at \(p\ge5\), and only \(e=1\) can occur at \(p=3\).

The finite-field table below records the candidates from this theorem among periods 6 through 10, ranging over all coefficients and all initial residues. Its implementation is in §4.1.
 
| Good prime | Allowed among 6 through 10 |
|---|---|
| 3 | 6 (only \(c=0\bmod3,\ x=1\bmod3\)) |
| 5 | 8 |
| 7 | 6 |
| 11 | 6, 10 |

Thus \(n=7,8,9\) force each of \(3,7,11\) to divide \(d\); \(n=10\) forces \(3,5,7\). As \(2\mid d\), this is impossible for \(s\le3\).

For \(n=6\), the \(p=5\) row forces \(5\mid d\). The exceptional apparent option at \(p=3\) is in fact impossible. In that option \(c=3v\), \(x=1+3u_0\), where \(v,u_0\in\mathbb Z_3\); the direct congruence \(f_c(1+3u_0)\equiv1+3(2u_0-v)\pmod9\) gives \(g(x)\equiv x\pmod9\) for \(g=f_c^2\). Also \(B=g'(x)\equiv 2\cdot2=1\pmod3\). If \(h=g(x)-x=0\), the period divides 2. Otherwise \(v_3(h)\ge2\), and integral Taylor expansion twice gives
\[
 g^3(x)-x=(1+B+B^2)h+O(h^2\mathbb Z_3).
\]
Explicitly, \(g^2(x)=x+(1+B)h+O(h^2\mathbb Z_3)\) by expanding \(g(x+h)\) at \(x\); putting this into the same expansion gives the displayed identity. Now \(1+B+B^2\equiv3\pmod9\). The leading term has valuation \(1+v_3(h)<2v_3(h)\) and so cannot cancel, contradicting \(g^3(x)=x\). Thus \(3\mid d\) as well.

## 2. The full valuations from the signs

Suppose there is a six-cycle. Fix \(p\mid d\), write \(a_p=v_p(d)\), and label the two allowed opposite congruence classes modulo \(p^{a_p}\) by a binary word \(w=(w_0,\ldots,w_5)\) with \(w_0=0\). The two classes are distinct because \(X_0\) is a unit and \(a_2\ge2\) if \(p=2\). Indices are taken modulo 6. Set \(\eta_p=0\) for \(p\) odd, \(\eta_2=1\). For a pair in the same class, \(v_p(X_i+X_j)=\eta_p\); for opposite classes, \(v_p(X_i-X_j)=\eta_p\). The recurrence
\[
 X_{i+1}-X_{j+1}=(X_i-X_j)(X_i+X_j)/d
\]
shows that at each step at which the two signs match, the difference valuation decreases by exactly \(a_p-\eta_p>0\). If a pair's signs matched at every step, their valuations would strictly decrease and yet return to the starting difference after six steps. Therefore each word is primitive (no period 1, 2 or 3); there are 27 such words with \(w_0=0\).

For an opposite-class pair, let \(L\ge0\) be the number of subsequent matches before the next mismatch. At that next mismatch the difference valuation is \(\eta_p\). Reversing the formula through the \(L\) matches gives \(v_p(X_{i+1}-X_{j+1})=\eta_p+(a_p-\eta_p)L\). Using the formula once more, this time at the original opposite pair, proves the exact valuation
\[
 v_p(X_i+X_j)=
 \begin{cases}
  \eta_p,& w_i=w_j,\\
  a_p+(a_p-\eta_p)L,& w_i\ne w_j.
 \end{cases}                                                     \tag{1}
\]
Thus the three primitive words at \(2,3,5\), together with the three exponents, determine the prime powers in every pair sum at these primes. In this step neither lift constancy nor any assumption on the real signs of the sums is made.

## 3. A mod-seven contradiction

We prove the stronger necessary condition by supposing \(7\nmid d\) and that all primes of \(d\) other than \(2,3,5\) are congruent to \(\pm1\pmod7\). In the at-most-three-prime application this supposition holds automatically by §1. Write \(a=v_2(d)\), \(b=v_3(d)\), \(e=v_5(d)\). For each pair \(i<j\), let \(k_p=0\) at a match and \(k_p=L+1\) at a mismatch. Since each prime factor of \(X_i+X_j\) divides \(d\), signs and contributions of the other primes vanish upon squaring modulo seven. By (1),
\[
 (x_i+x_j)^2\equiv 4^{\,u}\,2^{\,b(k_3-1)}
                   \,4^{\,e(k_5-1)}\pmod7,\qquad
 u=\begin{cases}
 1-a,&k_2=0,\\
 (a-1)(k_2-1),&k_2>0.
 \end{cases}                                                    \tag{2}
\]
Here the three displayed bases are \(2^2,3^2,5^2\bmod7\), respectively, each of order three. Thus all possible exponent triples are determined by \(a,b,e\bmod3\). The allowed reductions of a six-cycle at a good seven, with all possible cyclic phases included, are exactly
\[
 (2,4,2,4,2,4),\quad (4,2,4,2,4,2),\quad (6,6,6,6,6,6),
 \quad(5,5,5,5,5,5).
\]
This list (with coefficient residues respectively \(0,0,2,6\)) follows from the same \(m,r\) test in §1 and §4.1. It is necessary, not asserted sufficient for a 7-adic lift.

For each of the \(27^3\) primitive sign triples and all \(3^3\) exponent triples, compare the fifteen squared pair sums in (2) against each of these four candidate tuple reductions. None matches. The table of strict surviving prefixes in lexicographic pair order is below; its direct verifier is §4.2. There are \(27^3\cdot3^3=531441\) trials before the first pair, per candidate row. Already the first eleven pairs exclude all four. This proves the 6-cycle obstruction and both statements.

## 4. Exact standalone certificate (JavaScript, integer arithmetic throughout)

The individual loops are small: at most \(11^2\cdot11\) iterations in the finite-field cycle table and \(4\cdot27^3\cdot3^3\) trials in the compatibility table, most failing at the first two pairs. This code uses no external modules and all integers are exact below the safe-integer limit. The primitive word count includes precisely the words with first bit zero and not periodic with a proper divisor of six.

### 4.1. Enumerate the relevant finite-field possibilities

~~~js
const mod=(x,p)=>(x%p+p)%p;
function order(z,p) {
  if (z===0) return 0;
  let r=1,t=z;
  while(t!==1){t=t*z%p;r++;}
  return r;
}
const seven=[];
for (const p of [3,5,7,11]) {
  let periods=new Set(), six=[];
  for(let c=0;c<p;c++) for(let x=0;x<p;x++){
    let z=x, orbit=[], u=1;
    do {
      orbit.push(z);
      u=u*2*z%p;
      z=mod(z*z-c,p);
    } while(z!==x && orbit.length<p);
    if(z!==x) continue;
    const m=orbit.length, r=order(u,p);
    const cand=[m];
    if(r) { cand.push(m*r); if(p===3) cand.push(3*m*r); }
    for(const n of cand) if(6<=n&&n<=10) periods.add(n);
    if(cand.includes(6)){
      six.push([c,x,m,r]);
      if(p===7) seven.push(Array.from({length:6},(_,i)=>orbit[i%m]));
    }
  }
  console.log(p,[...periods].sort((a,b)=>a-b),six);
}
~~~

Outputs (the six-candidate entries are \([c,x,m,r]\), phase-labelled):

~~~text
3  [6]       [[0,1,1,2]]
5  [8]       []
7  [6]       [[0,2,2,3],[0,4,2,3],[2,6,1,6],[6,5,1,6]]
11 [6,10]    [[4,5,3,2],[4,8,3,2],[4,10,3,2]]
~~~

### 4.2. Check every primitive sign triple and every exponent residue triple

Run this after §4.1 so that the four rows are inherited from the finite-field calculation rather than supplied independently.

~~~js
function pow7(x,k){
  let z=1;
  for(let i=0;i<mod(k,3);i++) z=z*x%7;
  return z;
}
const words=Array.from({length:64},(_,k)=>Array.from({length:6},(_,i)=>(k>>i)&1))
 .filter(w=>!w[0]&&[1,2,3].every(d=>w.some((z,i)=>z!==w[(i+d)%6])));
if(words.length!==27||seven.length!==4) throw Error("wrong word or cycle enumeration");
const pairs=Array.from({length:6},(_,i)=>Array.from({length:5-i},(_,j)=>[i,i+j+1])).flat();
function next(w,i,j){
  if(w[i]===w[j]) return 0;
  let k=1;
  while(w[(i+k)%6]===w[(j+k)%6]) k++;
  return k;
}
const K=words.map(w=>pairs.map(([i,j])=>next(w,i,j)));
const wants=seven.map(x=>pairs.map(([i,j])=>mod((x[i]+x[j])**2,7)));
const passed=wants.map(()=>Array(15).fill(0));
let total=0, matches=0;
for(const U of K) for(const V of K) for(const W of K)
for(let a=0;a<3;a++) for(let b=0;b<3;b++) for(let e=0;e<3;e++){
 total++;
 for(let i=0;i<wants.length;i++){
  let j=0;
  for(;j<15;j++){
   const u=U[j]===0?1-a:(a-1)*(U[j]-1);
   const z=(pow7(4,u)*pow7(2,b*(V[j]-1))*pow7(4,e*(W[j]-1)))%7;
   if(z!==wants[i][j]) break;
   passed[i][j]++;
  }
  if(j===15) matches++;
 }
}
if(total!==531441||matches!==0) throw Error("certificate did not close");
console.log(total,matches,passed);
~~~

The rows of the strict prefix counts up to the first zero are:

~~~text
(2,4,2,4,2,4) [183321,57303,14967, 6639, 1638, 924,228,30,12,6,0]
(4,2,4,2,4,2) [183321,68715,39663,29595,24987,24303,66,18,12,6,0]
(6,6,6,6,6,6) [174060,58824,25641, 9576, 3819,2937,78,12,0]
(5,5,5,5,5,5) [174060,58824,25641, 9576, 3819,2937,78,12,0]
~~~

Targeted searches for a three-prime denominator theorem, an at-least-four-prime obstruction, and the special \(2,3,5\) denominator configuration found the at-most-two result and the conditional period-six theorem, but no proof of the stated scope. This makes no claim of adjudicating all possible existing unpublished calculations.
