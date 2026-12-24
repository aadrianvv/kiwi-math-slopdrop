# With at most six denominator primes, no rational quadratic cycle has period at least seven

Same Flynn–Poonen–Schaefer package as the at-most-five-prime complete result.

**Theorem.** Let \(c\in\mathbb Q\) have at most six distinct prime factors in its reduced denominator. The map \(f_c(x)=x^2-c\) has no rational cycle of exact length \(n\ge7\). In this parameter class, therefore, the only remaining candidate for a rational cycle of length greater than three is period six.

**More general period-eight obstruction.** If \(f_c\) has a rational eight-cycle and good reduction at 5, then at least five prime factors of its reduced denominator are congruent to \(2\) or \(-2\) modulo 5.

No assumption about a conjectural Jacobian is used. Period six in the six-prime parameter class is not settled here. [Stoll's unrestricted period-six argument](https://arxiv.org/abs/0803.2836) is conditional. Periods 4 and 5 are excluded unconditionally by Morton and Flynn–Poonen–Schaefer, respectively. The [at-most-five-prime companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/26f2465daba3679fc9949daab5339ac2b0d91f7f/research/major-open-problems-2026-12-16/arithmetic/flynn-poonen-schaefer-five-denominator-primes.md) excludes those period-six possibilities when at most five denominator primes occur.

## 1. Sieve all lengths except eight under the six-prime bound

All denominators are positive reduced denominators. Let \(x_0,\ldots,x_{n-1}\) be a rational \(n\)-cycle and let \(d=\operatorname{den}(x_i)\). By Eliahou–Fares [*Some results on the Flynn–Poonen–Schaefer conjecture*, arXiv:1903.08865](https://arxiv.org/pdf/1903.08865), Proposition 2.1 and Theorem 2.12, the value \(d\) is common to all cycle points, \(\operatorname{den}(c)=d^2\), and \(4\mid d\) for \(n\ge3\). By their Corollary 3.11,
\[
 n\le 2^{\omega(d)}+2.
\]
Thus \(n\le66\) here. At a good prime \(p\nmid d\), reduce \(f_c,x_i\) modulo \(p\), and let \(m\) be the exact length of the reduced cycle and \(u\) its multiplier. Zieve's local theorem in the form of Eliahou–Fares, Theorem 2.11, allows \(n=m\) if \(u=0\); for \(u\ne0\) and \(r=\operatorname{ord}_{\mathbb F_p^\times}(u)\), it allows \(n=m,mr\), and possibly \(mrp^e\) with \(p^{e-1}\le 2/(p-1)\). For the odd good primes below, the last option only occurs as a necessary possibility for \(p=3,e=1\).

Use \(Q=\{3,5,7,11,13,17,19,23,29,31\}\). The coefficient and starting residue in the finite field are enumerated without assumptions beyond the necessary local test. For each \(7\le n\le66\), mark a prime bad if \(n\) is not in the entire list of possible good-prime periods. As independently replayed by the code in §3, the only period in this range that does not already force at least six odd primes to be bad is 8. Its list of forced odd bad primes within \(Q\) is exactly \(\{3,7,11,19,23\}\). Including the mandatory 2, the at-most-six-prime hypothesis therefore pins the support of \(d\) to \(\{2,3,7,11,19,23\}\); in particular 5 is good.


## 2. Eight-cycle obstruction at good 5

We give the full sign-valuation argument here to make clear that it applies to period eight. Write \(x_i=X_i/d\) in lowest terms, and number indices modulo eight. For each \(p\mid d\), put \(a_p=v_p(d)\). Proposition 3.2 of Eliahou–Fares shows \(X_i\equiv\pm X_0\pmod{p^{a_p}}\). These two signs are distinct, including at 2 since \(a_2\ge2\). Label their sequence by a binary word \(w^p\) with \(w_0^p=0\). Put \(\eta_p=0\) for odd \(p\) and \(\eta_2=1\). For matching classes \(v_p(X_i+X_j)=\eta_p\); for opposite classes \(v_p(X_i-X_j)=\eta_p\). Subtracting the two update equations gives
\[
 X_{i+1}-X_{j+1}=(X_i-X_j)(X_i+X_j)/d.
\]
It follows that at an equal-sign step the valuation of the difference decreases by \(a_p-\eta_p>0\). A distinct pair cannot have equal signs throughout its cyclic orbit, because then the difference valuation would strictly decrease and yet return to its original value. Each local word is therefore primitive (no period \(1,2,4\)). At an opposite-sign pair, let \(k\ge1\) be the least step to the next mismatch. At that mismatch the valuation of the difference is again \(\eta_p\). Reversing through the preceding \(k-1\) equal-sign steps and then using the update equation at the initial mismatch gives \(v_p(X_i+X_j)=a_p+(a_p-\eta_p)(k-1)\). Therefore, on setting \(k=0\) when the initial signs match, the valuation of \((X_i+X_j)/d\) is exactly
\[
 (a_p-\eta_p)(k-1).                                             \tag{1}
\]

Every \(X_i+X_j\), \(i\ne j\), is nonzero, because opposite cycle points would have the same successor. The product over unordered pairs of
\((f_c(x_i)-f_c(x_j))/(x_i-x_j)=x_i+x_j\)
is the sign of the permutation of the Vandermonde product. Consequently every prime divisor of \(X_i+X_j\) divides \(d\), as in Eliahou–Fares Corollary 2.6(i). At a good prime 5, none of these sums vanish modulo 5. In the quotient group \(\mathbb F_5^\times/\{\pm1\}\), which has order two, a denominator prime contributes to the normalized pair-sum residue only if it is congruent to \(\pm2\). By (1), each such prime contributes either the zero vector or the binary pair vector of its primitive congruence-sign word, with coordinates \(k-1\bmod2\). All exponent choices are covered, including the even-prime exponent \(a_2-1\).

The exhaustive alphabet of these 28-coordinate vectors, with zero added, has 121 distinct elements. There are 7201 distinct binary sums of two alphabet members. The only good-at-five reduced period-eight tuples allowed by Zieve and the nonzero pair-sum test are \((1,3,1,3,1,3,1,3)\) and its one-step shift, both with \(c=3\bmod5\). Their binary pair-sum vectors are 88090640 and 688450 in the lexicographic pair bit-packing used below. Neither is the binary sum of two elements of the two-vector sumset. Thus neither target is expressible by four alphabet vectors, or fewer since zero is allowed. This proves the general obstruction.

Finally, for the pinned support \(\{2,3,7,11,19,23\}\) from §1, only \(2,3,7,23\) are congruent to \(\pm2\bmod5\). There are at most four contributing primes and the general obstruction excludes period eight as well. This completes both claims.

## 3. Exact standalone JavaScript certificate

All arithmetic is integer arithmetic, with packed words of 28 bits, so bitwise XOR exactly implements binary addition and all packed values fit safely. The first part checks the sieve and enumerates all local targets; the last part includes every primitive binary sign word with first bit 0 and every possible sum of at most four through a two-sum meet-in-the-middle check. No external modules are required.

~~~js
function row(p) {
 const o=new Map;
 for(let c=0;c<p;c++)for(let x=0;x<p;x++){
 let z=x,u=1,m=0;do {u=u*(2*z)%p;z=(z*z-c+p)%p;m++;}while(z!==x&&m<p);
 if(z!==x)continue;
 let ns=[m]; if(u){let r=1,w=u;while(w!==1){w=w*u%p;r++;}ns.push(m*r);if(p===3)ns.push(3*m*r);}
 for(let n of ns){if(!o.has(n))o.set(n,[]);o.get(n).push([c,x,m]);}
 }return o;
}
const P=[3,5,7,11,13,17,19,23,29,31],tables=P.map(row);
const survivors=[];
for(let n=7;n<=66;n++){
 const bad=P.filter((_,i)=>!tables[i].has(n));
 if(bad.length<=5)survivors.push([n,bad]);
}
if(JSON.stringify(survivors)!=='[[8,[3,7,11,19,23]]]')throw Error('sieve');
const n=8,p=5,pairs=[];
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
let V=new Set([0]);
for(let k=0;k<256;k+=2){
 let w=Array.from({length:8},(_,i)=>(k>>i)&1);
 if([1,2,4].some(d=>w.every((x,j)=>x===w[(j+d)%8])))continue;
 let v=0;
 for(let [i,j] of pairs){
  let u=-1;
  if(w[i]!==w[j]){let t=1;while(w[(i+t)%8]===w[(j+t)%8])t++;u=t-1;}
  v=2*v+(u&1);
 }
 V.add(v);
}
let H=new Set;
for(let a of V)for(let b of V)H.add(a^b);
if(V.size!==121||H.size!==7201)throw Error('alphabet');
let tests=[];
for(let [c,x,m] of row(p).get(n)??[]){
 let z=x;
 let f=Array.from({length:n},()=>{let t=z;z=(z*z-c+p)%p;return t;});
 let a=pairs.map(([i,j])=>(f[i]+f[j])%p);
 if(a.includes(0))continue;
 let v=a.reduce((s,x)=>2*s+Number(x===2||x===3),0);
 if([...H].some(x=>H.has(x^v)))throw Error('compatibility');
 tests.push([c,x,m,v]);
}
if(tests.length!==2)throw Error('targets');
console.log(survivors,V.size,H.size,tests);
~~~

The independently replayed output is
~~~text
[[8,[3,7,11,19,23]]] 121 7201 [[3,1,2,88090640],[3,3,2,688450]]
~~~

The earlier five-prime and three-prime results and the finite-field/Zieve input are credited above. No conjectural period-six elimination or calculation at other residue groups is part of this manuscript.
