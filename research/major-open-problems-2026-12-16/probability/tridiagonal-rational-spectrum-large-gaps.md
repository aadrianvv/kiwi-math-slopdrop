# Exact Bernoulli Jacobi rational spectrum for every integer gap at least three

Together with the [gap-one](tridiagonal-rational-spectrum.md) and [gap-two](tridiagonal-rational-spectrum-gap-two.md) results, this gives the rational-spectrum law for every two-point integer diagonal distribution. No full-polynomial irreducibility claim and no separate ranking. Let H_n be a Jacobi path (all off-diagonal entries 1); diagonal entries are independent, each taking distinct integers a<b with b−a≥3 and probabilities q,p. In fact the following exact criterion is deterministic for each realized diagonal word.

For each near value c∈{a,b}, center eigenvalue c occurs iff n is odd and all odd-indexed entries equal c. Each side eigenvalue c−1 or c+1 occurs iff n≡2 mod3 and every index not divisible by 3 has diagonal c. The two sides of a given c occur together. No other rational eigenvalue exists.

Thus let I₂ be odd indices if n is odd, and I₃ the indices not divisible by 3 if n≡2 mod3 (treat the respective event as absent when the congruence fails). The exact probability of some rational eigenvalue is
  Σ_(w∈{q,p}, counted with multiplicity) [
      1_(n odd) w^|I₂| + 1_(n≡2 mod3) w^|I₃|
      − 1_(n≡5 mod6) w^|I₂∪I₃| ].
Events for opposite near values are disjoint because they require opposite words at index 1. In the doubly admissible case n=6j+5 the three sizes are 3j+3,4j+4,5j+5.

## Proof

A rational eigenvalue is integer by monicity. If an integer λ has |λ−a|,|λ−b|≥2, the projective transfer iteration x_0=∞, x_{i+1}=λ−V_(i+1)−1/x_i maintains |x_i|>1 (first finite value has |x₁|≥2), so cannot reach 0. Otherwise by the gap there is a unique near value c with λ−c=0,±1. Put E=T(λ−c), B=T(λ−c′) for the other value c′, and d′=c−c′ so B=U(d′)E with U(d′) translation by d′. In PSL₂(Z), E has order m=2 at λ=c, and m=3 at λ=c±1. In both cases E^(m−1) sends ∞ to 0.

The subgroup on E and U(d′) is the free product C_m*Z and its stabilizer of ∞ is exactly ⟨U(d′)⟩. This has a direct ping-pong proof: for E=T(1), X=(−1,2), Y=outside [−1,2] together with ∞, E and E² take Y into X while every nonzero power of U(d′) takes X into Y, since |d′|≥3. Conjugate by x↦−x for E=T(−1). For E=T(0), take X=(−1,1) and Y its strict outside plus ∞. In each case a reduced alternating word involving E sends ∞ to a finite point (start from the rightmost nontrivial E syllable, then alternate the two finite regions; the rightmost translations fix ∞), so is nonidentity and never fixes ∞. This proves both the free product and the stabilizer claim; translations alone supply the remaining elements. Replacing U(d′) by B=U(d′)E in the presentation preserves the free-product description, now with B the infinite cyclic generator.

A word in the allowed positive letters E,B sends ∞ to 0 exactly if its reduced form is E^(m−1)(B E⁻¹)^j for some integer j. Negative j have negative B powers in reduced form: on canceling the first E^(m−1) with the initial E in (E B⁻¹)^(−j) a B⁻¹ remains. Positive words cannot yield negative B powers. For j≥0, the target requires every E-run (both endpoints and every gap between B letters) to be congruent to m−1 modulo m; if a gap vanishes modulo m, positive B powers coalesce and cannot match the target. For j=0 the same condition is just the total all-E length. This criterion is equivalent to n≡m−1 modulo m with every index not divisible by m occupied by E: each B is at a multiple of m and arbitrary E's at those positions only increase complete runs by a multiple of m. The criterion proves every deterministic assertion and hence the probability formula. Product order can be reversed if using transfer matrices on columns, because n≡m−1 makes the prescribed index subset reversal-invariant.

Exact finite replay together with the gap-two companion:

```python
from itertools import product
N=11; I=[1]+[0]*N
def mul(a,b):return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(N+1)]
def plus(a,b):return [x+y for x,y in zip(a,b)]
def geom(a):
    s=I[:]
    for i in range(1,N+1):s[i]=sum(a[j]*s[i-j] for j in range(1,i+1))
    return s
def cont(w,l):
    a,b=1,0
    for v in w: a,b=(l-v)*a-b,a
    return a
for wa,wb in [(1,1),(2,3)]:
 X=[0,wa]+[0]*(N-1); Y=[0,wb]+[0]*(N-1)
 S=[0]*(N+1); A=S[:]
 for _ in range(N+1):
    S=mul(X,geom(mul(Y,mul(A,A))))
    A=mul(Y,geom(mul(X,mul(S,S))))
 G=geom(plus(mul(X,mul(S,S)),mul(Y,mul(A,A))))
 GF=mul(G,plus(mul(mul(S,S),geom(mul(mul(S,S),A))),mul(mul(A,A),geom(mul(mul(A,A),S)))))
 counts=[]
 for n in range(1,N+1):
    c=0
    for w in product((-1,1),repeat=n):
       p0=cont(w,0)==0
       c+=int(p0)*wa**w.count(-1)*wb**w.count(1)
       for l in (-1,1):
          assert (cont(w,l)==0)==(n%2==1 and all(w[i]==l for i in range(0,n,2)))
       if n%3!=2: assert not p0 and cont(w,-2) and cont(w,2)
    counts.append(c)
 assert counts==GF[1:],(counts,GF)
 print((wa,wb),counts)
for d in (3,4,7):
 for n in range(1,N+1):
  for w in product((0,d),repeat=n):
   for near in (0,d):
    for offset in (-1,0,1):
     m=2 if offset==0 else 3
     predicted=n%m==m-1 and all(w[i-1]==near for i in range(1,n+1) if i%m)
     assert (cont(w,near+offset)==0)==predicted,(d,n,w,near,offset)
print('gap>=3 all exact word checks pass')
```

This replay returns gap-two energy-zero fair counts 2,10,54,304 at n=2,5,8,11 and biased integer-weight counts 13,1025,87433,7770245; deterministic ±1 checks and all large-gap word tests pass. No numerical experiment is used for the proof.

The [standalone checker](tridiagonal-large-gap-check.py) repeats the displayed Python verification. An independent exact continuant replay checked 638,898 word-energy pairs with lengths through thirteen and gaps 3, 4, 5 and 7.
