# The Long–Wagner 3-cube bound by a 19-site certificate

For an additive group $G$ put
$$
 Q(x,y,z)=\{x,y,z,x+y,x+z,y+z,x+y+z\}.
$$
Arguments may repeat. A 3-cube-free set $A$ contains no $Q(x,y,z)$.

**Theorem.** Suppose $G=\mathbb Z/m\mathbb Z$, where none of $3,5,7,11,13,19$ divides $m$. Every 3-cube-free subset has density at most $5/8$. Equality is possible exactly when $8\mid m$, in which case the unique extremizer consists of **all odd residues and all residues equal to 4 modulo 8**.

In particular this proves [Long–Wagner, Conjecture 5.1](https://arxiv.org/pdf/1810.01225#page=21) in $\mathbb Z/2^n\mathbb Z$ ($n\ge3$). The bound is strict when $n<3$. The finite test uses arbitrary generating triples, not only those of their Conjecture 5.2. The argument for high density among odd residues is [Ranđelović, Proposition 2 and Lemma 3](https://arxiv.org/pdf/2611.23559#page=3), with equality tracked below. His Theorem 1 also uses finite patterns, for a different bound. An earlier [formalized auxiliary theorem by sometik179 (2 October 2026)](https://prove2.me/theorems/1ebf3f86-4860-4bdd-b603-59334a63f028) proves the same $5/8$ bound in dyadic groups when more than three quarters of the odd layer is present. Here the new ingredient is one weighted finite pattern which closes the remaining odd-density range and allows a five-layer induction.

## 1. The certificate

For $t=1,\ldots,21$ use the weights in order
$$
 (2,2,2,2,1,2,2,2,1,1,1,2,1,2,1,1,0,1,1,0,2).
$$
Any subset of these integers containing no projective 3-cube (over the integers) has total weight at most $18$. The weights on sites of exact 2-valuation $0,1,2,3,4$ total $14,8,4,2,1$, respectively. Here is a complete integer-only certificate verifier. It suffices to retain the positive-weight sites. Each cube contained in these sites has all three generators in the sites, so the list of masks is exhaustive. The recurrence tests both membership choices at the next site and excludes only a branch already containing a whole forbidden mask.

```python
from itertools import combinations_with_replacement
w={1:2,2:2,3:2,4:2,5:1,6:2,7:2,8:2,9:1,10:1,
   11:1,12:2,13:1,14:2,15:1,16:1,18:1,19:1,21:2}
E=set()
for a,b,c in combinations_with_replacement(w,3):
    U={a,b,c,a+b,a+c,b+c,a+b+c}
    if U<=w.keys(): E.add(sum(1<<(t-1) for t in U))
E=sorted(E,key=int.bit_count)
def max_weight(i,S):
    if i==0: return 0
    best=max_weight(i-1,S)
    T=S | (1<<(i-1))
    if i in w and not any(T&e==e for e in E):
        best=max(best,w[i]+max_weight(i-1,T))
    return best
result=(len(E),[sum(w[t] for t in w if (t&-t)==1<<j) for j in range(5)],max_weight(21,0))
assert result==(179,[14,8,4,2,1],18),result
print(*result)
```

The output is `179 [14, 8, 4, 2, 1] 18`. The [standalone copy](long-wagner-certificate.py) includes the same assertions. An independent enumeration found 149,485 legal support subsets and the same maximum. The weights were found by finite optimization, not used as a proof of optimality; only this exact bound is needed.

## 2. Small odd density

We prove the theorem by induction on $r=v_2(m)$. If $r=0$, take $x$ uniformly in $G$. Then $\{t:w_t>0,\ tx\in A\}$ is cube-free as an integer pattern, since a cube maps to a cube even if different sums collide. Each multiplier of positive weight is a unit modulo $m$. Averaging gives $29|A|/m\le18$, strictly below the requested bound on density.

For $r\ge1$ put $L_i=2^i G\setminus 2^{i+1}G$ for $0\le i<r$, and $L_i=2^r G$ thereafter. Write $\alpha_i$ for the density in $L_i$ and $\beta_i$ for the density in $2^i G$. We have $\beta_i=(\alpha_i+\beta_{i+1})/2$ even after stabilization. For $x$ uniform among odd residues and $t$ of positive weight, $tx$ is uniform in $L_{v_2(t)}$, since the odd part is invertible and multiplication by $2$ carries each uniform layer to the next. Thus
$$
 14\alpha_0+8\alpha_1+4\alpha_2+2\alpha_3+\alpha_4\le18.
$$
Since $32G$ has smaller 2-valuation, $\beta_5\le5/8$ by induction. If $\alpha_0\le2/3$ this gives
$$
 32\beta_0\le18+2\alpha_0+\beta_5
 \le18+4/3+5/8=20-1/24<20.
$$

## 3. Large odd density and equality

Suppose $\alpha_0>2/3$. Following Ranđelović, no even $x$ has $x,2x\in A$, since some odd $z$ would have $z,z+x,z+2x\in A$ by the union bound, giving $Q(z,x,x)$. Thus $\alpha_i+\alpha_{i+1}\le1$ for every $i\ge1$, including the stationary layers. Also $2\alpha_0+\alpha_1\le2$ by averaging $Q(x,x,x)$ over odd $x$, since $3$ is invertible.

When $\alpha_0\le3/4$, these bounds yield
$$
 \beta_1=\sum_{i\ge1}2^{-i}\alpha_i
 \le(1+\alpha_1)/3,\qquad
 \beta_0\le 1/2+\alpha_0/6\le5/8.
$$
Indeed, weight the inequalities $\alpha_i+\alpha_{i+1}\le1$ by $2^{-i}/3$ for $i\ge1$ and add $\alpha_1/3$. The first inequality is strict: the stationary layer has odd cardinality so its density is strictly below $1/2$.

When $\alpha_0>3/4$, $A\cap 2G$ is sum-free. If even $x,y,x+y$ all belonged to $A$, some odd $z$ would have $z,z+x,z+y,z+x+y\in A$ by the union bound. Hence $A\cap 4G$ is sum-free in $4G$, so $\beta_2\le1/2$ (translate by a member to obtain a disjoint set). Now
$$
 4\beta_0=2\alpha_0+\alpha_1+\beta_2\le2+1/2.
$$
Equality requires $\beta_2=1/2$. In a cyclic group a sum-free set $S$ of density one half is the nontrivial coset of an index-two subgroup: $s+S=S^c$ for each $s\in S$, so its period subgroup contains $S-S$ and has size at least $|S|$, but is proper. Therefore $8\mid m$ and $A\cap4G$ consists of all residues $4\bmod8$. This rules out any $x\equiv2\bmod4$ in $A$, since $2x\in A$. Thus $\alpha_1=0$ and equality forces $\alpha_0=1$.

Conversely, the indicated set is cube-free modulo 8 and hence in every lift. Two even generators would sum to zero modulo 8, while two odd generators must sum to 4 modulo 8. In the latter case a further even generator makes the total zero, and three odd generators cannot have every pair summing to 4 modulo 8. $\square$
