# Two-column raising and smaller cutoffs for froberg-ci-12.md

This amendment uses the same A/B/C rank checks and the first five (instead of six) forms in the auxiliary restriction check. The standalone replay in froberg-ci-12-replay.md has passed end-to-end. To check the additional five-form rank, in check_aux replace the loop over forms by the first form only, and the table of expected outputs by the single case (18,(246,246,246)). Equivalent standalone code is included below.

The conclusion of froberg-ci-12.md holds in each of these ranges:

    min m≥ 3,600,  M≤1.0001m,
    min m≥ 5,000,  M≤1.001m,
    min m≥15,000,  M≤1.002m.

Thus all equal degrees d≥3,600 are covered. These are sufficient cutoffs, still not all degrees.

## Raising the seven degrees

In four variables the fifth form alone has rank 246 of 246 columns modulo the four pure eighth powers in degree 18. Thus five conditioned forms now suffice for the surjectivity auxiliary. Scaling as before gives surjectivity for five degree-D forms from total degree 21D/8−3. When raising these five degrees individually up to M, restrict to a linear hyperplane and use the four untouched forms; in three variables the same four powers and strong Lefschetz proof works without a fifth untouched form. Consequently any five generic conditioned forms with degrees between D and M give surjectivity from 21D/8−3+5(M−D). For the six-form injectivity auxiliary keep the original six-form check.

In five variables a single step may raise **two distinct** columns of F by multiplying both by the same general linear form ℓ. Match an element of I_t modulo ℓ using the five untouched columns. The remainder is ℓ times an element of I_{t−1}; old A one degree lower matches this quotient, and on multiplying back both newly raised columns already occur with the required ℓ. Thus the two raises together cost only one total degree. These specializations prove open properties, so one returns to generic independent data before the next step; test B uses its original single-column raises separately.

Write r_i=d_i−D and S=Σr_i. The number of such steps, allowing one-column steps too, can be taken as

    L=max(max_i r_i, ⌈S/2⌉).

For example, as long as two positive counts remain, decrement the two largest. If the current bound is L, their counts then drop to ≤L−1, and any third count is already ≤L−1 (otherwise the sum would exceed 2L). The new total is ≤2(L−1). With only one positive count left the assertion is immediate. For M≤(1+ε)m and r=m−D≤23 this gives

    L≤7r/2+3εm+1/2,

because S≤7r+6εm and max_i r_i≤r+εm. The resulting A threshold is 64q+⌈2q/5⌉−4+L; C, B and its threshold 65q−1 are unchanged.

## Arithmetic

All three ranges have βM<2.70m and m≥1000, so the same critical-window proof applies. For the restrictions 2M−1≤21D/8−3 is immediate and (7/120)D≥1+5(M−D) follows from D≥m−23, M≤(1+ε)m; the left-minus-right margins at the worst points are at least 90,149,607 respectively. To include T−1 and T in the two rank intervals it suffices that

    (α−161/60−3ε)m ≥ (7/2−161/60)r + 4/5,
    (65/24−β(1+ε))m + 1/2 ≥ (65/24)r,

where α=2.690675 and β=2.6907. At r=23 and the minimum allowed m in each range, the respective pairs of margins exceed (5.76,0.71), (2.12,12.92), (0.54,121.98), increasing with m. The criterion's lower bound 4e−4, the cycle lower bound and q≥5 are automatic.

## Exact additional five-form check

```python
def mons(t):
    for x in range(t+1):
        for y in range(t-x+1):
            for z in range(t-x-y+1):
                yield x,y,z,t-x-y-z
def red(t):
    return [u for u in mons(t) if max(u)<8]
p = 1009
s = 63841
forms = []
for i in range(2):
    L = []
    for u in mons(8):
        if max(u)>=5:
            s = (1664525*s+1013904223)%(1<<32)
            L.append((u,s%p))
    forms.append(L)
for t,expected in [(18,(246,246,246))]:
    R = {u:i for i,u in enumerate(red(t))}
    H = {}
    n = 0
    for L in forms[:1]:
        for m in red(t-8):
            n += 1
            v = [0]*len(R)
            for u,c in L:
                w = tuple(a+b for a,b in zip(u,m))
                if w in R:
                    v[R[w]] = c
            for i in range(len(v)):
                if v[i]==0:
                    continue
                if i not in H:
                    a = pow(v[i],-1,p)
                    H[i] = [(a*b)%p for b in v]
                    break
                v = [(x-v[i]*y)%p for x,y in zip(v,H[i])]
    print("restriction",t,len(R),n,len(H))
    assert (len(R),n,len(H))==expected

```
