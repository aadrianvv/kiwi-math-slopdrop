# Arbitrary sample size: a finite reduction for fixed endpoint order and the full order-two test

Use the notation and elementary parking, collision and orientation lemmas of the [forest note](sylvester-shaking-forest.md). Fix $h=a+b$. The result proved here is the weak shaking coefficient comparison $D(P,Q,a,b)\ge D(PQ,\varnothing,a,b)$ for **all** $m$ and $h=2$, and a sufficient finite test independent of $m$ for each fixed $h\ge1$. No claim for unrestricted $h$ follows from the finite reduction alone.

## 1. Reduction to at most $3h$ positions

By collision removal assume all interior labels distinct. The sites without an interior chip are called holes; there are $h$. Fix an orientation in the expansion of $d(S)d(T)$ and retain only its reciprocal edges $M$, a matching of $r$ consecutive-site edges. All orientations have a common factor independent of the target coloring in the sense that the weight of the given orientation is the same for every coloring respecting its pairs. The aligned (all red chips) side vanishes when $r>h$, since there can be at most $h$ blue targets.

For a target coloring, a marked site is displaced if its target color differs from its chip color. Group the terms on both sides by the exact set $D_0$ of displaced marks **outside** the sites of $M$. On the aligned side every member of $D_0$ needs a blue target at its own position, as does one site in each pair. Consequently if $|D_0|>h-r$ the aligned group vanishes and can be dropped.

All marks outside $D_0$ and the paired sites have their own target color, so can be parked immediately, with weight one. Subsequent walks ignore those occupied sites exactly: on the remaining ordered sites the hitting probabilities are still given by the same linear interpolation with respect to the actual coordinates. The two outside endpoints stay fixed. Thus only these positions need to be retained:
* the $h$ holes;
* the $2r$ paired sites (which may include holes);
* the $|D_0|$ other displaced marks.

There are at most $h+2r+h-r\le3h$ such positions. In this list the same matching still consists of disjoint consecutive pairs, and every marked site outside the pairs is required to be displaced. These conditions suffice to extend any target coloring back to its group, by giving every removed site its original chip color. This establishes the reduction, valid separately for each orientation and group. With zero or one retained interior label, exchange of colors gives equality. Otherwise the number $n$ of retained positions runs from $h+2$ through $3h$.

## 2. Local exact test

Index the retained sites by $I=\{1,\ldots,n\}$ with endpoints $0,f=n+1$ and arbitrary increasing abscissae. Let $K$ be the set of $n-h$ retained marked sites, with $P\sqcup Q=K$ the red and blue chips respectively. Let $S,T$ be the red and blue target sets partitioning $I$ and satisfying the two conditions above. Park all direct matches first. The remaining red list $P\setminus S$ has vacancies $S\setminus P$; the blue list $Q\setminus T$ has vacancies $T\setminus Q$. Park each list in increasing order.

For a displaced chip at $i$, let $l,r$ be the nearest remaining same-color targets to its two sides, using the absorbing endpoints when missing. A left success contributes $\Delta_{ir}/\Delta_{lr}$, a right success $\Delta_{li}/\Delta_{lr}$; skip the choice when it would be absorption. Remove the chosen target and continue. When the chips are exhausted let $W,Z$ be the remaining red and blue vacancies. They need a total of $a$ left and $h-a$ right endpoint marks. Sum over the possible number $b$ of left marks assigned to red: the first $b$ positions of $W$ and first $a-b$ of $Z$ receive the left marks, each contributing $1/\Delta_{0i}$; the remaining positions receive right marks, each contributing $1/\Delta_{if}$. This is precisely the endpoint sum defining $D$, without beta factors since they are common to the comparison. Sum the resulting terms over all permitted target partitions. Compare with the corresponding local sum for all marks red. If the aligned group has no terms, there is nothing to prove.

The [exact Python 3 certificate](sylvester-shaking-forest-two-certificate.py) covers $h=2$. By horizontal reflection it suffices to take $a=0,1$; by color reversal it suffices to put the least retained mark in $P$. The program represents each rational monomial by the signed exponents of its span factors, clears the common denominator by the maximum required powers, and expands every span into the sum of its consecutive gaps. It uses base $256$ to pack exponents; the maximum total degree is $17$. Equivalently a crude a priori bound is $7\cdot8\cdot 6/2=168$ since each term has at most six denominator factors over the possible $28$ intervals. All remaining coefficients are nonnegative in every case. The printed columns are $n$, comparisons, nonzero comparisons, nonzero polynomial coefficients, coefficient sum, largest coefficient, most negative coefficient or zero, largest degree, number of failed comparisons. There are $282$ comparisons, $279$ nonzero, no negative coefficients.


Run `python3 sylvester-shaking-forest-two-certificate.py`. Exact output:

```
4 [54, 51, 5525, 121001, 681, 0, 9, 0]
5 [144, 144, 107398, 35654264, 27815, 0, 13, 0]
6 [84, 84, 612984, 15950714648, 8079428, 0, 17, 0]
```
