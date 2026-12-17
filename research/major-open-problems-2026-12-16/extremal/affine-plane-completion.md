# Completing dense partial affine planes without a parallelism assumption

A partial affine plane of order $q\ge2$ has $q^2$ points, $q$ points per line, and at most one line on any pair of distinct points. Write $b=q^2+q-e$ for the number of lines. Two lines are called parallel if equal or disjoint; transitivity is **not** assumed.

**Theorem.** Every such plane with $e\ge1$ and
$$
                       q>(2e-1)^2 \tag{1}
$$
has a unique completion to an affine plane of order $q$ on its given point set. Its lines can be added one at a time: take a point lying on exactly $q$ lines and join it to its unjoined neighbors.

A consequence is a criterion for partial inversive planes in §4. No optimality of the constants is asserted.

**Comparison.** [Grace–Metsch–Van de Voorde (2026), §1, Theorems 2–4](https://doi.org/10.1016/j.jcta.2026.106197) summarize Dow's classical completion theorems. With transitive parallelism much stronger bounds are available, including their own main results. Without that assumption, the results quoted there treat $e=1,2$ and the small-deficit regime under extra hypotheses (a point of valency $q+1-e$ or a line consisting entirely of full-valency points). The argument below dispenses with all those extra hypotheses in (1). We use the classical small-deficiency geometry of nets, cf. [Bruck, *Finite nets II* (1963)](https://msp.org/pjm/1963/13-2/pjm-v13-n2-p05-s.pdf), but must extract a large net from an arbitrary partial plane before using that geometry. We give all details. Priority beyond the cited comparisons is provisional.

## 1. Extracting a net by centered incidence

Let $r_x$ be the number of lines through $x$ and $h_x=q+1-r_x$ its defect. Since lines through $x$ are otherwise disjoint, $h_x\ge0$. We have
$$
 \sum_x h_x=qe,\qquad
 |U_x|=(q-1)h_x,
$$
where $U_x$ is the set of points other than $x$ not joined to $x$ by a line. Full points ($h_x=0$) are joined to every other point; at most $qe$ points are not full.

Let $A$ be the adjacency matrix of the graph on the lines, two **distinct** lines adjacent when disjoint. The centered vectors $\mathbf1_L-\frac1q\mathbf1$ have Gram matrix $(q-1)I-A$. They lie in dimension $q^2-1$, hence the Gram matrix has nullity at least $q+1-e$. On each connected component the spectral radius of the adjacency matrix is at most $q-1$ by positive semidefiniteness and Perron–Frobenius. Each component attaining this value contributes exactly one to the nullity. Call these components singular. There are at least $q+1-e$ of them. On each singular component $\mathcal C$ the positive Perron vector gives, after scaling, weights satisfying
$$
 \sum_{L\in\mathcal C,\ L\ni x} w_L=1\quad\text{for all }x,
 \qquad \sum_{L\in\mathcal C}w_L=q. \tag{2}
$$
Indeed, a vector in the Gram kernel annihilates the centered incidence matrix. In particular every singular component has at least $q$ lines.

A component with all weights one is a parallel class partitioning the points. Every outside line meets each of its lines once, since it is in another component. The collection of these full parallel classes is thus a net. We claim its number of classes is $q+1-d$ with
$$
                            d\le 2e. \tag{3}
$$

To see this, for any line $L$ put $H_L=\sum_{x\in L}h_x$. Its closed neighborhood in the disjointness graph has size
$$
 1+\deg L=b-\sum_{x\in L}(r_x-1)=q-e+H_L. \tag{4}
$$
If $H_L=0$, every point $x$ outside $L$ lies on $q$ distinct lines meeting $L$, one for each point of $L$, since those points are full. Thus any line disjoint from $L$ itself consists entirely of full points; two such lines cannot meet, since at most one line through each outside point is disjoint from $L$. Consequently the closed neighborhood is a clique, and by (4) all its members have degree $q-e-1$. It is a whole component and not singular as $e>0$. In particular $H_L\ge1$ for every line of a singular component.

Now let $\mathcal C$ be a singular component with some weight not one. By (2) all weights are at most one. Remove the weight-one lines, which meet none of the other lines of $\mathcal C$. Let $h$ be the sum of the remaining weights. The remaining lines cover exactly $hq$ points, each with multiplicity at least two. Some remaining line has weight $w\le1/2$. Every other line meets this line at most once, so by (2)
$$
                      h\ge w+q(1-w)\ge(q+1)/2.
$$
Since $e<(q+1)/2$ under (1), a full point $x$ occurs among the $hq$ points, and at least two component lines pass through it. The closed neighborhoods of the component lines through $x$ partition $\mathcal C$: each line avoiding $x$ is disjoint from exactly one line through $x$, and that line belongs to the same component. Formula (4) implies $|\mathcal C|\ge 2(q-e+1)$.

Let $f$ be the number of such exceptional singular components. Counting lines gives
$$
 (q+1-e)q+f(q-2e+2)\le q^2+q-e,\qquad
 f(q-2e+2)\le e(q-1).
$$
Here $q-2e+2>0$ and $(e+1)(q-2e+2)>e(q-1)$ by (1), so $f\le e$. Removing those components from the count of singular ones proves (3). Also $d\ge1$, since $q+1$ full classes would already exhaust a complete plane.

## 2. Finding a point of defect one

Every line $L$ of that net has $H_L=e$ by (4), because its closed neighborhood is exactly its $q$-line class. Count the defect sums of *all* lines through any point $x$:
$$
 (q+1-d)e\le \sum_{L\ni x} H_L
 = (q-h_x)h_x+qe-\sum_{y\in U_x}h_y.
$$
The inequality uses the net lines alone, and the identity counts every joined point other than $x$ once. Equivalently
$$
 \sum_{y\in U_x}(h_y-1)\le(d-1)e-h_x(h_x-1). \tag{5}
$$
If no point had defect one, take any point with positive defect (there is one). It has at least $2(q-1)$ unjoined neighbors, all of defect at least two. By (5), $2q\le (d-1)e\le(2e-1)e$, contrary to (1).

## 3. The forced missing line

A transversal is a $q$-set meeting each net line once. All original lines outside the net are transversals. Take $x$ with $h_x=1$. Then
$$
                            T=\{x\}\cup U_x
$$
has size $q$ and is also a transversal. Indeed a net line through $x$ meets $T$ only at $x$. A net line avoiding $x$ has exactly one disjoint line through $x$ (its net parallel). The other $q-1$ lines through $x$ meet it at distinct points, leaving exactly one unjoined point.

We recall the net intersection argument. Set $a=q+1-d$, the number of classes. If two distinct transversals share $c\ge2$ points, a point belonging to just one of the two is joined by net lines to $a$ distinct points of the other, none shared. Thus $c\le q-a=d-1$. Two shared points are not joined in the net. The number of other points joined to neither by net lines equals
$$
 q^2-2-2a(q-1)+a(a-1)=q-2+(d-1)(d-2):
$$
each point has $a(q-1)$ net neighbors, and pairs of lines from different classes through the two points yield precisely $a(a-1)$ common neighbors. All $2q-c-2$ other points of the union of the transversals are counted. Hence $q\le c+(d-1)(d-2)\le(d-1)^2$, contradicting (1) and (3).

Thus $T$ meets each existing line at most once; it is not itself an existing line by definition of $U_x$. Add $T$. It is forced in any completion, since $x$ needs just one further line. This reduces $e$ by one and preserves (1) if the deficit is still positive. Induction reaches $e=0$, when every point is full and the incidence axioms of an affine plane hold (a line avoiding a point has exactly one parallel through that point). Each step was forced, proving uniqueness. $\square$

## 4. Inversive consequence

In a partial $3$-$(q^2+1,q+1,1)$ design let $e_P=q^2+q-b_P$, where $b_P$ circles contain $P$. If every $e_P$ is zero or satisfies $q>(2e_P-1)^2$, there is a unique completion to an inversive plane.

Indeed every derived plane (delete $P$ from all circles through it) has a unique completion by the theorem. In each completion there are fewer than $\sqrt q$ added lines, so each point lies on at most $\sqrt q$ of them and each added line has at least $q-(e_P-1)\ge\sqrt q$ points on no other added line. Apply [Grace–Metsch–Van de Voorde, Theorem 8(i)](https://arxiv.org/pdf/2505.23995#page=10). This is a new sufficient input to their gluing theorem, not a new gluing argument.
