# A constant ordered count for $`x_1+x_2-qy_1-qy_2`$

**Theorem.** For every integer $`q\ge2`$, every sufficiently large multiple of four occurs as the ordered representation count of this form at every positive integer, with all four variables in one infinite set $`A\subseteq\mathbb Z_{>0}`$. The sufficient threshold in this proof is independent of $`q`$. Any positive eventual constant is a multiple of four.

Put $`G(x,y)=x-qy`$ and $`g_A(t)=\#\{(x,y)\in A^2:G(x,y)=t\}`$. The full count is

```math
r_A(n)=\sum_t g_A(t)g_A(n-t).
```

At a positive target $`n`$, require $`g_A(t)`$ to be even for every $`t>0`$ with $`g_A(t)g_A(n-t)>0`$. Then $`4\mid r_A(n)`$. Two unequal summands have two orders and at least one summand is positive with even count. Equal summands contribute the square of an even count. Call a positive represented value $`t`$ dirty if $`g_A(t)`$ is odd. The construction repairs every dirty value involved at $`n`$ before filling and finalizing $`n`$.

For the necessity of the factor four, suppose $`r_A(n)=c>0`$ eventually. Each $`g_A(t)`$ is finite because a single fixed element $`y\in A`$ gives arbitrarily large represented values $`x-qy`$ to pair with $`t`$. At odd $`n`$ the terms pair off, so $`c`$ is even. At $`n=2t`$ the equal-summand term shows that $`g_A(t)`$ is even for every sufficiently large $`t`$. At every sufficiently large $`n`$ the larger summand of each paired term has even count, and the equal-summand term, when present, is the square of an even count. Hence $`4\mid c`$.

## The repair block

To repair a dirty value $`t>0`$, use independent parameters $`U`$ and $`V_b,W_b`$ for each $`b\in A`$. Adjoin the parameters themselves and the values

```math
X=qU+t,\qquad
Z_b=qU+qV_b+t-qb,\qquad
Y_b=qV_b+qW_b+t-qb,\qquad
T_b=2qW_b+t-qb.
```

The gradient of an expression is its vector of coefficients in the independent parameters. The only zero-gradient new $`G`$-value is $`G(X,U)=t`$, which adds one witness. The new zero-gradient positive full tuples, written as unordered pairs in the positive and negative slots, are

| Positive slots | Negative slots | Target | Ordered count |
| --- | --- | --- | ---: |
| $`X,X`$ | $`U,U`$ | $`2t`$ | 1 |
| $`X,a`$ | $`U,b`$ | $`t+a-qb`$ | 4 |
| $`Z_b,a`$ | $`U,V_b`$ | $`t+a-qb`$ | 4 |
| $`Y_b,a`$ | $`V_b,W_b`$ | $`t+a-qb`$ | 4 |
| $`T_b,a`$ | $`W_b,W_b`$ | $`t+a-qb`$ | 2 |

Here $`a,b\in A`$ are old. Every target in the table already had a representation because $`t`$ had an old witness. The growing positive $`G`$-values involved in the new tuples have two witnesses each. For any $`b`$, the paired equalities are

```math
\begin{aligned}
G(X,b)&=G(Z_b,V_b)=qU+t-qb,\\
G(Z_b,U)&=G(Y_b,W_b)=qV_b+t-qb,\\
G(Y_b,V_b)&=G(T_b,W_b)=qW_b+t-qb.
\end{aligned}
```

The remaining $`G`$-values in these tuples are $`t`$, an old $`G(a,b)`$, or the negative values $`G(a,U),G(a,V_b),G(a,W_b)`$. The gradient of each growing positive value and its constant term identify exactly the two displayed witnesses. For example, gradient $`qe_0`$ allows $`(X,b')`$ or $`(Z_{b'},V_{b'})`$ and the constant term fixes $`b'=b`$. The same check at gradients $`qe_b`$ and $`qf_b`$ gives the other two equalities.

To classify zero-gradient full tuples, call the old and parameter gradients low, namely zero and the unit vectors. Write $`e_0,e_b,f_b`$ for the coordinates of $`U,V_b,W_b`$. The remaining gradients are $`q`$ times the vectors

```math
R=e_0,\qquad E_b=e_0+e_b,\qquad F_b=e_b+f_b,\qquad L_b=2f_b.
```

With one positive high gradient, reduction modulo $`q`$ forces the other positive gradient to be old zero. The negative gradients must then be the two specified low gradients whose sum is the high gradient divided by $`q`$. For $`q\ge3`$, all high gradients have coordinate sum at least three, and for $`q=2`$ the only high gradient of coordinate sum two is $`2R`$, which is absent from the list $`R,E_b,F_b,L_b`$. This gives the last four rows of the table. With two positive high gradients and two negative low gradients, the coordinate sum after division by $`q`$ forces both positive gradients to be $`qR`$ and both negatives to be $`U`$, giving the first row.

For $`q\ge3`$, any sum of two positive low gradients that is divisible by $`q`$ is zero. When both positive slots have high gradients, their sum divided by $`q`$ has coordinate sum at most four and $`e_0`$-coordinate at most two. A negative high gradient $`qE_b,qF_b,qL_b`$ would have coordinate sum at least six, and $`qR`$ would have $`e_0`$-coordinate at least three. Neither can occur.

For $`q=2`$, two positive low gradients can have an even nonzero sum only if both are the same unit vector. The negative gradients then consist of that same unit and an old zero, giving a negative target. When both positives are high, write their gradients as $`2h_1,2h_2`$. If the negative pair uses $`2h_3`$ with $`h_3\ne R`$, coordinate sums force the other negative to be old and $`h_1+h_2=2h_3`$. The support for $`E_b`$ contains no other listed vector of coordinate sum two. On the support of $`F_b`$, only $`F_b`$ contributes to $`e_b`$. On the support of $`L_b`$, only $`L_b`$ occurs. Thus both positives equal that negative high value and the target is negative. If $`h_3=R`$, the two positive vectors must both contain $`e_0`$. The possibilities are $`R+R`$ with the other negative old, or $`R+E_b`$ with the other negative at $`V_b`$. The latter gives $`Z_b-X-2V_b=-2b`$. Two negative highs would both have to be $`2R`$ by coordinate sum and would require $`h_1+h_2=4e_0`$, which is impossible.

An essential tuple has nonzero net coefficient at each value it uses. Every full tuple with positive output is essential. For $`q=2`$, a zero net coefficient at a used value would consume both positive slots and one negative slot, and for $`q\ge3`$ every nonempty coefficient submultiset has nonzero sum. The proper forms needed below use at most two coefficients $`1`$ and at most two coefficients $`-q`$. Count only essential tuples for these forms. Among the three-slot forms, the new zero-gradient essential tuples for $`x+x'-qy`$ have positive values $`X,a`$ and negative value $`U`$ and give two orders at $`t+a`$. The ones for $`x-qy-qy'`$ use the positive and negative values obtained from the last four table rows by omitting $`a`$. They give seven orders at $`t-qb`$. These lists follow from the same gradient equations with the omitted slot having gradient zero. When $`q=2`$, tying the two positive slots to the negative slot in $`x+x'-qy`$ gives nonessential tuples, which are excluded. Both proper outputs already occurred on old values. In either list, every positive $`G`$-value obtained by choosing one positive and one negative value is either the repaired $`t`$ or one of the paired growing values. There are no new zero-gradient tuples for the same-sign proper forms or the one-slot forms.

## Fillers

Take a cycle with $`k=3`$ or $`k=4`$ vertices. For a prescribed positive $`n`$, use independent parameters $`P,U_1,\ldots,U_k`$, adjoin them and, for each edge $`ij`$, adjoin

```math
Q_{ij}=qU_i+qU_j+n-P.
```

Take the parameters in a direction with $`qU_i>P>0`$ for each $`i`$. The only new zero-gradient positive full tuples have positive values $`P,Q_{ij}`$ and negative values $`U_i,U_j`$. They give $`4k`$ orders at $`n`$. Each growing positive $`G`$-value used here is $`qU_i+n-P`$, attained by the two edges through $`i`$. Its gradient has $`P`$-coordinate $`-1`$ and $`U_i`$-coordinate $`q`$. Only the edge values can supply this gradient, after subtracting $`q`$ times the other endpoint. The complementary values $`P-qU_i`$ are negative.

The zero-gradient classification follows from the $`P`$-coordinate. When the positive slots have total $`P`$-coordinate zero, the only way for their total $`U`$-coordinate sum to reach $`2q`$ is to use $`P,Q_{ij}`$. Two negative slots with total $`P`$-coordinate zero are either of types old or $`U_i`$, or of types $`P,Q_{ij}`$. The latter would contribute $`2q^2`$ in the $`U`$-coordinates, which is too large. For $`q\ge3`$, a nonzero sum of two positive gradients of types old or $`U_i`$ has coordinate sum less than $`q`$, so it cannot cancel. For $`q=2`$, it cancels only by tying both positives to a negative at the same $`U_i`$, giving a negative target. The remaining positive $`P`$-coordinates are possible only when $`q=2`$. If the total is $`-2`$, both positive values are edge values. The negative pair must use an edge value and, by the total $`U`$-coordinate sum, an old value. The incidence vector of that negative edge must be the average of the two positive edge incidence vectors. Each has entries zero or one, which forces the same edge in all three slots and gives a negative target. If the total positive $`P`$-coordinate is two, both positive slots and one negative slot use $`P`$, and the other negative is old. The same equations with one or more slots omitted show that no essential proper form has new zero-gradient tuples. For $`q=2`$, the zero-coefficient ties in the three-slot form $`x+x'-2y`$ are excluded by essentiality.

## Placement and uniform bounds

For either operation, choose an integer direction in the open cone where every new value grows and the stated sign conditions hold. Exclude the finitely many hyperplanes perpendicular to nonzero gradients and to differences of unequal gradients of the relevant output expressions. A nonempty open cone contains a rational point outside those hyperplanes, which can be scaled to an integer direction. Far enough along the resulting ray, all new values are distinct and larger than every old value. Outputs with nonzero gradient can avoid any prescribed finite interval, as well as all already represented outputs for their respective forms. Expressions with distinct gradients evaluate to distinct numbers. Call new tuples with nonzero gradient side tuples. These avoidance choices are made separately at every operation, including for all signs of the proper outputs.

For side bounds, fix a gradient of a repair block and label a branch $`b`$ visible if its $`e_b`$ or $`f_b`$ coordinate is nonzero. There are at most four visible branches in any tuple. Fix a pattern assigning each slot to an old value, $`U`$, $`X`$, one of the five values of a specified visible branch, or one of the five values of an unspecified invisible branch. An invisible branch that is used occupies at least two slots. There are at most two such branches and only a bounded number of slot patterns.

On the two coordinates of a branch, the weights of $`V_b,W_b,Z_b,Y_b,T_b`$ are $`(1,0),(0,1),(q,0),(q,q),(0,2q)`$. The table lists every essential use of an invisible branch, obtained by equating the sum of positive weights to $`q`$ times the sum of negative weights.

| Contribution | Value |
| --- | --- |
| $`Z_b-qV_b`$ | $`qU+t-qb`$ |
| $`Y_b-qV_b-qW_b`$ | $`t-qb`$ |
| $`T_b-2qW_b`$ | $`t-qb`$ |
| $`2Z_b-2qV_b`$ | $`2qU+2t-2qb`$ |
| $`Z_b+Y_b-2W_b-2Z_b`$ when $`q=2`$ | $`-2U`$ |

For $`q\ge3`$, reduction modulo $`q`$ rules out positive low weights. The positive weight sum divided by $`q`$ has first coordinate at most two and second coordinate at most four. The negative high weights for $`Z_b,Y_b`$ have first coordinate $`q`$, and the weight for $`T_b`$ has second coordinate $`2q`$. Thus the negatives are low. With one positive high, matching the negatives gives the first three rows. With two positive highs, only two copies of $`Z_b`$ have combined weight sum at most $`2q`$, giving the fourth row.

For $`q=2`$, one positive weight can equal twice one or two weights only in the first three rows. Sums of two positive weights with both coordinates even come only from two occurrences of the same low weight or two high weights. Two occurrences of the same low weight tie both positive slots to a negative slot at the same value. Two high weights give a tied triple when the negative weight is one value. When the negative side has two values, two highs give the last two rows or a zero-coefficient tie. The last row uses all slots and is negative, so it is absent from the side counts of interest.

A row involving $`-qb`$ replaces at least two fresh slots by one old slot. If two invisible branches occur, each uses the first row and the old residual is $`-qb-qb'`$. The fourth row leaves only the injective residual $`-2qb`$. All other patterns reduce to the count of an old proper subform of strictly smaller arity than the original form, or to an empty residual of count at most one. A replacement consumes a positive slot and leaves at most one positive slot in the residual, so the residual is essential. With no invisible branch, fixing all fresh slots leaves an essential old tuple because the fresh and old values are disjoint. Fillers have at most nine fresh values, so simply fixing those slots suffices. Distinct gradients give distinct values after the generic placement. With $`K=33^4`$, the side count at any fixed output is at most $`K`$ times the greatest bound for essential counts of smaller subforms, including the empty form. Indeed, each repair slot has at most three common labels and five labels for each of at most six visible or invisible branch labels. This holds for all outputs of proper forms and for positive full outputs.

Use the singleton $`\{1\}`$ initially. The one-slot counts are at most one. For each two-slot form, an output receives side tuples at most once. Same-sign forms have no constant-gradient contributions, and $`G`$ receives at most one additional witness from a repair. Once $`t`$ is repaired, its multiplicity is even. A later side pair avoids its existing output, and a later repair targets a dirty value. The two-slot counts are therefore bounded by $`K+1`$.

For either three-slot form at a fixed output $`s`$, call a dirty $`t`$ involved if some essential tuple at $`s`$ contains a positive and a negative slot giving $`G=t`$. The first side block at $`s`$ contributes at most $`K(K+1)`$ tuples. There are at most two potentially involved values per tuple. An output that already exists cannot get more side tuples. Every fixed contribution at $`s`$ comes from repairing an involved dirty $`t`$. Its old witness, together with the old value $`a`$ at $`s=t+a`$ or the old value $`b`$ at $`s=t-qb`$, proves involvement. Every other involved positive $`G`$-value in a new fixed tuple has even multiplicity, by the explicit pairing above. No new dirty value becomes involved at $`s`$ after its first side block. Each repair adds at most seven tuples to $`s`$. The singleton has no involved positive value. This bounds the three-slot counts by $`15K(K+1)`$ for all $`s`$, whether positive or negative. The side bound for the full form now gives $`B=15K^2(K+1)`$ for the count at the first side block of a positive output.

## Scheduling and completion

At an already represented positive output $`n`$, a repair adds fixed tuples only if its dirty target $`t`$ is involved at $`n`$, meaning $`g_A(t)g_A(n-t)>0`$. The repaired $`t`$ becomes even, growing positive values in the new fixed tuples are even, and any old complementary positive value was already involved. A side output cannot reach an already represented $`n`$. Thus, before filling, at most $`2B`$ repairs add to a site initially represented by a side block, because there were at most two potentially dirty positive $`G`$-values per tuple when the site first appeared. At fixed $`n`$, a repair adds

```math
\mathbf{1}_{n=2t}+14g_A(n-t)
```

tuples. Since $`t`$ has an old witness, $`g_A(n-t)\le r_A(n)`$. In particular, a repair increases the count by a factor at most sixteen when it adds to an already represented site. The bound before filling is therefore $`B\,16^{2B}`$.

Visit $`n=1,2,\ldots`$. At stage $`n`$, arrange that side positive full outputs avoid $`[1,n]`$, then repair all dirty values involved at $`n`$. This finishes after finitely many repairs. An earlier finalized positive site had no dirty positive value involved, so it receives no fixed contributions from any repair. The count at the current site is now divisible by four. Choose any multiple $`c`$ of four at least $`B\,16^{2B}+24`$. The difference from the current count to $`c`$ is a nonnegative combination of twelve and sixteen, since every integer at least six is a nonnegative combination of three and four. Add the corresponding fillers at $`n`$. Their only fixed positive contributions are at $`n`$, and their growing positive values there have even multiplicity. Therefore the site is finalized with count $`c`$ and without an involved dirty value.

The union has count $`c`$ at every positive integer. Each tuple appears at a finite stage, and no finalized count changes. The set is infinite because a finite set has only finitely many output values.
