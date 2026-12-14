# Multiplicity one under stretching Newell–Littlewood coefficients

*Research draft. Proposed proof, pending external review.*

For partitions $\lambda,\mu,\nu$ put
$$
 N(t)=\sum_{\alpha,\beta,\gamma}
 c^{t\lambda}_{\alpha\beta}\,
 c^{t\mu}_{\beta\gamma}\,
 c^{t\nu}_{\gamma\alpha},
$$
with the ordinary Littlewood–Richardson coefficients.

**Theorem.** If $N(2)=1$, then $N(2m)=1$ for all integers $m\ge1$, with no parity hypothesis. If $N(1)>0$ as well, then $N(m)=1$ for every $m\ge1$.

This proves both multiplicity-one clauses E(ii) and O(ii) of [R. C. King, *Stretched Newell–Littlewood coefficients*, Conjecture 1.1](https://www.numdam.org/item/10.5802/alco.186.pdf#page=4). For even total size, $N(2)>0$ implies $N(1)>0$ by [Jaewon Min, Theorem 1.2](https://arxiv.org/pdf/2409.00233#page=2), used only to phrase this stronger equivalence. For odd total size the odd stretches vanish by homogeneity. No positivity of coefficients of stretching polynomials is asserted.

We use Schofield determinants for quivers. The strategy of studying a base locus through kernels of general morphisms follows [Cass Sherman, *Quiver generalization of a conjecture of King, Tollu, and Toumazet*, §§4–8](https://arxiv.org/pdf/1603.05626), itself in the line of the quiver Fulton theorem. See also [Steven V Sam, *Symmetric quivers, invariant theory, and saturation theorems for the classical groups*](https://arxiv.org/abs/1009.3040) for symmetric quiver invariant theory and [Brett Collins, *Generalized Littlewood–Richardson coefficients for branching rules of GL(n) and extremal weight crystals*](https://arxiv.org/abs/1801.09170) for cyclic quiver multiplicities. We give the needed incidence arguments below. The main extra issue is that a kernel and its complementary quotient are correlated by duality. A flag count reduces the obstruction to a single case, where a chain decomposition removes the correlation.

**Scope of the comparison.** [Sam, Theorem 2.4](https://arxiv.org/pdf/1009.3040#page=7) gives a linear spanning result by Pfaffian semi-invariants (including ordinary determinants); Theorem 1.1 concerns factor-two saturation for classical groups. Spanning, even if available by determinants of the particular weight in question, does not rule out a common divisor on the locus where higher weights are nonzero. [Sam, Lemma 3.16(b) and Theorem 3.19](https://arxiv.org/pdf/1009.3040#page=20) use an expected-dimension hypothesis on a submodule Grassmannian; we do not assume such a hypothesis on a proposed divisor. [Collins, Lemma 3.2](https://arxiv.org/pdf/1801.09170#page=7) uses the ordinary, unfolded even-sun quiver. The folded arrow spaces below are constrained by transpose; an ordinary multiplicity-one theorem does not directly apply to this restriction. [Belkale–Kumar–Ressayre, Theorem 1.4](https://arxiv.org/pdf/1004.4379#page=2) starts with a multiplicity-one deformed Schubert product and gives rigidity for the associated Levi invariants. That is a different hypothesis from the single doubled tensor multiplicity here.

## 1. The quiver statement

Work over $\mathbb C$ and use “general” in the Zariski sense. Let $Q$ be a finite acyclic quiver with an involution $*$ reversing arrows, **free on both vertices and arrows**. For example if $a:i\to j$ then $a^*:j^*\to i^*$. Write $V^*$ for the representation with spaces $(V_{i^*})^\vee$ and arrow maps the transposes of the ones at the mates. The same star notation denotes the induced transpose of block families. On dimension vectors $t^*_i=t_{i^*}$. A self-dual representation here has fixed perfect symmetric pairings of mate spaces and satisfies $V_a=V_{a^*}^\vee$ in dual bases. The allowed changes of basis are arbitrary on one vertex of each pair and inverse transpose at its mate. Its representation space is affine.

For ordinary representations $M,W$, with dimension vectors $v,\beta$, set
$$
 \langle v,\beta\rangle=\sum_i v_i\beta_i-\sum_{a:i\to j}v_i\beta_j,
\quad
 d_{M,W}:\bigoplus_i\operatorname{Hom}(M_i,W_i)
      \to\bigoplus_{a:i\to j}\operatorname{Hom}(M_i,W_j),
 \quad f\mapsto (W_af_i-f_j M_a)_a.
$$
Write $\operatorname{Hom}(M,W),\operatorname{Ext}(M,W)$ for its kernel and cokernel. Their dimension difference is the Euler pairing. A subrepresentation $K\subset M$ induces a surjection $\operatorname{Ext}(M,W)\to\operatorname{Ext}(K,W)$, simply by extension of arbitrary arrow blocks as linear maps. The analogous assertion holds for a quotient of the second input.

Fix an ordinary dimension vector $\beta$ for which $\theta(v)=\langle v,\beta\rangle$ is anti-invariant: $\theta(v^*)=-\theta(v)$. Call $M$ admissible if $\theta(\dim R)\ge0$ for every subrepresentation $R\subseteq M$. For self-dual $M$, $\theta(\dim M)=0$.

**Proposition.** On the space of self-dual representations of fixed dimension, suppose a general point is admissible. Then $\det d_{M,W}$ is nonzero for general $M,W$. No irreducible divisor whose general point is admissible can lie in the common zero locus of these determinants as $W$ varies over ordinary representations of dimension $\beta$.

The auxiliary result used first is:

**Flag lemma.** Fix an ordinary filtration
$$
 0=F_0\subseteq F_1\subseteq\cdots\subseteq F_s=F\subseteq M
$$
of the spaces at the vertices, with a symmetric pairing of mates only on $M/F$. Take all arrow maps preserving the filtration and self-dual on that last quotient, with no other constraints. If a general such $M$ is admissible, then for independently general $M,W$ one has $\operatorname{Ext}(M,W)=0$.

We allow $F=0$ or $M/F=0$. In particular the flag lemma for $F=0$ proves the first assertion of the proposition. We prove the lemma by induction on total dimension, the zero case immediate, and then the divisor assertion using the same argument.

## 2. Kernel incidence

Write $\mathcal A$ for the affine space of allowed $M$. There are two settings:
* For induction use $Z=\mathcal A$, $c=0$.
* For the divisor assertion take $F=0$ and suppose a divisor $Z$ as in the forbidden case exists, $c=1$. Here the flag lemma will already be proved.

Take $(M,W)$ general in $Z\times\operatorname{Rep}(\beta)$. Suppose $r=\dim\operatorname{Ext}(M,W)>0$. This holds automatically in the divisor case by the square determinant. Since $M$ itself is an allowed subrepresentation, $\theta(\dim M)\ge0$; thus there is a nonzero general morphism $f:M\to W$. Put $K=\ker f$, $Y=M/K\subset W$, and $k=\dim K,\ y=\dim Y$. Retain the dimensions of the induced filtration pieces $K_p,Y_p$ (here and below these denote graded pieces, including the last piece $p=s+1$). In the self-dual quotient $M/F$, retain also the dimension vector $t$ of the radical
$$
 T=\bar K\cap\bar K^\perp,\qquad \bar K=(K+F)/F .
$$
These are subrepresentations, by self-duality. All the indicated dimensions are the generic ones: on an open subset of $Z\times\operatorname{Rep}(\beta)$ where $\dim\operatorname{Hom}(M,W)$ is constant, the morphisms form a vector bundle. First take the maximal ranks of the vertex maps on this bundle, then the generic filtration intersections and radical dimensions on the resulting open set. They are constant after shrinking further by ordinary matrix rank conditions. Use the same data throughout the incidence, allowing the spaces to vary. In dual adapted bases the last quotient has the orthogonal block description
$$
 T,\quad U,\quad U',\quad T^*,
\qquad
 \bar K=T+U,\quad \bar K^\perp=T+U'.
$$
Here and below such sums specify spaces, not splittings of representations. The two middle blocks are nondegenerate and mutually orthogonal, and the outside pair is hyperbolic. In these four blocks the arrow family necessarily has the form
$$
 \begin{pmatrix}
 T & a & b & z\\
 0 & U & 0 & a^*\\
 0 & 0 & U' & b^*\\
 0 & 0 & 0 & T^*
 \end{pmatrix},
 \qquad U=U^*,\quad U'=(U')^*,\quad z=z^* .
 \tag{1}
$$
In particular $T$ is an ordinary freely varying representation. All other entries displayed in the upper part of (1) vary freely subject to those identifications.

Let $\mathcal I$ parameterize $(M,K)$ of these data. Define
$$
 E=\sum_{p\le q}\langle\dim K_q,\dim Y_p\rangle,\qquad
 x=\langle t,t^*\rangle .
$$
Then $\mathcal I$ is irreducible and
$$
 \dim\mathcal I=\dim\mathcal A+E-x/2 . \tag{2}
$$
Here are details of the count. At the vertices the ordinary filtered Grassmann stratum has dimension $\sum_{i,p\le q}(\dim K_{q,i})(\dim Y_{p,i})$: choose subspaces on the graded pieces and lift into the earlier quotient blocks. In the last quotient, fixing the radical costs $\tfrac12\sum_i t_it_{i^*}$. Indeed, on a mate pair choose the first subspace freely; the second must meet its annihilator in dimension $t_{i^*}$, a Grassmann stratum of codimension $t_{i^*}t_i$ since the restriction pairing has left and right kernels of these dimensions. These strata are irreducible and transitive under the permitted filtered basis changes. At the arrows, requiring $K$ invariant imposes the vanishing of the blocks from $K_q$ to $Y_p$, $p\le q$. In the last quotient the four forbidden blocks are $T\to U'$, $T\to T^*$, $U\to U'$ and $U\to T^*$. Their transposed mates are respectively $U'\to T^*$, $T\to T^*$, $U'\to U$ and $T\to U$. Hence only $T\to T^*$ is counted twice. The transpose requirement exists only on the last quotient; earlier blocks cannot duplicate a condition. Thus the cost is the ordinary arrow sum less $\tfrac12\sum_{a:i\to j}t_i t_{j^*}$. This proves (2) and irreducibility, since the arrow fibers are linear spaces of constant dimension. In particular $x$ is even: both the vertex sum and the arrow sum pair off under the fixed-point-free involutions. We use neither this count nor the sign argument below for a quiver with a fixed vertex or a fixed arrow.

Extend $\mathcal I$ by choosing vertexwise injections $Y\to W$ and arrows of $W$ making this a morphism. This adds
$$
 \dim\operatorname{Rep}(\beta)+\langle y,\beta\rangle
$$
dimensions: the injections are open conditions, and fixing the arrows on the embedded spaces imposes the ordinary independent column conditions. This extended incidence is still irreducible. Its image closure in $\mathcal A\times\operatorname{Rep}(\beta)$ is $Z\times\operatorname{Rep}(\beta)$. Indeed it contains a general point there by construction; for $c=1$ the whole image lies in the zero set of the nonzero universal determinant since $f\ne0$, and the specified irreducible divisor is already a component. The general fiber has dimension $\dim\operatorname{Hom}(M,W)$ by the choice of general $f$ (its kernel and the induced injection are determined by $f$). Consequently
$$
 r=E-x/2+c-\langle k,\beta\rangle .
$$
The image closure of $\mathcal I$ itself is $Z$, since the extension is possible over every $(M,K)$. For fixed general $M$ its fiber has dimension $E-x/2+c$ and lies in the Grassmannian of subrepresentations. Its tangent space at $K$ is contained in $\operatorname{Hom}(K,Y)$: differentiate invariance for a graph over the given subspace. We obtain
$$
 E-x/2+c\le \dim\operatorname{Hom}(K,Y)
 \le\dim\operatorname{Hom}(K,W)
 \le\langle k,\beta\rangle+r=E-x/2+c ,
 \tag{3}
$$
using the surjection on cokernels. In particular $\dim\operatorname{Ext}(K,W)=r$.

## 3. Removing correlation

In the general incidence, $K$ and $Y$ have freely varying filtered arrows, except that the last blocks are
$$
 K_{s+1}=\begin{pmatrix}T&a\\0&U\end{pmatrix},\qquad
 Y_{s+1}=\begin{pmatrix}U'&b^*\\0&T^*\end{pmatrix}
 \tag{4}
$$
as in (1). In particular the only linkage between them is the shared $T$. This follows directly by choosing the earlier blocks preserving $K$ and the filtration: the arrows on the subrepresentation and quotient are arbitrary allowed blocks, and unused extension blocks are free. One may fix adapted bases, as all the assertions are invariant under transport. The arrows on $W$ are arbitrary subject to the embedding of $Y$.

**Decoupling** replaces $T,T^*$ in (4) by $T_1,T_2^*$ for independently general ordinary representations of dimension $t$. We retain the injection construction for $Y\subset W$, without requiring a reconstruction of $M$. We will show that the general dimension of $\operatorname{Hom}(K,Y)$ does not decrease. This suffices: the general dimension of $\operatorname{Hom}(K,W)$ cannot increase by upper semicontinuity, and equality in (3) then forces it to stay unchanged. After decoupling, $K$ is general for the flag family with the earlier induced filtration extended by the inverse image of $T_1$, leaving last self-dual quotient $U$. It is independent of $W$, which is still general since its parameterization was already dominant before decoupling. This $K$ is generically admissible: its marginal family did not change and it was a subrepresentation of $M$. The induction hypothesis (respectively, the flag lemma in the divisor case) would contradict $\dim\operatorname{Ext}(K,W)=r>0$ since $K$ is strictly smaller than $M$.

To prove the claim, restrict $d_{K,Y}$ to filtration-preserving vertex and arrow blocks for the original $s+1$ levels. Its Euler characteristic is $E$. Projection onto the $T_1\to T_2^*$ block commutes with the differential and is surjective in the arrow space, so the cokernel maps onto $\operatorname{Ext}(T_1,T_2^*)$. It follows, both before and after decoupling, that
$$
 \dim\operatorname{Hom}(K,Y)\ge E+\dim\operatorname{Ext}(T_1,T_2^*)
 \ge E+\max(0,-x).
 \tag{5}
$$
For $c=0$ this is at least $E-x/2$, proving the claim by (3) and completing the flag lemma. For $c=1$, (3) and (5) suffice unless $x=0$, since $x$ is even. We are now in the unfiltered case $F=0$, with $x=0$ and $\dim\operatorname{Ext}(T,T^*)\le1$.

In fact
$$
 \operatorname{Hom}(T,T^*)=0 .
 \tag{6}
$$
Indeed its dimension equals that of the cokernel since $x=0$. For general ordinary $T$ it is even. To see this, transpose preserves the space of morphisms $p:T\to T^*$. Choose $\epsilon_i=\pm1$ with $\epsilon_{i^*}=-\epsilon_i$ and nonzero arrow scalars $c_a$ with $c_{a^*}/c_a=\epsilon_j/\epsilon_i$ for $a:i\to j$. This is consistent on each free arrow pair. Replacing $T_a$ by $c_aT_a$ and $p_i$ by $\epsilon_i p_i$ gives an isomorphism of morphism spaces interchanging symmetric and skew morphisms; the rescaling preserves generality. This proves (6).

## 4. The residual case: chain lifting

We give the remaining decoupling argument for (4) with no earlier levels and with (6). It applies independently of the dimension comparison (3).

Take general coupled data $(T,U,U',a,b)$ and a general morphism $h:K\to Y$. By (6),
$$
 h=\begin{pmatrix}p&d\\0&r_0\end{pmatrix},
$$
where $p:T\to U'$ and $r_0:U\to T^*$ are morphisms and $d:U\to U'$ is a family of vertex maps. To write its equations and their transposes, use two blocks with a $\mathbb Z/2$ grading. Put
$$
 H=T_1\oplus T_2,\quad B=U'\oplus U,\quad
 P=\begin{pmatrix}p&0\\0&r_0^*\end{pmatrix},\qquad
 D=\begin{pmatrix}0&d\\d^*&0\end{pmatrix},\qquad
 J=\begin{pmatrix}0&a\\ b&0\end{pmatrix}.
$$
Initially $T_1=T_2=T$. Here $P:H\to B$ and $D:B\to B$ are vertex maps, $J$ is an arrow family from $B$ to $H$, and $B=B^*$, $D=D^*$. For each arrow $\eta:i\to j$ the equations are
$$
 B_\eta P_i=P_j H_\eta,\qquad
 B_\eta D_i-D_jB_\eta=P_jJ_\eta-(J^*)_\eta (P^*)_i .
 \tag{7}
$$
The top-right block of the second equality is exactly the remaining morphism condition, and the bottom-left the negative transpose of the corresponding equation at the mate. Thus solving (7) with independent $T_1,T_2$, block diagonal $B$, and off-diagonal $J$ produces a morphism for the decoupled data.

For integers $k\ge0$ put $L_k=\sum_{q=0}^k D^q\operatorname{im}P$ vertexwise, $L_{-1}=0$, and $L=\bigcup_k L_k$. At our coupled point these are subrepresentations and
$$
 P^*D^kP=0,\qquad D^kP:H\longrightarrow L_k/L_{k-1}
 \text{ is a morphism modulo } L_{k-1}.
 \tag{8}
$$
Indeed $P$ is a morphism; $P^*P=0$ by (6). Inductively expand $B_\eta D_i^k-D_j^k B_\eta$ by telescoping and apply to $P_i$. In (7) the terms involving $P^*D^qP$ for $q<k$ disappear, leaving only images in $L_{k-1}$. This proves the subrepresentation and morphism assertions at step $k$. Since $P^*$ is a morphism killing $L_{k-1}$, the composite to $H^*$ is zero again by (6). In particular $P^*L=0$.

Let $C_k$ be the kernel in $H$ of this map to $L_k/L_{k-1}$. The $C_k$ form an increasing flag ending at $H$, by applying $D$ to any relation. They are subrepresentations by (8). Furthermore they split as flags on the **two separate copies** of $T$: $P$ preserves grading, $D$ reverses it, and each $L_{k-1}$ is graded. Denote these separate flags by $C^1_\bullet,C^2_\bullet$.

### Linear lifts keeping the morphism fixed

Perturb the arrows of $H$ by arbitrary grading-preserving maps $A_\eta:H_i\to H_j$ carrying each $C_{k,i}$ into $C_{k,j}$. We show there exist linear choices of perturbations to $B,J$ preserving (7) with $P,D$ unchanged.

At each vertex choose a homogeneous basis of $H$ adapted to the increasing kernel flag. An input $u$ first belonging to $C_\ell$ has length $\ell$. Length zero means $Pu=0$. For $\ell>0$ there is a chain $v_0,\ldots,v_{\ell-1}$ starting at $v_0=Pu$ such that
$$
 v_m\equiv D^m Pu\pmod {L_{m-1}},\qquad
 Dv_m\equiv v_{m+1}\pmod{\operatorname{im}P},\qquad v_\ell=0
$$
(the second congruence includes $m=\ell-1$). In fact write $D^\ell Pu=\sum_{q<\ell}D^qPu_q$ and set $v_m=Dv_{m-1}-Pu_{\ell-m}$ for $1\le m\le\ell$. All choices can be homogeneous. These chains together give a basis of $L$ since their level-$m$ terms form a basis modulo $L_{m-1}$ of $L_m$. Choose also a graded complement $R$ to $L$ with $DR\subseteq R+\operatorname{im}P$. To construct one, take a graded section $\sigma:B/L\to B$ and write the error $D\sigma-\sigma\bar D$ at levels $m$ of each chain, where $\bar D$ is induced on the quotient. For $m=\ell-1,\ldots,1$ eliminate the current level-$m$ error by subtracting the corresponding level-$(m-1)$ term from $\sigma$. This does not alter higher levels or those of other chains modulo level zero.

Now lift $A_\eta$ to $X_\eta:B_i\to L_j$ by sending each input's chain to the same combination of target chains, matching levels and interpreting missing levels as zero. Set $X_\eta=0$ on $R_i$. This works since $A_\eta$ sends an input of length $\ell$ to a combination of inputs of length at most $\ell$. Thus $X_\eta$ preserves grading,
$$
 X_\eta P_i=P_j A_\eta,\qquad
 X_\eta D_i-D_jX_\eta=P_j Z_\eta
$$
for an off-diagonal $Z_\eta$ chosen by linear lifting from $\operatorname{im}P_j$. Also $(P^*)_j X_\eta=0$. Adding the transposed mate, the perturbations
$$
 \Delta B=X+X^*,\qquad \Delta J=Z
$$
therefore satisfy (7) with $\Delta H=A$: indeed $X^*P=0$ and the commutator for $X^*$ contributes exactly $-Z^*P^*$. These are actual linear lifts, not merely solutions of tangent equations with the rank of $h$ unconstrained.

### Why the generic dimension is retained

Let $\mathcal B$ be the affine parameter space of decoupled data $(T_1,T_2,U,U',a,b)$, and $\mathcal B_0$ its coupled diagonal. Over an open set of $\mathcal B_0$ the space of morphisms is a vector bundle of rank $d_0$, the general coupled dimension. Use a general point of its total space as above. The flags $C^1,C^2$ vary algebraically there on shrinking the open set of the total space: only finitely many ranks and kernels of matrices are involved. The map from this total space to the ordinary representation $T$ is the morphism-bundle projection followed by a coordinate projection, hence a submersion. Thus an arbitrary infinitesimal perturbation of $T$ can be realized together with a variation of that flag, by differentiating on this open set. After an infinitesimal change of basis fixing the flag in place, such a perturbation preserves the flag. Equivalently, arbitrary arrow variations of $T$ are sums of flag-preserving variations and changes of basis, separately for each flag.

Use the above construction, varying the starting point of the coupled morphism bundle, adjoining all flag-preserving perturbations $A$ independently for the two copies, and then making arbitrary independent basis changes on $T_1,T_2$ (with their induced actions on the data and the morphism). This gives a family in the decoupled morphism incidence. All choices are algebraic on a neighborhood of the general starting point after fixing nonsingular minors for the adapted bases, chain operations and linear lifts; equivalently these are local frames and solutions of constant-rank systems. The parameter space is smooth there: the preserving perturbations form a vector bundle, and the basis changes belong to general linear groups.

At zero perturbation and identity changes of basis the differential to $\mathcal B$ is onto. Indeed both $T$ coordinates can be varied arbitrarily and independently by the preceding paragraph and the linear lifts; the remaining coordinates can be adjusted freely using the original coupled bundle. In addition the differential into the full incidence has $d_0$ independent vertical directions from varying the original morphism alone. The image therefore dominates $\mathcal B$ and has dimension at least $\dim\mathcal B+d_0$. Here we use the elementary characteristic-zero rank bound for an algebraic map on a smooth source (or the local complex analytic rank bound). The general decoupled morphism space consequently has dimension at least $d_0$. This proves the last case of decoupling and hence the proposition.

## 5. Relative invariants and the folded six-sun

For the given self-dual dimension vector let
$$
 \chi(g)=\prod_{i\in Q_0}\det(g_i)^{\theta(e_i)}
$$
on the permitted group of basis changes; $e_i$ denotes a vertex unit vector. Thus the exponent is doubled when the product is written using just one vertex of each pair. By change of bases, $F_W(M)=\det d_{M,W}$ obeys $F_W(gM)=\chi(g)F_W(M)$. Indeed on the domain of $d$ the change is $f_i\mapsto f_i g_i^{-1}$ and on the codomain right multiplication by $g_i^{-1}$ on every arrow out of $i$.

We claim that if the polynomial relative invariants for $\chi$ have dimension one, then the same holds for $\chi^m$ for all positive integers $m$. First, nonvanishing of any positive-power relative invariant at $M$ implies admissibility. For a subrepresentation take its radical $T$ with respect to the self-dual pairings; the subrepresentation modulo $T$ is self-dual, so its contribution to $\theta$ is zero. Weight $T$, a nondegenerate middle complement representing $T^\perp/T$, and a dual complement by $+1,0,-1$ respectively, using powers of a parameter $z$. Since $T\subseteq T^\perp$ are subrepresentations, the transformed arrows have a finite limit as $z\to0$. The character is $z^{2\theta(\dim T)}$, proving the inequality. Also the only polynomial invariants for the trivial character are constants: if $l_i$ increases strictly along arrows, scalar weights $l_i-l_{i^*}$ give every arrow positive degree and contract the space to zero.

Let $F$ span the weight $\chi$ space. If $G$ is a polynomial of weight $\chi^m$ independent of $F^m$, then $F$ is nonconstant and $G/F^m$ cannot be a polynomial, by the preceding observation. Take
$$
 k/b=\min_{P\mid F}\frac{\operatorname{ord}_P G}{\operatorname{ord}_P F}<m
$$
over irreducible factors, with integers $b>0,k\ge0$. Then $G^b/F^k$ is a polynomial of positive weight exponent $mb-k$ and is generically nonzero on some minimizing divisor $P=0$. Its general point is therefore admissible, as is a general point of the ambient space by $F$. But all $F_W$ are multiples of $F$, contrary to the proposition. This proves the claim.

Finally use three partitions $(\lambda^1,\lambda^2,\lambda^3)=(\lambda,\mu,\nu)$ in that order, padding to common length $n\ge1$. Take three positive arms with dimensions $n\to n-1\to\cdots\to1$, and negative arms their duals with reversed arrows. Add all arrows from the negative central vertex of arm $j$ to the positive central vertex of arm $i$ for $i\ne j$, where central means dimension $n$. The involution interchanges signs and transposes the ordered central pairs. No vertex is fixed, the arm arrows come in disjoint pairs, and on the central arrows only a diagonal ordered pair could be fixed; those pairs were excluded. Put
$$
 \theta(e_{+i,q})=\lambda^i_q-\lambda^i_{q+1},\qquad
 \theta(e_{-i,q})=-\theta(e_{+i,q}),\qquad \lambda^i_{n+1}=0.
$$
The ordinary dimension vector solving $\theta=\langle -, \beta\rangle$ is
$$
 \beta_{+i,q}=\lambda^i_1-\lambda^i_{q+1},\qquad
 \beta_{-i,q}=\sum_{j\ne i}\lambda^j_1-\lambda^i_q.
$$
These formulas follow by the outgoing-arrow sums in the Euler pairing. All entries are nonnegative when $N(2)>0$: the first part of each doubled output is at most the sum of the first parts of its two LR inputs, which are contained in the other two doubled outputs.

Let $\eta(g)=\prod_{i,q}\det(g_{+i,q})^{\theta(e_{+i,q})}$, so $\chi=\eta^2$. On the folded space, polynomials with $f(gM)=\eta(g)^t f(M)$ have dimension $N(t)$. Here is the calculation. With $V_{i,q}$ the positive vertex spaces, the independent central tensors lie in $V_{i,n}\otimes V_{j,n}$ for unordered pairs; arm tensors lie in $V_{i,q-1}\otimes V_{i,q}^\vee$. Equivalently calculate multiplicity of $\eta^t$ in the symmetric algebra of these tensor spaces, by duality with the polynomial algebra. Cauchy's formula assigns one partition to each tensor, on both ends. At the positive arm vertex of size $q<n$, a partition $\rho$ from the larger neighbor and a partition $\xi$ from the smaller one give
$S_\rho V_{i,q}\otimes(S_\xi V_{i,q})^\vee$. The required determinant occurs once exactly if $\rho=\xi+(t\theta(e_{+i,q}))^q$, padding by zeros; for $q=1$ take $\xi$ empty. Thus at the central vertex the product from its two central tensors must contain exactly the Schur type $t\lambda^i$ after accounting for the outgoing arm and determinant. Its multiplicity is the LR coefficient of that type. Summing the product over the three shared labels gives exactly $N(t)$, also when $n=1$ with empty outgoing arms.

Applying the claim for $\chi$ proves the even-stretch assertion. If $N(1)>0$, multiplication by a fixed nonzero polynomial of weight $\eta$ injects each odd weight space into the next even one, and powers give existence. This concludes the proof.
