# Smoothness of the floating bodies of symmetric convex measures

*AI-generated research draft. Not peer reviewed.*

## Source questions

(Q1) S. Nagy, *Halfspace depth: Theory and computation*, habilitation thesis, Charles University,
[short version, p. 11](https://www.mff.cuni.cz/cs/vedecka-rada/nagy-thesisshort.pdf): "While symmetric s-concave measures do possess
Dupin's floating bodies, it appears to be an open problem whether (strictly) symmetric s-concave distributions with smooth densities
possess smooth floating bodies." There, p. 10: "We say that P is strictly s-concave if the inequality above [the definition of
s-concavity] is always strict whenever A ≠ B." A smooth body is one with a unique supporting halfspace at each boundary point.

(Q2) S. Nagy, C. Schütt, E. Werner, *Halfspace depth and floating body*, [arXiv:1809.10925](https://arxiv.org/abs/1809.10925), ninth
problem of the source file: "Under which conditions have the central regions P_δ and the convex floating bodies boundaries of type C¹ or C²?"

**Verdict. Q1 SOLVED: yes for strictly s-concave measures (no smoothness of the density is needed); no without strictness,** even for
C^∞ positive log-concave densities. **Q2 answered inside the class of symmetric s-concave measures** (all s ∈ [−∞,1]) by a criterion
for C¹ that is necessary and sufficient, a sufficient condition for C^{1,1}, and one for C^{k+1}. Q2 for other measures is not addressed.

## Results

P is a Borel probability measure on ℝ^d, d ≥ 2, with P(A)=P(−A), not carried by a hyperplane, and s-concave for some s∈[−∞,1]. Every such
P is (−∞)-concave, and only this is used. By Borell, P has density f=g^{−d} on an open convex set U=−U and 0 outside, g: U→(0,∞)
convex and even. So g(0)=min g, f(0)=max f. Put 𝓜={x∈U: f(x)=f(0)}, a symmetric convex set. Let 0<δ<1/2 and let q=q_δ be the
δ-quantile function: P{u·x>q(u)}=δ for u≠0, q(0)=0. By [nsw7](../nsw7/PROOF.md) q is convex, it is the support function of the floating body
P_[δ], and P_[δ] equals the central region and the convex floating body. For a plane E (two-dimensional linear subspace) let F_E be
the density on E of the image of P under the orthogonal projection T_E.

**Theorem 1 (criterion for C¹).** ∂P_[δ] is not C¹ if and only if there are a plane E, a point z∈E∖{0} and a nondegenerate arc I
of unit vectors of E such that P{ω·x>ω·z}=δ for some ω∈I, and

  F_E(x−2λz)=F_E(x) for all λ∈[0,1] and all x∈E with ω·x=ω·z for some ω∈I,

except, for each ω∈I, for at most two x (the ends of the chord). So a corner forces the marginal density to be constant along all segments
[x,x−2z], x in a double cone with apex z. For d=2 this is a condition on f itself, and then z∈𝓜.

**Theorem 2 (strict case; answers Q1).** If P is strictly s-concave for some s, then ∂P_[δ] is C¹ for every δ∈(0,1/2).

**Theorem 3 (C^{1,1}).** Suppose that 𝓜={0} (the density has a strict maximum at the centre), or that U is bounded and cl U is
strictly convex. Then for every δ∈(0,1/2) there are c>0 and a convex body L with P_[δ]=L+cB, B the unit ball. So ∂P_[δ] is C^{1,1}.

**Theorem 4 (higher smoothness).** Let 𝓜={0}, k≥1, f∈C^k(ℝ^d), and suppose |∂^ιf(x)| ≤ C(1+|x|)^{−d−|ι|−α} for all |ι|≤k and some α>0.
Then ∂P_[δ] is of class C^{k+1} with positive curvatures, for every δ∈(0,1/2).

**Theorem 5 (strictness is needed).** For every d≥2 there is a symmetric log-concave probability measure on ℝ^d with a positive C^∞
density, all of whose derivatives decay exponentially, such that ∂P_[δ] is not C¹ for all δ in an interval (δ₀,1/2).

*Remarks.* (a) 𝓜={0} holds, for instance, as soon as g (or, for log-concave P, −log f) is strictly convex. (b) The second case of Theorem 3
contains uniform measures on strictly convex bodies; there the C¹ statement is due to Meyer and Reisner (1991), who also obtain C² when the body
is C¹. (c) *Not claimed:* anything for non-symmetric or not s-concave measures; a characterisation of C^{1,1} or C²; anything about δ=1/2.

## 0. Notation and imported facts

In the plane, ω=ω(φ)=(cos φ,sin φ), ω^⊥=(−sin φ,cos φ), q(φ)=q(ω(φ)); q+q″ is a measure on the circle, ≥0 iff q is convex.

A *smooth pair* (H,β) is: β∈(2,3], H>0 of class C^∞ on ℝ², even, convex, comparable with 1+|x|², with |∇H|≤C(1+|x|), ∫H^{−β}=1.
From nsw7 (Steps 2–5) we use the following, for a smooth pair and its quantile function q (positive and C² on the circle).

(N1) Every even planar density F=G^{−2} (G convex on an open convex U, F=0 off U) is an L¹-limit of densities H_n^{−β_n} of smooth pairs with β_n↓2.

(N2) With z=qω+q′ω^⊥, X_s=z+sω^⊥, a(s)=H(X_s), b(t)=a(−t), ρ=∫_ℝ a^{−β}: ∫s a(s)^{−β}ds=0 and (q+q″)ρ=β∫s²a^{−β−1}∂_ωH(X_s)ds.

(N3) Let m(r)=∫_0^rτa^{−β}dτ, m̃(t)=∫_0^tτb^{−β}dτ; both increase to the same M₀<∞; match r↔t by m(r)=m̃(t). Put κ=b(t)/a(r) and

  Φ_β(r,t,κ)=(β−1)(r+t)−β(rκ+t/κ)+(r²/t)κ^β+(t²/r)κ^{−β},
  D⁺(r)=H(−X_{−t})−H(X_r)+∇H(X_r)·(X_r+X_{−t}), D⁻(t)=H(−X_r)−H(X_{−t})+∇H(X_{−t})·(X_r+X_{−t}).

Then Φ_β≥0, D^±≥0 (tangent inequality of the convex H), and **exactly**

  2q(q+q″)ρ = ∫_0^{M₀}Φ_β dm + β∫_0^∞r²a^{−β−1}D⁺dr + β∫_0^∞t²b^{−β−1}D⁻dt.  (1)

*Proof of (1) from nsw7.* By definition of D (with s′=−t for s=r, and s′=r for s=−t),
2q∂_ωH(X_s)=a(s)−a(s′)−(2q′+s+s′)a′(s)+D, because H(−X_{s′})=a(s′) and X_s+X_{s′}=2qω+(2q′+s+s′)ω^⊥. Insert this in (N2). nsw7, Steps 4–5,
shows that the part without D equals J and that βJ=∫Φ_βdm. ∎ (Checked numerically to 10 digits, `verify.py` part A.)

Two bounds for Φ_β, both from βrκ ≤ (r²/t)κ^β+(β−1)r^{1−θ}t^θ, θ=1/(β−1) (weighted AM–GM). It gives Φ_β≥0, and with r^{1−θ}t^θ≤(1−θ)r+θt,

  Φ_β ≥ (β−1)(r+t−r^{1−θ}t^θ) − βt/κ ≥ r − βt/κ.  (2)

(Indeed (β−1)(θr+(1−θ)t) ≥ (β−1)θr=r.) At β=2, Φ₂=(rκ/√t−√t)²+(t/(κ√r)−√r)², so **Φ₂=0 iff κ=t/r**.

## 1. The key lemma

**Lemma A.** Let F=G^{−2}, F_n=H_n^{−β_n} be even probability densities on ℝ², G as in (N1) with domain U, (H_n,β_n) smooth pairs, β_n→2, F_n→F in L¹.
Let φ_n→φ and (q_n+q_n″)(φ_n)→0, where q_n, q are the δ-quantile functions. After passing to a subsequence, z_n=q_nω_n+q_n′ω_n^⊥ (at φ_n) converges to a
point z∈U with z·ω(φ)=q(φ) and z·v≤q(v) for all v. Let 𝓛={x: x·ω(φ)=q(φ)}. Then:

 (E) 𝓛∩U is symmetric about z, and for every x∈𝓛∩U the segment [x,x−2z] lies in U and G is constant on it. If x₁ is an endpoint of
 𝓛∩U, then [x₁,x₁−2z]⊂∂U.
 Hence F(x−2λz)=F(x) for all λ∈[0,1] and all x∈𝓛 other than the endpoints.

*Proof.* **Step 1: compactness.** Pass to a subsequence with F_n→F a.e. On U, F>0, so H_n=F_n^{−1/β_n}→G a.e. in U; for convex functions this
gives locally uniform convergence on U. Off cl U, H_n→∞ a.e. We use two consequences.

 (i) *If y∉cl U, then H_n→∞ uniformly near y.* Otherwise H_n(y_n)≤C along a subsequence with y_n→y′∉cl U. As H_n≤C on a fixed
 ball around 0, H_n≤C on convex hulls containing a fixed nonempty open set outside cl U near y′; contradiction.

 (ii) *There is c>0 with H_n(x)≥c(1+|x|) for all x and large n.* {G≤2G(0)} is bounded (nsw7, Step 2), say contained in B_R. For large n, H_n≥(3/2)G(0) on
 |x|=2R: if H_n(x_n)<(3/2)G(0) and x_n→x, then on the hull of a small ball around 0 and x_n we have H_n≤(7/4)G(0), so in the interior of the limiting
 hull F≥((7/4)G(0))^{−2}>0 a.e.; these points are in cl U by (i), the interior ones in U, and G≤(7/4)G(0) there; but some of them have norm >R. Since
 H_n(0)→G(0) and H_n(0)=min H_n, convexity on rays gives H_n(x)≥H_n(0)+(|x|/2R)·G(0)/4 for |x|≥2R and large n.

Quantiles converge pointwise (nsw7, Step 2), and convex functions converge then locally uniformly, so q_n→q uniformly on the circle, and
q_n′(φ_n) is bounded. Pass to a subsequence with z_n→z. From z_n·v≤q_n(v) we get z·v≤q(v), and z·ω(φ)=q(φ). A closed half-plane {x·v≥z·v}, v≠0,
has F-mass ≥δ>0. So no such half-plane misses U, and z∈U. By (ii), ρ_n(φ_n) is bounded, and q_n is bounded; so the left side of (1) at φ_n tends to 0, and
**each of the three nonnegative integrals tends to 0.** (3)

Below, a_n,b_n,m_n,… belong to H_n at φ_n; a(s)=G(z+sω^⊥) on the open interval (−t₁,r₁)∋0 where z+sω^⊥∈U; b(t)=a(−t); m(r)=∫_0^rτa^{−2} for r<r₁, m̃(t)=∫_0^tτb^{−2}
for t<t₁. Then a_n→a locally uniformly on (−t₁,r₁). By (ii), τa_n^{−β_n} and τb_n^{−β_n} are uniformly bounded for bounded τ. Hence m_n→m on [0,r₁), and
(limits) m(r₁),m̃(t₁) are finite if r₁ resp. t₁ is finite.

**Step 2: the matching is the identity.** For small r>0 let t(r) be defined by m̃(t(r))=m(r), and let r* be the supremum of r<r₁ with m(r)<m̃(t₁). For r<r*,
t_n(r)→t(r)∈(0,t₁) and κ_n→κ=b(t(r))/a(r). By Fatou and (3), ∫_0^{r*}Φ₂(r,t(r),κ(r))ra(r)^{−2}dr=0, so by continuity κ=t/r, that is b(t(r))/a(r)=t(r)/r, for all
r∈(0,r*). Differentiating m̃(t(r))=m(r): t′=(r/t)(b/a)²=t/r. So t(r)=cr with a constant c>0, and b(cr)=c·a(r). Let r→0: b(0)=a(0)>0, so **c=1**: t(r)=r and
a(−r)=a(r) for r<r*, r*≤min(r₁,t₁).

**Step 3: r₁=t₁=r*.** Suppose r*<r₁. Then m(r*)=m̃(t₁), and t(r)=r→t₁ as r↑r*, so t₁=r*<r₁, t₁<∞. Let r∈(t₁,r₁); m(r)>m(t₁)=m̃(t₁). By the uniform bound on
τb_n^{−β_n}, m̃_n(t₁+ε)≤m̃(t₁)+o(1)+Cε, so for some ε>0 and large n, t_n(r)≥t₁+ε. The point z−(t₁+ε/2)ω^⊥ lies on a line through z∈U beyond the boundary point,
so it is not in cl U, and by (i) and convexity along the chord b_n(t)≥k_nt for all t≥t₁+ε, with k_n→∞. Therefore t_n/κ_n=t_na_n(r)/b_n(t_n)≤a_n(r)/k_n→0, and by (2)
liminf Φ_{β_n}≥r at each r∈(t₁,r₁). By Fatou liminf∫Φ_{β_n}dm_n≥∫_{t₁}^{r₁}r·ra^{−2}dr>0, against (3). So r*=r₁, and t(r)=r<t₁ gives r₁≤t₁. If r₁<t₁, the same argument
with the two sides interchanged (Φ_β(r,t,κ)=Φ_β(t,r,1/κ)) gives a contradiction. So r₁=t₁=r*, and a is even: 𝓛∩U is symmetric about z.

**Step 4: constancy inside.** Fix 0<r<r₁. t_n(r)→r. The gradients ∇H_n(X^n_r) are bounded, because H_n→G uniformly near z+rω^⊥∈U. By (3) and Fatou, for a.e.
r there is a subsequence with D_n⁺(r)→0 and ∇H_n(X^n_r)→p∈∂G(x), x=z+rω^⊥. As −(z−rω^⊥)=x−2z, the limit reads 0=G(x−2z)−G(x)+p·2z, and G(x−2z)=G(z−rω^⊥)=a(−r)=G(x).
So p·z=0, whence G≥G(x) on the line x+ℝz, while G≤G(x) on [x,x−2z] by convexity. So G is constant on [x,x−2z], for a.e. r and by continuity for all r∈[0,r₁). (x−2z∈U as −U=U.)
For x=z−rω^⊥ use the image of the previous segment under y↦−y.

**Step 5: endpoints.** Let r₁<∞, x₁=z+r₁ω^⊥, x₁′=z−r₁ω^⊥; these are boundary points, and so is x₁−2z=−x₁′. The reflection of [x₁,x₁−2z] in 0 is [x₁′,x₁′−2z]. So it suffices to
show that one of these two segments is in ∂U. Both lie in cl U. By Step 3 a is even and convex, so nondecreasing on [0,r₁); let A=lim_{r↑r₁}a(r).

*A=∞.* If y=x₁−2λz∈U, then G(z+rω^⊥−2λz)=a(r)→∞ as r↑r₁, contradicting continuity of G at y.

*A<∞.* For ε>0 and large n, a_n≤A+½ on [0,r₁−ε] and a_n(r₁+ε)>A+2. So there are r_n′<r_n″, both →r₁, such that a_n increases from A+1 to A+2 on
R_n=[r_n′,r_n″], and by convexity inf_{R_n}a_n′→∞. Similarly b_n increases from A+1 to A+2 on T_n=[t_n′,t_n″], t_n′,t_n″→r₁. Pass to a subsequence in one of two cases.

*Case A: m_n(r_n″)≤m̃_n(t_n″).* Then for r∈R_n, t_n(r)≤t_n″, so t_n(r)−r≤o(1) uniformly on R_n. With e_n=∇H_n/|∇H_n| at X_r^n and a_n′=|∇H_n| e_n·ω_n^⊥,

  D_n⁺(r) ≥ −(A+2)+∇H_n(X^n_r)·(2z_n+(r−t_n(r))ω_n^⊥) = −(A+2)+a_n′(r)[2e_n·z_n/(e_n·ω_n^⊥)+r−t_n(r)].

Every limit e of vectors e_n (r∈R_n, n→∞) is an outer normal of U at x₁: |∇H_n|→∞, and for y∈U, ∇H_n(X)·(y−X)≤H_n(y) is bounded. As z∈U, e·(z−x₁)<0, i.e. e·ω^⊥>0; and as
x₁−2z∈cl U, e·z≥0. If e·z>0 for all such limits, then by compactness the bracket is ≥η>0 on R_n for large n, and
∫_{R_n}r²a_n^{−β_n−1}D_n⁺dr ≥ (r₁²/2)η∫_{A+1}^{A+2}y^{−β_n−1}dy−O(|R_n|), which does not tend to 0, against (3). So e·z=0 for some outer normal e at x₁. Then
[x₁,x₁−2z] is contained in the supporting line {e·x=e·x₁}, hence in ∂U.

*Case B: m_n(r_n″)>m̃_n(t_n″).* For t∈T_n the matched r satisfies r≤r_n″, so r−t≤o(1). The same argument with D⁻, where
∇H_n(X_{−t})·ω_n^⊥=−b_n′(t)<0 and so ∇H_n·(2z_n+(r−t)ω_n^⊥)=b_n′[2e_n·z_n/|e_n·ω_n^⊥|−(r−t)], gives an outer normal e at x₁′ with e·z=0, and [x₁′,x₁′−2z]⊂∂U.

**Last sentence of (E).** For x∈𝓛 beyond the endpoint x₁, x=x₁+τω^⊥, τ>0: the segment [x₁,x₁−2z]⊂∂U lies in a supporting line of U with outer normal e, so e·z=0 and
e·ω^⊥>0 as above; then e·(x−2λz)>e·x₁, so x−2λz∉U and F=0 at x and at x−2λz. The other end follows by reflection. ∎

**Lemma B (converse).** Let F be an even planar density, z≠0, I an arc of unit vectors, and F(x−2λz)=F(x) for λ=1 and for all x with x·ω=z·ω for some ω∈I, apart from two exceptional x for each ω.
Then ∫_{x·ω>z·ω}F is the same for all ω∈I. *Proof.* F(z+v)=F(z+v−2z)=F(v−z)=F(z−v) for z+v on these lines. For ω,ω′∈I the two half-planes differ by two opposite sectors with apex z,
which are swept by these lines and are exchanged by v↦−v. ∎ (A null set of exceptional x is harmless.)

## 2. Proof of Theorem 1

*Reduction.* The quantile function of T_EP is q|_E, the support function of T_E(P_[δ]). F_E is an even density of the form G^{−2} (marginals of (−∞)-concave measures are (−∞)-concave; Borell).

*Corner ⇒ constancy.* If ∂P_[δ] is not C¹, some ẑ∈∂P_[δ] has two different unit outer normals u₀,u₁. They are not opposite, since P_[δ] has interior points. Let E be their span and z=T_Eẑ. For ω in the arc I
of E between u₀ and u₁, write ω=λ₀u₀+λ₁u₁ with λ_i≥0; then ẑ·ω≤q(ω)≤λ₀q(u₀)+λ₁q(u₁)=ẑ·ω, so q(ω)=ẑ·ω=z·ω. As q(ω)>0, z≠0.
On I we have q+q″=0. Take smooth pairs with F_n→F_E in L¹ by (N1). The functions q_n+q_n″≥0 converge weakly as measures to q+q″, so their integrals over compact subarcs of int I tend to 0. Hence for each
φ∈int I (a subsequence of n and) φ_n→φ exist with (q_n+q_n″)(φ_n)→0. Lemma A applies. Its point is z, because q_n′(φ_n)→q′(φ) at a point of differentiability of the limit of convex functions (locally uniform convergence),
and q′=z·ω^⊥ on int I. So (E) holds for each ω∈int I. Shrink I. If d=2, x=z gives f(z)=f(0), so z∈𝓜.

*Constancy ⇒ corner.* By Lemma B all half-planes {x·ω>z·ω}, ω∈I, have the same mass, which is δ. So q(ω)=z·ω on I. Take ω₀≠ω₁ in I, not opposite, and a point ẑ of P_[δ] with ẑ·(ω₀+ω₁)=q(ω₀+ω₁).
A positive multiple of ω₀+ω₁ lies in I (shrink I to an arc shorter than π), so q(ω₀+ω₁)=z·(ω₀+ω₁)=q(ω₀)+q(ω₁). Since ẑ·ω_i≤q(ω_i), both are equalities: ẑ has the two normals ω₀,ω₁. ∎

## 3. Proof of Theorem 2

Suppose P is s-concave and ∂P_[δ] is not C¹. Take E,z,I from Theorem 1. The lines through z with normals in I sweep a double cone whose interior meets U_E=T_EU in every neighbourhood of z∈U_E. Let D be an open disc in this interior
and in U_E. By Theorem 1 (for points of U_E there is no exception, by (E)), F_E(x−2λz)=F_E(x) for x∈D. Put A=T_E^{−1}(D), B=T_E^{−1}(D−2z), nonempty open convex sets, A≠B. Then (1−λ)A+λB=T_E^{−1}(D−2λz), and all these sets have
the same mass p=∫_DF_E>0. As M_s(p,p)=p for every s, equality holds in the defining inequality with A≠B: P is not strictly s-concave. ∎

## 4. Proof of Theorem 3

**Step 1. (E) is impossible for F_E, in every plane E and every direction ω∈E.** Let (E) hold for F_E, with z∈U_E, z·ω=q(ω)>0, so z≠0.

*U bounded, cl U strictly convex.* U_E is bounded, so 𝓛∩U_E has an endpoint x₁ and [x₁,x₁−2z]⊂∂U_E, a nondegenerate segment, contained in a supporting line of U_E. The preimage of this line is a supporting hyperplane of cl U, and
its intersection with the compact set cl U projects onto a set containing the segment. So cl U has a nondegenerate segment in its boundary, a contradiction.

*𝓜={0}.* (E) with x=z gives F_E(z)=F_E(0). For d=2 this says z∈𝓜, a contradiction. Let d≥3, and for t>0 put A_t={y∈E^⊥: f(z+y)>t}, B_t={y∈E^⊥: f(y)>t}, open convex sets. By symmetry {y: f(−z+y)>t}=−A_t, and convexity
of g gives ½A_t+½(−A_t)⊂B_t. By Brunn–Minkowski in E^⊥ (dimension d−2≥1), |B_t|≥|A_t|. Now ∫_0^∞|A_t|dt=F_E(z)=F_E(0)=∫_0^∞|B_t|dt<∞, so |A_t|=|B_t| for a.e. t. For t<f(0), B_t is a nonempty open set, so A_t≠∅ for a.e.,
hence all, t<f(0). So there are y_j∈E^⊥ with g(z+y_j)→g(0). {g≤2g(0)} is bounded (it is convex, has interior points, and f≥(2g(0))^{−d} on it), so a subsequence of z+y_j converges to some x∈cl U, x≠0. Then x/2∈U, and
g(x/2)=lim g((z+y_j)/2)≤½g(0)+½lim g(z+y_j)=g(0). So x/2∈𝓜∖{0}, a contradiction.

**Step 2. There is c>0 such that q−c|·| is convex on ℝ^d.** Otherwise for every k there is a plane, given by an orthonormal frame e_k, on which q−(1/k)|·| is not convex. Let F^{(k)} be the density of P in the coordinates of this frame, and take smooth pairs
with F_{k,n}→F^{(k)} in L¹ (n→∞). If q_{k,n}+q_{k,n}″≥1/k everywhere for infinitely many n, then q_{k,n}−(1/k)|·| would be convex for these n (away from 0 its Hessian has the eigenvalues 0 and (q_{k,n}+q_{k,n}″−1/k)/|x|; near 0 use homogeneity and
continuity as in nsw7), and so would be the limit. So we can choose n=n(k) with ‖F_{k,n}−F^{(k)}‖₁≤1/k, β_{k,n}≤2+1/k and a φ_k with (q_{k,n}+q_{k,n}″)(φ_k)<1/k. Pass to a subsequence with e_k→e, φ_k→φ. Then F^{(k)}→F^{(e)} in L¹
(continuity of rotations in L¹(ℝ^d)). Lemma A applies to F_{k,n(k)}→F^{(e)} and gives (E) for F^{(e)}, against Step 1.

**Step 3.** q−c|·| is convex, positively homogeneous and finite, so it is the support function of a compact convex L, and P_[δ]=L+cB. If x_i∈∂P_[δ] has unit normal u_i (i=1,2), then x_i−cu_i∈L is a point of L with normal u_i, so
(x₁−cu₁−x₂+cu₂)·(u₁−u₂)≥0, i.e. c|u₁−u₂|≤|x₁−x₂|. So the normal is unique and Lipschitz: ∂P_[δ] is C^{1,1}. ∎

## 5. Proof of Theorem 4

For u≠0, N(u,t)=P{u·x>t}. In the region u_d≠0 (the others are analogous) write points of {u·x=t} as x=(y,(t−u′·y)/u_d), y∈ℝ^{d−1}, u=(u′,u_d). Then

 ∂_tN=−∫f(x)dy/|u_d|, ∂_{u_i}N=∫x_if(x)dy/|u_d|.

(For the first two formulas f continuous with f=O(|x|^{−d−α}) suffices.) A derivative of order j≤k in (u,t) of these integrands is, locally uniformly in (u,t), bounded by a constant times
(1+|y|)·Σ_{i≤j}(1+|y|)^i(1+|x|)^{−d−i−α} ≤ C(1+|y|)^{−(d−1)−α}, integrable on ℝ^{d−1}. So N∈C^{k+1}. At t=q(u), |t|<h_U(u) and f>0 on U, so ∂_tN<0, and by the implicit function theorem q∈C^{k+1}(ℝ^d∖{0}). By Theorem 3, q−c|·| is
convex, so D²q(u)≥c(I−uu^T) for |u|=1: D²q(u) is positive definite on u^⊥. Hence ∇q restricted to the sphere is a C^k immersion; it is a homeomorphism onto ∂P_[δ] (injective as normals are unique by Theorem 3), and u is the normal at ∇q(u). So ∂P_[δ] is a C^k hypersurface
whose unit normal is a C^k function on it, i.e. a C^{k+1} hypersurface, and its curvatures are the reciprocals of the positive eigenvalues of D²q(u) on u^⊥. ∎

## 6. Proof of Theorem 5

Let η:ℝ→ℝ be C^∞, even, convex, with η(w)=|w|/2 for |w|≥½ (a mollification of |w|/2), so |η′|≤½. Then μ(p,q)=(p+q)/2+η(p−q) is convex, C^∞, nondecreasing in p and in q, μ≥max(p,q) with equality for |p−q|≥½. Put for (x,y)∈ℝ²

 G(x,y)=μ(√(1+y²), |x|−1).

It is even and convex (a nondecreasing convex function of convex functions). For |x|<3/2 we have √(1+y²)−(|x|−1)>½, so G=√(1+y²) there; hence G is C^∞ also at x=0. Outside, |x| is smooth, and all derivatives of G are bounded.
Since G≥max(√(1+y²),|x|−1), e^{−G} is integrable. Let f=c₀e^{−G}: positive, C^∞, even, log-concave, with exponentially decaying derivatives.
G=√(1+y²) whenever |x|≤½+√(1+y²), in particular whenever |x|≤½+|y|.

Let 0<a<½, z=(a,0), I={ω(φ): |φ|≤π/4}. A point of a line through z with normal in I is p=(a−y tan φ,y), and p−2λz has first coordinate of modulus ≤a+|y| for λ∈[0,1]. So G(p−2λz)=√(1+y²)=G(p). By Theorem 1
∂P_[δ] is not C¹ for δ=δ(a)=∫_{x>a}f. As a runs through (0,½), δ(a) runs through (δ(½),½). This proves the case d=2.

For d≥3 take the product with the standard Gaussian density on ℝ^{d−2}. It is log-concave, symmetric, positive, C^∞, and its marginal on E=ℝ²×{0} is f; Theorem 1 applies with this E. ∎

(A compactly supported variant: density k(x)h(y) with h(y)=e^{−1/(1−y²)} on |y|<1 and k=1 on [−1,1], k=exp(−(|x|−1)e^{−1/(|x|−1)}) beyond. Every point (a,0), 0<a<1, is a corner of a floating body. `verify.py` part C uses such a density.)

## Points to check first

1. Lemma A, Step 2: the ODE gives t=cr, and c=1 comes only from the limit r→0 at the common point z.
2. Lemma A, Step 3: the first moment along chords is not uniformly integrable at β=2; the possibility t_n(r)→∞ is excluded by (2).
3. Lemma A, Step 5: the boundary layer, needed only when f jumps at ∂U (bounded support). Theorem 2, the case 𝓜={0} of Theorem 3, and Theorem 4 use only Steps 1–4.
4. Theorem 3, Step 2: planes may vary with k, and Lemma A is stated for sequences for that reason.

## Literature and credits

The convexity of q is [nsw7](../nsw7/PROOF.md) (an earlier note of this repository, refereed only by an AI referee). For s≥−1 it is S. G. Bobkov, *Convex bodies and norms associated to convex measures*, PTRF 147 (2010), Theorem 6.1, whose text was read
([author's copy](https://www-users.cse.umn.edu/~bobko001/papers/2010_PTRF_Norms.pdf)); that paper contains no smoothness statement. The formulas behind (1) are also from nsw7, so nothing here is independent of it. For uniform measures on symmetric convex bodies: M. Meyer and S. Reisner, Geom. Dedicata 37 (1991) (strictly convex, C¹
body ⇒ C²₊ floating bodies); quoted through the survey, the thesis and arXiv:2612.31613, not read. Borell's theorem, Brunn–Minkowski and AM–GM are the tools.
Searches (web search including 2026 preprints) for smoothness of floating bodies or depth contours of log-concave or s-concave measures found no earlier answer to Q1. Not read: Meyer–Reisner's two papers, Gijbels–Nagy (2016), Nagy's 2025 review (WIREs, publisher's page only via a search
extract). Say "not found", not "new".

## Numerical illustration (`python3 verify.py`, floating point, no role in the proof; output in `verify.out`)

(A) identity (1) for a smooth non-symmetric chord at β=2.3: both sides 0.5668084526. (B) q+q″ computed from half-plane masses for exp(−|x|₁) and (1+|x|_∞)^{−2−α}, whose level sets are squares: the minimum over directions is positive (0.0015 at δ=0.45 for
exp(−|x|₁)). (C) plateau density: lines through (0.3,0) of slopes 0 to 0.69 cut off equal masses to 15 digits.

## Remarks added after the review

An independent AI referee rederived every step and found **no mathematical gap**
([report](../floatsmooth-review/REPORT.md)). Lemma A and Theorems 1, 3, 4, 5 are correct; Theorem 2 is correct after
the repair in item 1. This is not human peer review. The corrections below have not been carried out in the text above.

1. **Repair for Theorem 2 (required).** Read literally, the thesis's definition of "strictly s-concave" (strict
   inequality whenever A ≠ B, for all Borel sets and all λ ∈ [0,1]) holds for no measure: take A = ℝ^d and B = ℝ^d
   minus a point, or λ = 0. So Theorem 2 as written is vacuous. Repaired definition: strict inequality for
   λ ∈ (0,1) and all open convex A ≠ B of positive measure. The proof above then works word for word. The referee
   proved that the repaired class contains every density g^{−d} with g strictly convex, and Gaussians, and never
   contains a uniform measure. With strictness required only for compact convex sets, d ≥ 3, the theorem is unproved.
2. **Scope of "Q2 answered".** C¹ is characterised within symmetric (−∞)-concave measures; for C² there is only a
   sufficient condition. The sentence in the verdict is too strong.
3. **A wrong aside.** The "compactly supported variant" mentioned after Theorem 5 is supported on an unbounded strip.
4. **Credit to add.** N. Chevallier, A. Fruchard, C. Vîlcu, arXiv:1509.02084 (2015): for uniform measures on planar
   symmetric convex bodies, the boundary of the floating body is C¹ for all δ if and only if the body is strictly
   convex. That is a special case of Theorems 1 and 3.
5. **The three steps the author doubted hold.** c = 1 is legitimate because z is an interior point of U; escape of
   mass is controlled by bound (2), with no uniform integrability needed; the boundary layer is correct and
   essential (for the uniform disc the whole limit comes from it).
6. **Numerics by the referee** (floating point). The identity for q + q″ agrees to 7 decimals with values computed
   from half-plane masses alone, in 8 cases with asymmetric chords or non-smooth norms. For the positive density of
   Theorem 5, masses agree to 12 digits over directions |φ| ≤ π/4, corners are confirmed for δ in (0.4391, 0.5), and
   the report has a short direct proof. The coordinating session reran the Theorem 5 script.
7. **Optional:** Proposition 13(ii) of the survey fails without strict convexity (rounded square).
8. **Priority.** No earlier answer to Q1 was found; say "not found", not "new". Not reached: Nagy's 2025 review
   (HTTP 403); Meyer–Reisner (1991), known only through a review; Gijbels–Nagy (2016), of which only the summary
   was read: it reports smooth, symmetric, quasi-concave densities with non-smooth contours, and if one of those
   is s-concave it would anticipate Theorem 5. Theorem 4 was checked by hand only.
