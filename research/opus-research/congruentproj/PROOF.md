# Convex bodies with directly congruent planar projections

*AI-generated research draft. It has not been peer reviewed.*

## 0. Question, verdict, scope

**Source.** R. J. Gardner, *Geometric Tomography*, Problem 3.2, asks whether convex bodies with congruent projections
agree up to translation and reflection in the origin. Zhang ([arXiv:1711.10445](https://arxiv.org/abs/1711.10445))
answered it negatively when plane reflections are allowed. The surviving question, stated as open in
[Gardner's update to the book, "Problem 3.2"](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=8)
(September 2026) and attributed there to Ryabogin, is:

> Suppose that K₁ and K₂ are convex bodies in E³ such that K₁|S is directly congruent to K₂|S, for all S ∈ G(3,2).
> Is K₁ a translate of ±K₂? Here, directly congruent means equal up to a direct rigid motion.

It is also the case k=2 of Problem 1 of Myroshnychenko ([arXiv:1611.09759](https://arxiv.org/abs/1611.09759)).

**Verdict: the answer is yes, but Theorem 1 is NOT NEW. This is an independent second proof.** The same theorem (all
convex bodies, every n≥3, no extra hypotheses) was posted about four weeks before this note by **Yiheng Fang**, *Determining
convex bodies from directly congruent planar shadows* (Theorem 1 and Corollary 1; Zenodo record 24591325, created
27 November 2026; [hexagonmath.org/2612.00158v1](https://hexagonmath.org/2612.00158v1), 2 December 2026). Priority for the
theorem is Fang's. This note was written without knowledge of that paper, which the literature search here missed; an
independent AI referee found it ([report](../congruentproj-review/REPORT.md)). What may still be of interest here is the
method (the three-term recursion, geometric modes and the invariant k₅⁷/k₇⁵, more elementary than Fang's) and Theorem 2
(the C^{1,1} functional version, which Fang does not state, although his argument may give a C¹ version). The referee
rederived every step of Sections 1–8 and found no gap. The statement proved is: yes for all convex bodies in R³, and for
planar projections in every dimension n≥3.

**Theorem 1.** Let n≥3 and let K,L ⊂ Rⁿ be convex bodies such that for every two-dimensional linear subspace S there are
a rotation R_S ∈ SO(S) and a_S ∈ S with L|S = R_S(K|S)+a_S. Then L=K+a or L=−K+a for some a∈Rⁿ.

**Theorem 2.** Let n≥3 and f,g ∈ C^{1,1}(S^{n−1}) be real functions such that for every two-dimensional S there are
R_S∈SO(S), a_S∈S with g(v)=f(R_S v)+a_S·v on S∩S^{n−1}. Then g(v)=f(v)+a·v for all v, or g(v)=f(−v)+a·v for all v.

No hypothesis on symmetries of the projections is made in either theorem.

**Not claimed.** (i) The functional statement for functions that are only continuous. (ii) Anything about k-dimensional
projections with k≥3. For k=n−1≥3 the direct version is false: Zhang's Theorem 1.5 gives, for n≥4, convex K≠±L whose
central hyperplane sections are rotations of each other about o, and (K∩ξ^⊥)°=K°|ξ^⊥ transfers this to projections of the
polars. (His K, L coincide with one origin-symmetric ellipsoid in an open set of directions, so the polars are not
translates of ± each other either.) So for hyperplane projections the answer is yes exactly in dimension three. This
remark is not used below.

**Notation.** For n=3 write f=h_K, g=h_L in Theorem 1. The support function of a projection onto S is the restriction to
S, so in both theorems (after replacing R_S by its inverse in Theorem 1)

(1) g(v)=f(R_S v)+a_S·v for v∈S∩S^{n−1}, for every S.

"Linear on a circle S∩S^{n−1}" means equal there to v↦a·v for some a. f_e,f_o are the even and odd parts. Sections 1–7
treat n=3; Section 8 treats n≥4.

**Regularity used.** In both theorems f,g are Lipschitz on S², and:

(R) if W⊂S² is open, W=−W, and f_e=g_e=c is constant on W, then f,g ∈ C^{1,1}_loc(W).

For Theorem 2 this is trivial. For Theorem 1, let f also denote the 1-homogeneous convex extension h_K. On the open cone over
W, f(x)+f(−x)=2c|x|. So near each point x₀ of that cone both f and 2c|x|−f = f(−·) are convex. As 2c|x| is smooth near x₀,
f and M|x|²/2−f are both convex near x₀ for some M, and this is equivalent to ∇f existing and being Lipschitz there.

## 1. Circle modes

For u∈S² choose a positively oriented orthonormal frame (e₁,e₂) of u^⊥ (e₁×e₂=u), put v_u(t)=e₁cos t+e₂ sin t and

F_m(u)=(1/2π)∫₀^{2π} f(v_u(t))e^{−imt}dt, and G_m(u) the same with g.

Rotating the frame by ω multiplies F_m by e^{imω}. So F_m has *weight* m: equivalently it is a function on SO(3), the
bundle of frames. Products and quotients add and subtract weights; quantities of weight 0 are functions of u. All
equations below are between quantities of equal weight. For a quantity h, let D_±h=∂_{e₁}h±i∂_{e₂}h, derivatives with
respect to u taken with frames parallel to first order at the point. D_+ lowers and D_− raises the weight by 1 (D_+h
of a weight-m quantity has weight m−1). On SO(3), D_±=X₁±iX₂ for the left-invariant fields with [X₁,X₂]=X₃ and X₃h=imh, so

(2) D_−D_+h−D_+D_−h=−2m h for h of weight m.

For weight 0, D_−D_+h=D_+D_−h=Δh (the Laplacian of S²), and for real h, D_−h is the conjugate of D_+h, |D_±h|=|∇h|.

**Lemma 1.** D_+F_m=D_−F_{m−2} for every integer m, for continuous f in the sense of distributions, and pointwise near u if f is C¹
near the circle u^⊥. In the latter case D_+F_m is, up to sign, the Fourier coefficient of index m−1 of the normal derivative
t↦∇f(v_u(t))·u; so |D_+F_m|≤Lip(f).

*Proof.* With parallel frames, ∂_{e₁}v_u(t)=−u cos t and ∂_{e₂}v_u(t)=−u sin t, as v_u(t)·u=0. So D_±v_u(t)=−u e^{±it}, and both
sides equal −(1/2π)∫(∇f·u)e^{−i(m−1)t}dt. For continuous f, approximate uniformly by smooth functions. ∎

**Matching angles.** Let A(u)⊂R/2πZ be the set of α such that g(v_u(t))−f(v_u(t+α)) is linear on the circle. Since the first
modes and only those can be changed by linear forms,

(3) α∈A(u) ⟺ G₀=F₀ and G_m=e^{imα}F_m at u for all m≥2.

A(u)≠∅ by (1), A does not depend on the frame, and its graph {(u,α)} is closed. Passing from u to −u reverses the
orientation and conjugates coefficients, so A(−u)=−A(u).

Call u *exceptional* if F_m(u)=0 for all m≥2; then G_m(u)=0 for m≥2 also, and A(u)=R/2πZ. Otherwise A(u) is finite. Let

U={u∈S² : 0∉A(u) and π∉A(u)}.

U is open, U=−U, and no point of U is exceptional. **The aim of Sections 2–6 is to prove U=∅.**

## 2. The even part is constant on the circles u^⊥, u∈U

By (3) for m=0, f−g has zero mean on every great circle. The Funk transform is injective on even continuous functions, so
f_e=g_e. Hence G_m=F_m for all even m, and by (3)

(4) for even m≥2 and α∈A(u): F_m(u)=0 or e^{imα}=1.

**Lemma 2.** F_m=0 on U for every even m≥2. There is a constant c with f_e=g_e=c on W:=∪_{u∈U}u^⊥.

*Proof.* If u∈U and F₂(u)≠0 then e^{2iα}=1 for α∈A(u), so α∈{0,π}, contrary to u∈U. So F₂=0 on U. Let m≥4 be even with
F_{m−2}=0 on U, and let O={u∈U : F_m(u)≠0}, an open set. At u∈O, e^{imα}=1; if also F_{m+2}(u)≠0 then e^{i(m+2)α}=1 and
e^{2iα}=1, impossible. So F_{m+2}=0 on O. By Lemma 1, D_+F_m=D_−F_{m−2}=0 and D_−F_m=D_+F_{m+2}=0 on O as distributions, and (2)
gives 2mF_m=0 on O. So O=∅. This is the induction.

Also D_−F₀=D_+F₂=0 on U, and F₀ is real, so F₀ is locally constant on U. For u∈U all nonzero even modes of f on u^⊥ vanish, so
f_e=F₀(u) on u^⊥. Any two great circles meet, so F₀ takes one value c on U. ∎

W is open and symmetric, so by (R), **f and g are C^{1,1} near every circle u^⊥, u∈U**; hence F_m,G_m∈C^{1,1}_loc(U).

From now on m denotes odd indices, and

k_m:=mF_m, m=3,5,7,…

For every u∈S², (k_m(u))_m∈ℓ², because f is Lipschitz on the circle. By Lemma 2 a point of U has some k_m≠0.

## 3. The first-order system on U

Let N⊂U be open with a real C^{1,1} function α on N such that α(u)∈A(u) for all u∈N. As sin α≠0 on N, set

τ=ln|tan(α/2)|, σ=ln|sin α|, τ_±=D_±τ=D_±α/sin α, σ_±=D_±σ=cot α·D_±α,

H_m=e^{imα/2}F_m=e^{−imα/2}G_m, K_m=mH_m=e^{imα/2}k_m (α/2 is a local choice).

**Lemma 3.** On N, for all odd m≥5,

(5) D_+H_m=½[(m−2)τ_−H_{m−2}−mσ_+H_m],

(6) D_−H_{m−2}=½[(m−2)σ_−H_{m−2}−mτ_+H_m].

*Proof.* Put P=D_+H_m, Q=D_−H_{m−2}, p=(m/2)(D_+α)H_m, q=((m−2)/2)(D_−α)H_{m−2}. Insert F_m=e^{−imα/2}H_m and G_m=e^{imα/2}H_m
in D_+F_m=D_−F_{m−2} and D_+G_m=D_−G_{m−2} (all indices are ≥3, so (3) applies):

e^{−iα}(P−ip)=Q−iq, e^{iα}(P+ip)=Q+iq.

Half the sum and half the difference give cosα P−sinα p=Q and sinα P+cosα p=q. Hence P=(q−cosα p)/sinα and
Q=(cosα q−p)/sinα, which are (5) and (6). ∎

## 4. The modes are geometric

**Lemma 4.** For every u∈U: k₃(u)≠0, and there is μ=μ(u) with |μ|<1 and k_{m+2}=μk_m for all odd m≥3.

*Proof.* **(a) Local branches.** Let u₀∈U and F_p(u₀)≠0, p≥3 odd. On a small disc N₀⊂U around u₀, F_p≠0, |G_p|=|F_p|, and
the equation G_p=e^{ipα}F_p has p real solutions modulo 2π, α_j=α₁+2π(j−1)/p, which are C^{1,1}. The sets
B_j={u∈N₀ : α_j(u)∈A(u)} are closed in N₀ and cover N₀, so the union of their interiors is dense in N₀. On int B_j Lemma 3 applies
with α=α_j.

**(b) Recursion.** On N=int B_j all functions in (5), (6) are C^{1,1} and their first derivatives are Lipschitz, so second derivatives
exist and weak derivatives commute almost everywhere, and (2) holds a.e. For m≥5 insert (5) and (6), for the indices
m−2, m, m+2 where needed, in D_−D_+H_m−D_+D_−H_m=−2mH_m. Only D_+H_m, D_+H_{m+2}, D_−H_m, D_−H_{m−2} are needed, and all are
covered by (5), (6) as m≥5. The coefficient of H_{m−2} is

½(m−2)[D_−τ_−+½(m−2)σ_−τ_−−½mσ_−τ_−]=½(m−2)E_−, E_±:=D_±τ_±−σ_±τ_±;

the coefficient of H_{m+2} is, likewise, ½(m+2)E_+; the coefficient of H_m is

−¼m(m−2)τ_+τ_−−½mΔσ−¼m²σ_+σ_−−½mΔσ+¼m²σ_+σ_−+¼m(m+2)τ_+τ_−=m(τ_+τ_−−Δσ).

So, with the real function B:=τ_+τ_−−Δσ+2, for a.e. point of N and all odd m≥5

(7) E_−K_{m−2}+2B K_m+E_+K_{m+2}=0, where E_− is the complex conjugate of E_+.

**(c) (E_+,B) is not a.e. zero on any nonempty open connected V⊂N.** Suppose it is. Put y=cot α∈C^{1,1}(V). Since D_+y=−sin^{-1}α·τ_+,
a direct computation gives E_+=−sinα·D_+D_+y and B=2sin⁴α·|∇y|²+sin²α·yΔy+2. So D_+D_+y=0 a.e., hence as a distribution. By (2)
applied to D_+y, of weight −1, 0=D_−D_+(D_+y)=D_+D_−D_+y+2D_+y=D_+(Δy+2y). As y is real, Δy+2y=2b for a constant b. Then
D_+(|∇y|²)=D_+(D_+y·D_−y)=D_+y·Δy=−2(y−b)D_+y, so |∇y|²+(y−b)²=A for a constant A≥0. Since sin^{−2}α=1+y², multiplying
B=0 by ½(1+y²)² gives

0=|∇y|²+½y(1+y²)Δy+(1+y²)²=A−(y−b)²−y(1+y²)(y−b)+(1+y²)²=by³+3by+A+1−b².

If y is not constant, this polynomial vanishes on an interval, so b=0 and A=−1, contradicting A≥0. If y is constant, then ∇y=0, Δy=0
and the first form gives (1+y²)²=0, a contradiction.

**(d) Solving the recursion.** By (c), in every nonempty open subset of N₀ there is a point where (7) holds for all m≥5 and (E_+,B)≠(0,0). There,
if E_+=0 then B≠0 and K_m=0 for all m≥5. If E_+≠0, the roots λ₁,λ₂ of E_+λ²+2Bλ+E_−=0 satisfy |λ₁λ₂|=|E_−/E_+|=1. The sequence
x_j=K_{3+2j}, j≥0, solves the recursion and lies in ℓ². If both roots have modulus one, a nonzero solution (including the
form (c₁+c₂j)λ^j for a double root) does not tend to 0, so x=0. Otherwise exactly one root λ has |λ|<1 and x_j=x₀λ^j. In all cases,
returning to k_m (|k_m|=|K_m|, and the half-angle phases cancel in the products),

(8) k_m k_{m+4}=k_{m+2}² and |k_{m+2}|≤|k_m| for all odd m≥3.

These hold on a dense subset of N₀ and are closed conditions, so they hold on N₀, hence on all of U.

**(e) Conclusion.** At u∈U, k₃=0 would by (8) give k_m=0 for all odd m, impossible since u is not exceptional. So k₃≠0; put
μ=k₅/k₃. If k₅=0, then all k_m=0 for m≥5 by (8), and μ=0. If k₅≠0, (8) gives k_{m+2}/k_m=k₅/k₃ inductively, and ℓ² forces |μ|<1. ∎

**Remark (closure).** (8) holds on the closure of U by continuity. So at every non-exceptional point of the closure of U where all even
modes F_m, m≥2, vanish (which is also true on the closure, by continuity) the proof of (e) applies verbatim, and the conclusion of Lemma 4 holds there too.

## 5. Two types of components

**Lemma 5.** Let U₀ be a connected component of U. Either k₅≠0 everywhere on U₀ (*type I*), or k_m=0 on U₀ for all m≥5 (*type II*).
In type I, A(u)={α(u)} for u∈U₀ with α:U₀→R/2πZ of class C^{1,1}_loc, and

Φ:=k₅⁷/k₇⁵=k₃²/μ³ (weight 0) is a nonzero constant on U₀.

*Proof.* On U'={u∈U₀ : k₅(u)≠0}, k₃,k₅,k₇≠0. For α∈A(u), e^{3iα}=G₃/F₃ and e^{5iα}=G₅/F₅, so e^{iα}=(G₃/F₃)²(F₅/G₅). Thus A(u) has exactly one
element, a C^{1,1} function of u, and Lemma 3 applies on U'. With λ=K₅/K₃=K₇/K₅=K₉/K₇, (5) and (6) give

D_+K₅/K₅=(5/2)(τ_−/λ−σ_+), D_+K₇/K₇=(7/2)(τ_−/λ−σ_+), D_−K₅/K₅=(5/2)(σ_−−τ_+λ), D_−K₇/K₇=(7/2)(σ_−−τ_+λ).

As Φ=K₅⁷/K₇⁵ (the phases cancel), D_±Φ=0: Φ is locally constant on U', and Φ=k₃²/μ³ by Lemma 4.

Suppose U' is neither empty nor U₀. As U₀ is connected and U' is open, there is u*∈U₀∖U' in the closure of U'. Take a geodesic disc N₁⊂U₀ around
u* with |k₃|≥ε>0 on it, and w∈N₁∩U'. On the segment from w to u* let z be the first point with k₅(z)=0. On [w,z), Φ is
constant and finite; but as we approach z, μ=k₅/k₃→0 while |k₃|≥ε, so |Φ|→∞. Contradiction. So U'=U₀ or U'=∅; in the latter case all
k_m, m≥5, vanish on U₀ by Lemma 4. ∎

## 6. U is empty

**Lemma 6.** Every boundary point of a component U₀ of U is exceptional.

*Proof.* Let z₀∈∂U₀ be non-exceptional. Points of ∂U₀ are not in U (a component of an open set is open and closed in it), so 0 or π lies in A(z₀). By the closure remark, k₃(z₀)≠0.

*Type II.* On U₀, k₅=0 and D_−F₃=D_+F₅=0, similarly D_−G₃=0. The function ρ=G₃/F₃ on U₀ has weight 0, modulus 1 and D_−ρ=0; since the conjugate of
ρ is 1/ρ, also D_+ρ=0. So ρ is constant on U₀. By continuity ρ=G₃(z₀)/F₃(z₀)=±1, as 0 or π is in A(z₀). But all F_m,G_m with m=2 or m≥4 vanish on U₀, so ρ=1 gives
0∈A(u) and ρ=−1 gives π∈A(u) for u∈U₀, contrary to U₀⊂U.

*Type I.* On U₀, |μ|³=|k₃|²/|Φ| with Φ a nonzero constant, so by continuity μ(z₀)=k₅(z₀)/k₃(z₀)≠0, and |μ(z₀)|<1 by the closure remark. Choose a
small geodesic disc N₁ around z₀ on which k₃≠0, k₅≠0 and |k₃|−|k₅|≥ε>0. On U₀∩N₁, differentiate G₅=e^{5iα}F₅, G₃=e^{3iα}F₃ and use Lemma 1 for f and g:

e^{2iα}(D_+F₅+5iF₅D_+α)=D_−F₃+3iF₃D_−α, D_−F₃=D_+F₅,

so i e^{2iα}k₅D_+α−i k₃D_−α=(1−e^{2iα})D_+F₅ and, as |D_±α|=|∇α|,

(9) ε|∇α|≤2 Lip(f)|sinα| on U₀∩N₁.

Take w∈U₀∩N₁ and go along the segment from w to z₀; let z be the first point not in U₀. Then z∈∂U₀∩N₁, so 0 or π is in A(z); and since
k₃(z),k₅(z)≠0, A(z) has one element. The graph of A is closed, so α tends to 0 or to π along [w,z) as we approach z. But by (9)
ln|tan(α/2)| has derivative bounded by 2Lip(f)/ε along [w,z), so it stays bounded. Contradiction. ∎

**Lemma 7.** If f_o is linear on the circle e^⊥ for each e in a set E₀⊂S² that spans R³, then there is one a∈R³ with f_o(v)=a·v for all v∈∪_{e∈E₀}e^⊥.
The same holds for any odd function.

*Proof.* Extend f_o 1-homogeneously. Let e₁,e₂,e₃∈E₀ be linearly independent, f_o=a_i·v on e_i^⊥. On the line e₁^⊥∩e₂^⊥ we have (a₁−a₂)·v=0, so
a₁−a₂=x₁e₁+x₂e₂ and a:=a₁−x₁e₁=a₂+x₂e₂ satisfies f_o=a·v on e₁^⊥∪e₂^⊥. The plane e₃^⊥ meets e₁^⊥ and e₂^⊥ in two different lines, on which
a₃·v=f_o=a·v; so f_o=a·v on e₃^⊥. For any other e∈E₀, since the three planes span(e_i,e_j) have intersection {0}, e is independent of some
pair e_i,e_j, and the same argument gives f_o=a·v on e^⊥. ∎

**Proposition 1.** U=∅.

*Proof.* Suppose U₀ is a component of U. As U=−U, −U₀ is a component: either −U₀=U₀ or −U₀∩U₀=∅.

*Case 1: −U₀=U₀.* If U₀ is of type II, ρ=G₃/F₃ is constant on U₀ (proof of Lemma 6) and ρ(−u) is the conjugate of ρ(u), so ρ=±1 and 0 or π lies in A(u), a contradiction.
If U₀ is of type I, α:U₀→(R/2πZ)∖{0,π} is continuous on a connected set, so its image is in one of the two open half circles. But
α(−u)=−α(u) lies in the other one. Contradiction.

*Case 2: −U₀∩U₀=∅.* Let u∈U₀ and v∈u^⊥. The great circle v^⊥ contains u∈U₀ and −u∉U₀, so it contains a point e∈∂U₀; then v∈e^⊥. Thus

(10) every circle u^⊥, u∈U₀, is contained in ∪_{e∈∂U₀}e^⊥.

By Lemma 6 every e∈∂U₀ is exceptional, so f_o is linear on e^⊥.

If ∂U₀ spans R³, Lemma 7 and (10) show that f_o is linear on u^⊥ for u∈U₀; as f_e is constant there by Lemma 2, u is exceptional. Contradiction.

If ∂U₀ does not span R³, it lies in a great circle v₀^⊥. Let H_± be the two open hemispheres bounded by v₀^⊥. U₀ is open, so it meets one of them, say
H_+; as H_+ is connected and has no point of ∂U₀, H_+⊂U₀. Hence H_−⊂−U₀ is disjoint from U₀, and so, U₀ being open, U₀=H_+ and ∂U₀=v₀^⊥. Now ∪_{u∈H_+}u^⊥=S²∖{±v₀}, so
f_e=c on S² by Lemma 2 and continuity, and (R) with W=S² shows that f, hence f_o, is C¹ on S². For each unit e∈v₀^⊥, f_o is linear on the circle e^⊥
through v₀, so it is determined there by its value and derivative at v₀: f_o(v)=a·v with a=f_o(v₀)v₀+∇_{S²}f_o(v₀), the same a for all e. These circles cover S². So every
u∈S² is exceptional, a contradiction. ∎

## 7. End of the proof for n=3

By Proposition 1, for every u∈S² one of the angles 0, π is in A(u). (From here on one may also quote Myroshnychenko, Theorem 1.3, loc. cit.; here is a short proof.)
Let P=f_o, Q=g_o; recall f_e=g_e. Put R=Q−P, T=Q+P and

Λ_+={u : R is linear on u^⊥}={0∈A(u)}, Λ_−={u : T is linear on u^⊥}={π∈A(u)}.

These are closed symmetric sets with Λ_+∪Λ_−=S². If Λ_+=S², the odd 1-homogeneous extension of R is linear on every plane, so it is linear and g(v)=f(v)+a·v. If
Λ_−=S², likewise g(v)=f(−v)+a·v. Suppose neither holds: V_+=S²∖Λ_−⊂Λ_+ and V_−=S²∖Λ_+⊂Λ_− are open, symmetric, disjoint and nonempty.
S² is the disjoint union of V_+, V_− and E=Λ_+∩Λ_−, and P and Q are linear on e^⊥ for e∈E.

A great circle not meeting E lies in V_+ or in V_− by connectedness, and since any two great circles meet, not both possibilities occur. By symmetry (replace g(v) by g(−v))
assume no great circle lies in V_−. Let u∈V_−. For each v∈u^⊥ the great circle v^⊥ contains u∈V_−, so it meets E. So u^⊥⊂∪_{e∈E}e^⊥. If E spans
R³, Lemma 7 for P and for Q shows that both are linear on u^⊥, so u∈E, a contradiction. If E is contained in a great circle v₀^⊥, each open hemisphere H_± bounded
by v₀^⊥ lies in V_+ or in V_−, and by symmetry both lie in the same one. The other one is an open subset of v₀^⊥, so it is empty; contradiction.

This proves Theorems 1 and 2 for n=3: in Theorem 1, h_L(v)=h_K(±v)+a·v means L=±K+a. ∎

## 8. Planar projections in Rⁿ, n≥4

For every 3-dimensional linear subspace V, the restrictions of f and g to V∩S^{n−1} satisfy the hypotheses for n=3 (in Theorem 1 they are the support functions of K|V, L|V). So f_e=g_e on V, and, with P=f_o, Q=g_o, R=Q−P, T=Q+P
extended 1-homogeneously,

(11) on every 3-dimensional V, R is linear or T is linear.

If R is linear on every 2-plane, it is linear on Rⁿ and g(v)=f(v)+a·v; if T is linear on every 2-plane, g(v)=f(−v)+a·v. Suppose R is not linear on a plane S₁ and T is not
linear on a plane S₂. By (11) no 3-dimensional V contains both, so S₁∩S₂={0}. For y∈S₂∖{0}, S₁+Ry is 3-dimensional and R is not linear on it, so T is linear on it. For
x∈S₁∖{0}, similarly R is linear on Rx+S₂. In particular T is linear on S₁ and R is linear on S₂. Let x,x' be a basis of S₁, y,y' a basis of S₂, and S'=span(x+y,x'+y'), a plane. For real a,b

T(a(x+y)+b(x'+y'))=T(ax+bx')+T(ay+by'), R(a(x+y)+b(x'+y'))=R(ax+bx')+R(ay+by').

The first term of the first right side is linear in (a,b) and the second is not; in the second equation the first term is not linear in (a,b) and the second is. So neither R nor T is linear on S',
contradicting (11) for any V⊃S'. ∎

## 9. How the obstructions in earlier proofs are avoided

- Golubyatnikov and Myroshnychenko assume that no projection has a direct symmetry. That gives a single-valued continuous angle on S². With symmetries the angle can jump by 2π/d at walls, and near
  directions with disc projections it is unrestricted. Here the angle is studied only on U, and Lemma 4 shows that on U the only possible symmetry is that of a purely cubic odd part (type II),
  which cannot be adjacent to anything else in U (Lemma 5).
- C² regularity is assumed in Myroshnychenko's Theorem 1.2. Here Lemma 2 needs only continuity and gives constant width behaviour on W, which for convex bodies implies C^{1,1}; no more is used.
- The earlier note in this repository (one analytic support function) used analyticity to make the set of disc directions finite. Here that set can be arbitrary; it is only used through the
  covering property (10).

## 10. Verification

`verify_identities.py` (sympy) checks symbolically Lemma 1 on sample polynomials, (2), (7), the formulas for E_+ and B in terms of y=cot α, and the final polynomial.
Run `python verify_identities.py` (about one minute). Expected output:

```
1. D_+F_m=D_-F_{m-2} and [D_-,D_+]=-2m on sample polynomials: ok
2. generic commutator: ok
3. recursion E_- K_{m-2}+2B K_m+E_+ K_{m+2}=0: ok
4. E_+=-sin(a) D_+D_+ cot a ; B=2 s^4 y_+y_- + s^2 y Lap y + 2: ok
5. A + Y**3*b + 3*Y*b - b**2 + 1 (must vanish on the range of y)
```

The remaining steps are not computational and have been checked only by hand.

## 11. Remarks added after the review

- **Priority:** see the verdict in Section 0. Fang's proof was read by the referee but not refereed.
- In Lemmas 5 and 6 the discs N₁ are geodesically convex, so the segments used stay inside them.
- In Section 7 the set E may be empty; this falls under the case "E is contained in a great circle".
- Type II components cannot exist at all, by a short local argument given in the referee's report; the proof does not
  need this, but it would shorten Lemma 6 and Proposition 1.
- "Every great circle through U₀ meets its boundary" is used only when U₀ and −U₀ are disjoint, where it is true.
- Related: Myroshnychenko, Ryabogin and Saroglou (arXiv:2609.27192) on projections with 3-fold symmetry.
