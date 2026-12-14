# Perfect bases and prescribed representation functions in every order above two

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Throughout, \(h\) is an integer at least three. In an abelian group \(G\), write \(jG=\{jx:x\in G\}\) for the image of multiplication by \(j\). For \(A\subseteq G\), let \(r_{A,h}(t)\) count **unordered multisets of exactly \(h\) elements of \(A\)** with sum \(t\), repetitions allowed. We call \(A\) a basis if this count is always positive and perfect if it is always one.

## The classification

**Theorem.** For any infinite abelian group \(G\) of cardinality \(\kappa\), the following are equivalent:

1. There is a perfect basis of order \(h\).
2. Every function \(f\) on \(G\) taking cardinal values at most \(\kappa\), with fewer than \(\kappa\) zeros, is \(r_{A,h}\) for some \(A\subseteq G\).
3. The following two conditions hold:
   \[
   |jG|=\kappa\quad(1\le j\le h),\qquad
   \text{not}\big(h\text{ is even and }|(h+1)G|=2\big).
   \]

If a dilation condition fails, no basis has a uniform finite bound on \(r_{A,h}\). If only the last condition fails, the optimal uniform bound is two.

For countably infinite \(G\), statement 2 concerns exactly the functions \(G\to\mathbb N_0\cup\{\infty\}\) with finitely many zeros. This gives the universality case of [Nathanson, *Every function is the representation function of an additive basis for the integers*, Problem 6, p. 71 (2005)](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2005-110.pdf#page=17) in every order \(h\ge3\), not the set of individual profiles for each nonuniversal group. For order two see [the separate pair result](PROOF.md); the criterion differs there. The insertion argument builds on Nathanson’s prescribed-count constructions and on [Konyagin–Lev’s order-two transfinite construction, pp. 5–6](https://arxiv.org/pdf/0901.1649#page=5).

## 1. Necessity

Any basis has size \(\kappa\). If its counts are uniformly bounded, then on that basis the fibers of multiplication by \(j\) are uniformly bounded for \(1\le j\le h\): add \(h-j\) copies of one fixed basis element to each diagonal \(j\)-tuple. Hence all the dilation conditions hold.

Put \(N=h+1\), \(H=NG\). Suppose \(h\) is even and \(H=\{0,z\}\) has order two. Given \(a\) in a supposed perfect basis, choose \(t\in -a+H\) with \(Nt=z\), possible since \(N\) is odd. If \(y_1+\cdots+y_h=t\) is a representation, some \(Ny_i\) equals \(t+a\): otherwise all \(Ny_i\) would equal the other element of \(H\), summing to zero rather than \(z\). But
\[
  h y_i = a+\sum_{j\ne i} y_j.
\]
Uniqueness would force every \(y_j=a\), whence \(Nt=hNa=0\). This contradiction establishes \(1\Rightarrow3\). Clearly \(2\Rightarrow1\).

## 2. Inserting a prescribed sum: the only exceptional collision

Assume the dilation conditions. Call sets of size less than \(\kappa\) small. Let \(A\) be a small set on which all sums of each fixed length \(1,\ldots,h-1\) are unique up to order. Let \(t\) be the next target. Take \(h\) fresh distinct elements with
\[
 y_1+\cdots+y_h=t. \tag{1}
\]
Their construction follows below. Inserting them should preserve the lower-order uniqueness and add one representation at \(t\). We also want all other new \(h\)-sums, called side sums, to avoid a given small set \(D\) containing \(t\) and all old \(h\)-sums. We include all zeros of a prescribed function in \(D\).

A sum of length \(k\le h\) has a pattern \(p\in\mathbb N_0^h\) of fresh multiplicities, \(|p|_1\le k\), together with an old sum of length \(k-|p|_1\). For two competing sums of the same length, let \(d=p-q\) be their pattern difference. Both \(\sum d_i^+\) and \(\sum d_i^-\) are at most \(h\). When \(d\) is nonconstant let
\[
  g(d)=\gcd_{i<h}|d_i-d_h|.
\]
Under (1), the image of \(d\cdot y\) is a translate of \(g(d)G\): substitute \(y_h=t-\sum_{i<h}y_i\) and use Bézout's identity.

**Pattern lemma.** If \(g(d)>h\), then up to sign and permutation
\[
 d=(h,-1,\ldots,-1).
\]
Indeed, put \(g=g(d)\). All entries have the same residue modulo \(g\), lie in \([-h,h]\), and are not all equal. Thus they take two values \(r\) and \(r-g\) with \(1\le r\le h\). If the former occurs \(p\) times and the latter \(q=h-p\) times, then
\[
 g\le h/p+h/q=h^2/(pq).
\]
For \(p,q\ge2\) one has \(pq\ge h\), impossible. Upon changing sign we may suppose \(p=1\). Then \(g-r\le h/(h-1)<2\), so \(g-r=1,\ r=h\). This is where \(h\ge3\) matters.

For every nonconstant \(d\) with \(g(d)\le h\), forbid \(d\cdot y\) from being the difference of the corresponding old sums. These are small forbidden sets for finitely many forms. Also forbid each nonconstant side pattern \(p\) to produce a value in \(D\); here \(g(p)\le h\). Distinctness and freshness of the \(y_i\) are included by the length-one patterns. If \(H\) is small, additionally require that the new points are distinct modulo \(H\) from each other and from \(A\), having maintained this invariant on \(A\). These extra restrictions use \(y_i-y_j\) and \(y_i\); under (1) their images have size \(\kappa\) since \(h\ge3\).

Call all the preceding restrictions the *ordinary exclusions*. If they hold, equal patterns for two new sums force identical multisets by lower-order uniqueness in \(A\). A nonzero constant \(d\) can only compare the all-ones pattern of length \(h\) with a completely old sum; this is the intended insertion at \(t\). The only nonzero constant fresh pattern is likewise all ones. The pattern lemma shows that every remaining collision between different new multisets has exactly the form
\[
 h y_i=a+\sum_{j\ne i}y_j,\quad a\in A,\qquad
 \text{equivalently}\qquad Ny_i=t+a. \tag{2}
\]
In fact the coordinate \(h\) uses up one entire multiset, and the other must use each remaining fresh point once and one old point. For a fixed \(i\) at most one \(a\) works. Different \(i\)'s give different diagonal sums: their pattern differences have entries \(h,-h\) and at least one zero, with gcd of differences \(h\). Thus every side sum has multiplicity one or two, is new, and a double side sum can only occur at \(h y_i\) in (2). All lower-order uniqueness properties are preserved.

## 3. Avoiding small sets

We use two elementary ways to achieve the ordinary exclusions.

**Avoidance lemma.** Given finitely many homomorphisms \(\phi_i:L\to K_i\) of abelian groups with images of size \(\kappa\), and small sets \(B_i\subset K_i\), there is an \(x\in L\) with \(\phi_i(x)\notin B_i\) for each \(i\).

Induct on the number of maps. If \(\phi_j(\ker\phi_i)\) is small for some \(i\ne j\), then the \(\phi_j\)-image of \(\phi_i^{-1}(B_i)\) is small: it lies in at most \(|B_i|\) translates of the same small subgroup. Add that image to \(B_j\) and drop \(i\). Otherwise select a fiber of \(\phi_1\) outside \(B_1\); on the corresponding kernel all remaining maps still have image of size \(\kappa\). Translate the forbidden sets and apply induction on the kernel. This argument uses only finite products and unions of small cardinals.

Parameterize (1) by \(G^{h-1}\). The avoidance lemma handles all ordinary exclusions, by the image calculation in Section 2. If \(H\) is small, one may first prescribe arbitrary \(c_i\in H\) with \(\sum_i c_i=Nt\) and impose \(Ny_i=c_i\). Choose preimages for \(i<h\), taking the last point from (1). The parameter group is then restricted to a coset of \(G[N]^{h-1}\), where \(G[N]=\{x:Nx=0\}\). Its index is small, so each previously large image still has size \(\kappa\); otherwise the full image would be small.

**Finite subgroup sampling.** We will also use a positive proportion of choices when \(|H|\le2\). Then \(2NG=0\) and every finitely generated subgroup is finite. Let \(U\) range over finite subgroups of \(G\) ordered by inclusion, eventually containing \(t\) and satisfying \(NU=H\). Limits below are in this directed order: a property holds eventually when it holds for every finite subgroup containing some fixed finite subgroup. In the countable case one may simply use an increasing exhaustion, adding one generator per step.

Choose a uniform tuple in \(U^h\) subject to (1), optionally also fixing \(Ny_i=c_i\) as above. Each coordinate is uniform in \(U\), or in its assigned fiber, respectively. The probability of violating any ordinary exclusion tends to zero. To see this, each ordinary form has uniform distribution on a coset of its image \(I_U\) on the parameter group \(U^{h-1}\) or \(U[N]^{h-1}\). These images increase to one of cardinality \(\kappa\). For a fixed small forbidden set \(B\), let \(J=\langle B\rangle\); it is finite if \(B\) is finite and otherwise has size at most \(|B|\), hence is small. The probability of hitting \(B\) is at most
\[
  |I_U\cap J|/|I_U|=1/[I_U:I_U\cap J]\longrightarrow0.
\]
Indeed the images of \(I_U\) in \(G/J\) increase to an infinite group, independently of any translation of the sampling coset. Sum over finitely many exclusions. This also covers singular \(\kappa\).

## 4. Building the profile

Give each \(t\) precisely \(f(t)\) tokens; well-order the tokens in order type the initial ordinal of \(\kappa\). Start with \(A=\varnothing\), insert as below and take unions at limit stages. Each proper initial segment adds at most \(h\) elements per token, hence the current \(A\) is always small when a choice is required. At target \(t\), include all old \(h\)-sums, \(t\) and all zeros of \(f\) in \(D\). This is a small set.

An incidental side sum can occur only once, before that target's first token, and gives either one or two representations. We arrange that two are allowed whenever they occur. Credit these representations to that many initial tokens for that target, skipping the credited tokens when encountered. At every other token perform an insertion. Thus if \(t\) is already represented and an insertion at \(t\) is needed, necessarily \(f(t)\ge2\). This accounting is valid for infinite cardinals too: all representations in the union occur at some stage, and each is charged to a different token, with every token accounted for.

Write
\[
 F=\{x:f(hx)\ge2\},\qquad E=G\setminus F.
\]
By Section 2 we need only ensure that (2) happens exclusively with \(y_i\in F\). We describe the choices at every insertion.

### 4.1. At least three values of \(Nx\)

If \(|H|=\kappa\), include all \(Ny_i\notin t+A\) in the avoidance lemma, since each corresponding image has size \(\kappa\). Otherwise \(A\) has distinct classes modulo \(H\); there is at most one forbidden \(b\in(t+A)\cap H\). Choose \(c_i\in H\) of sum \(Nt\), all avoiding \(b\) if it exists. After choosing the first \(h-2\), the penultimate choice need avoid at most two values. Use the avoidance lemma with these prescribed values. No double side sum occurs.

### 4.2. Exactly two values of \(Nx\), with \(h\) odd

Write \(H=\{0,z\}\) and \(P_c=\{x:Nx=c\}\). For each \(c\in H\), consider the density of \(F\) within \(P_c\cap U\). Select a common limit point \((\alpha_0,\alpha_z)\) of the two densities along arbitrarily large finite subgroups \(U\). That is, they can be made simultaneously as close to these values as desired while containing any prescribed finite subgroup. Such a point exists by compactness, intersecting the closures of all tails of the directed family. Throughout the construction avoid putting into \(A\) any elements of \(F\cap P_c\) for which \(\alpha_c=0\). With any fixed fiber prescriptions, these extra exclusions have probability tending to zero along the indicated choices of \(U\).

Put \(u=Nt\). If \(u\notin t+A\), choose all \(c_i=u\); their sum is \(u\) since \(h\) is odd. This avoids (2). If \(u=t+a\) with \(a\in A\), then
\[
 a=h t,\quad h a=t,\quad Na=u.
\]
Indeed \(2NG=0\) and \(h^2-1=(h-1)N\) is divisible by \(2N\). Hence \(t\) is already represented and this insertion requires \(f(t)\ge2\), so \(a\in F\cap P_u\). The invariant gives \(\alpha_u>0\). Choose \(c_1=u\), \(c_i=u+z\) for \(i>1\), again of sum \(u\). Only the first coordinate can cause (2), since \(A\) has distinct classes modulo \(H\). Require \(y_1\in F\), which has probability approaching \(\alpha_u>0\). Finite subgroup sampling now meets all exclusions and the invariant.

### 4.3. Exponent dividing \(h+1\)

Here \(H=\{0\}\), \(h x=-x\). If \(a=-t\in A\), the target is already represented by \(h\) copies of \(a\), so an insertion at \(t\) requires \(a\in F\). In this case **all** the \(y_i\) must be in \(F\); if \(-t\notin A\) none is required to be in \(F\).

Write \(\alpha_U=|F\cap U|/|U|\). If arbitrarily large \(U\) satisfy \(\alpha_U\ge1/2+\epsilon\) for some fixed \(\epsilon>0\), use only elements of \(F\) throughout. The probability under (1) that all \(y_i\) belong to \(F\) is at least \(\alpha_U^{h-2}(2\alpha_U-1)\) by first choosing \(h-2\) points and intersecting the final two translates. This beats the ordinary exclusions. If instead \(E\) has this majority property, use only elements of \(E\); then the case \(-t\in A\) never requires insertion. We are left with \(\alpha_U\to1/2\).

If for every fixed \(t\) a positive proportion (depending on \(t\)) of the tuples (1) lie in \(F^h\) along arbitrarily large \(U\), again use only \(F\). Otherwise there is a fixed \(t_0\) for which this proportion tends to zero. We show that \(F\) then agrees up to vanishing relative error with a **single coset \(C\) of index two in \(G\)**.

Use normalized Fourier coefficients \(\widehat b(\chi)=|U|^{-1}\sum_{x\in U}b(x)\overline{\chi(x)}\) for \(b=1_{F\cap U}\). Fourier inversion and Parseval give
\[
 o(1)=\alpha_U^h+\sum_{\chi\ne1}\widehat b(\chi)^h\chi(t_0),
 \qquad
 \sum_{\chi\ne1}|\widehat b(\chi)|^2=\alpha_U(1-\alpha_U).
\]
The largest nontrivial magnitude \(M_U\) thus satisfies
\[
 \alpha_U^h-o(1)\le M_U^{h-2}\alpha_U(1-\alpha_U).
\]
As \(h\ge3\), \(M_U\to1/2\). A maximizing character must eventually have order two, since otherwise it and its distinct conjugate would together exceed the available square mass. Its coefficient is real. Choose the sign of that character matching the sign of the coefficient, and let \(C_U\) be its corresponding level set. Then
\[
 |(F\cap U)\mathbin\triangle C_U|/|U|=1/2-M_U\longrightarrow 0.
\]

For \(U\subset V\) with \(V\) generated by \(U\) and one more element, \([V:U]\le N\). For all sufficiently large \(U\), the errors at \(U,V\) are each below \(1/(4(N+1))\), hence \(C_U\) and \(C_V\cap U\) differ on less than half of \(U\). Two distinct signed character halves disagree on half or all of \(U\); a constant restriction also disagrees on half. Therefore \(C_V\cap U=C_U\). By adjoining generators one by one, this holds for every inclusion beyond the same threshold. The signs at zero are consistent, and so are the underlying order-two characters. They give a single character on \(G\) with the asserted coset \(C\). In particular \(N\) is even, so \(h\) is odd.

Use only labels in \((F\cap C)\cup(E\setminus C)\), a restriction of vanishing cost in finite subgroup sampling. When \(-t\notin A\) no other restriction is needed. When \(-t\in A\) and insertion is required, \(-t\in F\cap C\), so \(t\in C\). A proportion \(2^{1-h}\) of tuples (1) has every coordinate in \(C\): choose the first \(h-1\) in \(C\) and the last lies there because \(h\) is odd. The vanishing exclusions leave a choice entirely in \(F\cap C\). This completes the construction and proves \(3\Rightarrow2\).

## 5. The sharp bound in the exception

If the dilation conditions hold but \(h\) is even and \(|H|=2\), visit every target once, skipping those already represented. Use only the ordinary exclusions, with \(D\) consisting of the old sums and \(t\). Then each new side sum has at most two representations by Section 2 and can never receive another. This gives a basis with uniform bound two, optimal by Section 1. \(\square\)
