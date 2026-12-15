# Marginal deterministic Cox matchings characterize mass-stationarity

Research manuscript. Given the intensity \(\xi\), take just one ordinary Cox sample and insert a point at the origin. Suppose every measure-preserving point-only matching of this configuration leaves the law of the original rooted state unchanged after the configuration is forgotten. Then the original rooted state is mass-stationary for \(\xi\). This holds for *all* locally finite Radon directing measures on every locally compact second countable Hausdorff Abelian group, including atoms and mixtures, without randomized holding probabilities and without labels on multiple points. It is enough to exchange isolated pairs of singleton sites. The proof uses signed flux and stationarity instead of recovering the endpoint atoms in the Cox mixture.

[Last's Oberwolfach report with Thorisson, 2008, printed p.2673](https://ems.press/content/serial-article-files/46189#page=19) distinguishes testing the inserted Cox process jointly from testing only the averaged shifts of the original directing measure, and asks about the converse for the latter. The present result gives the converse throughout its usual locally compact second countable Abelian setting, in the stronger deterministic test form. [Last–Thorisson 2009, §2](https://arxiv.org/pdf/0906.2062#page=3) gives the exact ambient group convention. The exact published [Last–Thorisson 2011, Remark 4.8](https://repository.lsu.edu/cosa/vol5/iss2/1/) is cited indirectly by [Kriebel 2026](https://aleckriebel.com/research/mass-stationarity-measure-only-markov-transports/mass_stationarity_markov.pdf) and was not directly retrieved. The latter proves the unrestricted Markov transport characterization and explicitly excludes the smaller averaged Cox family from its claim. The Cox insertion equivalence for tests retaining the cloud is earlier; for example [Last–Thorisson 2011, Theorem 8.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2F5872FDE202DF2FAA705F23938AB1B7/S0021900200099356a.pdf/what_is_typical.pdf#page=11). The proof below is independent of the unrestricted Markov converse. The only shorter cycles not covered by the translated-hole argument are displacement orders two, three and four, which are treated directly.

## 1. Setting and theorem

Let \(Q\) be a sigma-finite measure on a measurable space \(\Omega\) with a jointly measurable additive action \(\theta\) of a locally compact second countable Hausdorff Abelian group \(G\). Let \(\xi_\omega\ne0\) be a measurable locally finite Radon measure. Use a genuinely covariant version, satisfying \(\xi_{\theta_t\omega}(B)=\xi_\omega(B+t)\) on the action space; a separate null exceptional set for each fixed shift is not a substitute for covariance at random shifts. Given \(\omega\), let \(\zeta\) have the Poisson law \(\Pi_{\xi_\omega}\), and put \(\nu=\zeta+\delta_0\). A matching of \(\nu\) is a Borel translation-covariant map of the sites of this integer-valued measure to themselves, an involution preserving \(\nu\), extended as the identity elsewhere. It sees the full integer-valued configuration but not \(\omega,\xi_\omega\), or a tag for the inserted copy. A proposed match acts on the ambient state by re-rooting to the destination of zero.

**Theorem.** Suppose that for every such matching \(\tau\), and every nonnegative measurable \(f\),
\[
    \int Q(d\omega)\int \Pi_{\xi_\omega}(d\zeta)\,
                   f(\theta_{\tau_{\zeta+\delta_0}(0)}\omega)=\int f\,dQ.
    \tag{1}
\]
Then \(Q\) is mass-stationary for \(\xi\). Conversely a mass-stationary \(Q\) satisfies (1).

We give the proof in the ambient space, which need not be standard Borel. The hypothesis tests its full law *after forgetting the Cox cloud*: invariance of the directing measure alone, if there is a larger hidden ambient state, would only give the conclusion for the directing-measure factor.

We use [Last–Thorisson 2009, (2.7), Theorems 4.1 and 6.3](https://arxiv.org/pdf/0906.2062) for the equivalence between mass-stationarity and the full ambient Mecke identity
\[
    C=C',\quad
    C(d\omega,dt)=Q(d\omega)\xi_\omega(dt),\quad
    C'=\mathcal R_*C,\quad
    \mathcal R(\omega,t)=(\theta_t\omega,-t).
    \tag{2}
\]
There is a direct necessity check requiring no standard Borel hypothesis on the ambient space. For \(t\ne0\) put
\[
  k(\mu,t)=\int\frac{1_{\{\tau_{\eta+\delta_0+\delta_t}(0)=t\}}}{1+\eta(\{t\})}\,\Pi_\mu(d\eta).
\]
Ordinary Poisson Mecke gives the moving terms in the matching integral as integrals of \(k(\xi_\omega,t)\) against \(C\); the division removes the partner's counting multiplicity. On the matching event its two sites have equal multiplicities, so by covariance and involutivity \(k(\mu,t)=k(\theta_t\mu,-t)\). The outgoing and incoming moving terms therefore coincide by (2). Add the same holding term to obtain (1), also for nonnegative nonintegrable \(f\).

## 2. Isolated singleton swaps and Cox mixing

Leave the involutions \(t=-t\) to §6. Choose a Borel half \(P\) of the remaining displacements, picking exactly one of \(t,-t\), using a Borel injection of \(G\) into the line. For a relatively compact Borel bin \(D\subset P\), make a graph on the distinct sites of \(\nu\) with edges at differences in \(D\cup(-D)\). Exchange the endpoints of a component of two connected sites only if *each site has multiplicity one*. The components partition the vertices, so the map preserves \(\nu\) deterministically. We may also require an arbitrary Borel gate
\[
            (t,\theta_s(\nu-\delta_s-\delta_{s+t}))\in \mathcal G
    \tag{3}
\]
where the pair is oriented from \(s\) to \(s+t\) with \(t\in D\). The gate does not know which of the two (if either) was the inserted point. The rule is Borel (the finite neighborhoods can be counted by integration of Borel indicators against a locally finite counting measure) and translation covariant.

Write \(\mu=\xi_\omega\). Applying the ordinary Poisson Mecke identity to the partner of zero inserts one more point at \(t\), contributing the intensity factor \(\mu(dt)\). If the partner is accepted, its multiplicity is one, so the count over sites equals the count with multiplicities. The rest of the cloud must be empty in
\[
        H_D(t)=(D\cup(-D))\cup(t+D)\cup(t-D),
        \qquad 0,t\in H_D(t)\quad(t\in D\cup(-D)).
\]
These restrictions include the absence of any *remaining* copy at either endpoint; the inserted copies are not tested for vacancy. The gate tests the rest of the cloud, rooted at \(0\) for \(t\in D\) and at \(t\) for \(t\in-D\). Put
\[
     w_D=e^{-\mu(H_D(t))},\quad \mu_D=\mu|_{H_D(t)^c},
     \quad \Delta f(\omega,t)=f(\theta_t\omega)-f(\omega).
\]
Since \(H_D(-t)=H_D(t)-t\), reversing the two endpoints changes the sign of \(\Delta f\), translates the Poisson law covariantly, and gives the same gate rooted at the oriented first endpoint. Thus (1) yields
\[
     \int_{t\in D} w_D\,\Delta f\,(C-C')(d\omega,dt)\,
                 \int 1_{\mathcal G}(t,\eta)\,\Pi_{\mu_D}(d\eta)=0
     \tag{4}
\]
for bounded nonnegative \(f\) of finite \(Q\)-integral. All signed terms in (4) are finite. For the outgoing term this uses at most one jump and for the incoming term it uses (1) for the ungated rule; reversal gives the same bounds for \(C'\). Poisson vacancy and outside independence give the factors as displayed.

For each displacement event inside \(D\), push the finite signed measure \(w_D\Delta f(C-C')\) forward to \(\mu_D\). Its signed Poisson mixture is zero by (4). The positive and negative parts have equal finite mass, as Poisson laws are probabilities. If that mass is positive, normalize both and use uniqueness of the directing law of a Cox process, [Last–Penrose, Theorem 13.7](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf). Hence the pushforward is zero. Product-rectangle uniqueness gives, for every bounded Borel \(h\),
\[
             \int_{t\in D}h(t,\mu_D) w_D\Delta f\,(C-C')=0.
     \tag{5}
\]
Importantly this conclusion still holds with arbitrary ambient \(f\). Only the gate, not \(f\), was constrained to observe the cloud.

## 3. Localize before shrinking the bins

Fix a symmetric compact window \(K\) containing \(0\), and let \(P_K=P\cap K\). Choose bounded nonnegative integrable \(f\) zero unless \(\mu(K+K)\le L\). Partition \(P_K\) into finitely many Borel bins \(D\). The sum of the weighted outgoing integrals for their ungated rules is at most \(L\int f\,dQ\). Whenever \(t\in P_K\cup(-P_K)\) and \(f(\theta_t\omega)>0\), one has \(H_D(t)\subset t+(K+K)\) for the bin containing \(t\) or \(-t\), so \(w_D\ge e^{-L}\). The sum of the weighted incoming integrals equals that outgoing sum by (1). Consequently
\[
 \int_{t\in P_K\cup(-P_K)} f(\theta_t\omega)\,C(d\omega,dt)
      \le e^L L\int f\,dQ.
     \tag{6}
\]
Reversal and the outgoing bound show that \((f(\theta_t\omega)+f(\omega))(C+C')\) on \(P_K\) is finite. No unweighted incoming moment has been assumed.

Take finite partitions whose within-bin differences lie in successively shrinking identity neighborhoods; they exist by compactness of \(K\) and local metrizability. For the bin containing fixed \(t\in P_K\),
\[
        w_D\longrightarrow w(\mu,t)=e^{-\mu(K_t)},\qquad
        \mu_D\longrightarrow b(\mu,t)=\mu|_{K_t^c}\ \text{vaguely},
        \qquad K_t=\{-t,0,t,2t\}.
\]
Indeed the hole always contains these four sites and is contained in arbitrarily small neighborhoods of them. Finiteness of \(\mu\) on the compact set \(K+K\) gives both convergences even with atoms at any of the sites. Sum (5), pass to the limit dominated by (6) for bounded continuous tests of the measure coordinate and bounded Borel tests of \(t\), then use finite signed measure uniqueness to extend to all bounded Borel \(h(t,b)\). The result is
\[
           \int_{P_K}(f(\theta_t\omega)-f(\omega))
               h(t,b(\mu,t))\, w(\mu,t)\,(C-C')(d\omega,dt)=0 .
     \tag{7}
\]
Only the punctured intensity is identified by Cox mixing. There is no attempt to remove or infer the four atom masses from the gate.

## 4. Conserve the signed flux, then read the repeated holes

On \(\Omega\times P_K\) set \(\mathcal T(\omega,t)=(\theta_t\omega,t)\), a measurable bijection with measurable inverse. Write \(N=w(C-C')\) for the local signed difference. Exhaust \(\Omega\) by sets \(B_j\) with finite \(Q\)-mass and \(\mu(K+K)\le L_j<\infty\). By (6) and reversal, both positive terms in \(N\), and their \(\mathcal T\)-pushforwards, are finite over each \(B_j\times P_K\). Finite restrictions to this exhaustion give an unambiguous Jordan pair for the local difference. In particular \(|N|\) is sigma-finite, and identities of local signed differences on the exhaustion imply identities of their Jordan pairs.

Take \(f=1_B\) with \(B\subset B_j\) and include arbitrary displacement indicators in \(h\) in (7). Rectangle uniqueness of finite signed measures on the exhaustion gives
\[
                \mathcal T_*N=N,\qquad
                \mathcal T_*(g(b)N)=g(b)N
     \tag{8}
\]
for every bounded Borel function \(g\) of the punctured measure. In particular \(\mathcal T_*|N|=|N|\). Substituting the first equality into the second gives \((g(b\circ\mathcal T^{-1})-g(b))N=0\) locally, so the two values of \(g\) agree \(|N|\)-almost everywhere. Use a countable family separating Radon measures and invariance of total variation for all integer shifts. Then
\[
            b(\theta_{kt}\mu,t)=b(\mu,t)
                    \quad\text{for every }k\in\mathbb Z,\quad |N|\text{-a.e.}
     \tag{9}
\]

If \(t\) has infinite order or finite order at least five, (9) forces \(\theta_t\mu=\mu\). Indeed \(\theta_{kt}\mu-\mu\) is supported on \(K_t\) for each \(k\), so for \(D_0=\theta_t\mu-\mu\) all translates \(\theta_{kt}D_0\) are also supported there by subtraction. Any nonzero mass of \(D_0\) would be at one of the four sites of \(K_t\) and its translation orbit would have more than four sites. Strict positivity of \(w\) implies \(C=C'\) off the period sector on these orders.

To treat the period sector, let \(M\) be \(C\) restricted to \(\theta_t\mu=\mu,\ t\in P_K\), and if desired to a specified set of orders. For each \(\mu\), its stabilizer \(H_\mu\) under translation is a closed subgroup and \(\mu|_{H_\mu}\) is a multiple of Haar measure, possibly zero. Thus it is inversion invariant. The condition of being a period is Borel and unchanged by \(\mathcal T\) and reversal; on the positive sector \(C'=\mathcal T^{-1}_*M\), by negating the displacement first, then moving the ambient state by \(-t\). The latter move need not fix hidden marks. Since \(w>0\) is \(\mathcal T\)-invariant there, (8) gives
\[
                       \mathcal T_*M+\mathcal T^{-1}_*M=2M .
     \tag{10}
\]
Read this on each exhaustion block by writing \(N=w(M-\mathcal T^{-1}_*M)\), moving \(w\) outside the pushforward, then dividing the equality of two positive measures by \(w\). For a set of finite \(M\)-mass, its masses under \(\mathcal T^k_*M,\ k\in\mathbb Z,\) are finite by induction using (10) and obey the arithmetic-progression recurrence. Their nonnegativity forces a constant sequence. By a finite-mass exhaustion \(\mathcal T_*M=M\), hence \(C=C'\) on the period sector.

## 5. The displacement cycles of orders three and four

Fix \(m=3\) or \(4\). Here \(K_t=\langle t\rangle\) is the full finite cyclic subgroup of order \(m\). Let \(S\) be the sector of displacements of this order on which (9) holds. Use the same predicate at negative \(t\): it is invariant under \(\mathcal T\) and under negation of \(t\) alone, since the punctured subgroup is unchanged and all integer powers occur. The flux is supported there, so \(C=C'\) off it. On \(S\), \(w=e^{-\mu(\langle t\rangle)}\) is \(\mathcal T\)-invariant. Divide out the positive factor in (8) to conclude that \(F=(C-C')|_{S\cap\{t\in P_K\}}\) is a \(\mathcal T\)-invariant local signed difference.

Write \(\mu=\mu_{\rm c}+\mu_{\rm a}\) for its diffuse and purely atomic parts. These are measurable kernels, for instance by integrating \(1_{\{\mu(\{x\})=0\}}\) and its complement against \(\mu(dx)\). Because (9) means \(\mu\) translates by \(t\) unchanged off the finite set \(\langle t\rangle\), one has \(\theta_t\mu_{\rm c}=\mu_{\rm c}\). The restrictions of \(\mu_{\rm c}\) to its period subgroup are Haar multiples. Since \(S\) is invariant under negation of \(t\) at fixed \(\mu\), the diffuse contribution on negative displacements reflects into the positive diffuse contribution \(V\). On \(S\cap\{t\in P_K\}\) define
\[
      V(d\omega,dt)=Q(d\omega)\mu_{\rm c}(dt),\qquad
      A_+(d\omega,dt)=Q(d\omega)\mu_{\rm a}(dt),\qquad
      A_-(d\omega,dt)=Q(d\omega)\mu_{\rm a}(-dt),
\]
with these formulas restricted to the sector. By reversal,
\[
                 F=(V+A_+)-\mathcal T^{-1}_*(V+A_-).
     \tag{11}
\]
The explicit positive measure \(\Lambda=\sum_{j=0}^{m-1}\mathcal T^j_*(V+A_++A_-)\) is sigma-finite: each summand is sigma-finite, and a finite intersection of their exhaustions suffices. It is invariant under \(\mathcal T\), since \(\mathcal T^m\) is the identity. Take Radon–Nikodym densities of \(V,A_+,A_-\) against \(\Lambda\), and evaluate them at the \(m\) states \(\mathcal T^i(\omega,t)\), writing them respectively as \(v_i,u_i^+,u_i^-\). These are finite and nonnegative, simultaneously almost everywhere after a finite union of exceptional sets. Let \(a_i=\mu(\{it\})\) and use cyclic indices modulo \(m\). By (11) and flux invariance, the quantity
\[
             \kappa=(v_i+u_i^+)-(v_{i+1}+u_{i+1}^-)
     \tag{12}
\]
is the same for every \(i\), almost everywhere. The following three constraints hold for the densities:
\[
 \begin{split}
 u_i^+=0\ \text{if }a_{i+1}=0,\qquad u_i^-=0\ \text{if }a_{i-1}=0,
 &\qquad a_{i-1}u_i^+=a_{i+1}u_i^-,\\
 v_i&=0\ \text{if }a_{i+j}>0\ \text{for some }j\not\equiv0
                                  \ \text{coprime to }m .
 \end{split}
     \tag{13}
\]
The first constraints follow by writing the two atomic displacement measures as point-counting measures weighted by \(a_1\) or \(a_{-1}\) at the anchored state. In their products on the two sides of the equality, both point-counting measures have the same weights \(a_1a_{-1}\) on the common atoms and vanish elsewhere. For the second line, at each fixed ambient state, a diffuse displacement measure gives zero to the set of \(t\) for which \(\mu\) has an atom at a fixed invertible multiple \(jt\): each Radon measure has countably many atoms, and \(t\mapsto jt\) is one-to-one on the subgroup of \(m\)-torsion when \(j\) is coprime to \(m\). Apply this first to \(v_0\) and then use invariance of \(\Lambda\) for all rotated indices. No decomposition of the ambient law into conditional pointwise orbits is needed.

We now prove that (12) vanishes in all cases:

* If there are no \(a_i>0\), then all atomic densities vanish and summing (12) over the cycle telescopes. If all \(v_i\) vanish and some \(a_i=0\), then the flux on the edge out of that site is \(u_i^+\ge0\), since \(u_{i+1}^-=0\); the flux on the edge into it is \(-u_i^-\le0\). If all \(v_i=0\) and all \(a_i>0\), divide (12) by \(a_i a_{i+1}\) and sum over \(i\): (13) identifies \(u_i^+/a_{i+1}=u_i^-/a_{i-1}\), so the sum telescopes, implying \(\kappa=0\).
* For \(m=3\), two or more positive \(a_i\)'s force all \(v_i=0\), by (13), so are covered. If exactly one atom is present, the two other sites have neither a diffuse contribution (they see the atom at an invertible displacement) nor a counting contribution across their common edge. Its flux is zero.
* For \(m=4\), atoms of both parities force all \(v_i=0\), so are covered. In the remaining case rotate indices so the only possible positive masses are \(a=a_0,\ b=a_2\), with \(a+b>0\). One has \(v_1=v_3=0\), and \(u_0^\pm=u_2^\pm=0\). By (13) write \((u_1^+,u_1^-)=(b r,a r)\) and \((u_3^+,u_3^-)=(a s,b s)\) for nonnegative \(r,s\); this is valid even when exactly one of \(a,b\) is zero. The sum of the two adjacent fluxes sharing site \(0\) is \(2\kappa=a(s-r)\); the sum across site \(2\) is \(2\kappa=b(r-s)\). Since \(a+b>0\), this gives \(r=s\) and \(\kappa=0\).

This proves \(F=0\) on both short-cycle sectors.

## 6. Involutions

For \(t\ne0\) with \(t=-t\), partition its displacements in \(K\) into finite Borel bins \(D\); each such bin is equal to its negative. Use the ungated isolated singleton exchange with differences in \(D\). No distinguished orientation is needed. Ordinary Poisson Mecke then gives equality of outgoing and incoming integrals, tested with \(f\), against \(C\) on each bin weighted by
\[
                \exp[-\mu(D\cup(t+D))].
\]
The hole includes \(0,t\). The estimate (6) applies on this sector as well, since all the holes are contained in \(t+(K+K)\). Shrinking bins has limiting weight \(w_2=e^{-\mu(\{0,t\})}\); inserting a bounded Borel \(g(t)\) in the sum is permitted by restricting the bins to arbitrary displacement events first, then using finite measure uniqueness. Thus rectangle uniqueness on the same exhaustion gives \(\mathcal T_*(w_2 C)=w_2 C\) on this sector, where \(\mathcal T(\omega,t)=(\theta_t\omega,t)\) is also reversal. The weight is positive and unchanged by \(\mathcal T\), so \(C=C'\).

Finally exhaust \(G\) by symmetric compact windows, use reversal to pass from positive to negative non-involution displacements, and note that \(t=0\) is fixed pointwise by reversal. This finishes (2) on the full ambient space and completes the proof.
