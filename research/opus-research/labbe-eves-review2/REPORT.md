# Second referee report on `labbe-eves/PROOF.md`

AI-generated referee report; not peer reviewed. (Sections 1–2 were written before PROOF.md was opened.)

## 1. What the definitions mean (source: arXiv:1107.3419, EJP 19 (2014) no. 55, pp. 5–7)

Read from the arXiv PDF. Regimes, with ν(dx) = x⁻²Λ(dx) and Λ({1}) = 0:
Discrete: ν([0,1)) < ∞. Infinite with dust: ν([0,1)) = ∞, ∫xν < ∞. Infinite no dust: ∫xν = ∞ and
∫^∞ du/Ψ(u) = ∞. CDI: ∫^∞ du/Ψ(u) < ∞.
Definition 1.4 (outside CDI): there are points e_1, e_2, … with ρ_t({e_i}) / ρ_t([0,1]∖{e_1..e_{i−1}}) → 1.

Reformulation used here. Split [0,1] into A, B, C of positive length and let y = ρ(B∪C), q = ρ(B)/y. If an infinite
sequence of Eves exists, the Eves are i.i.d. uniform (they are the ξ_0(i)), so a.s. some e_k is the first one in B∪C;
since B∪C lies in the complement of e_1..e_{k−1}, q → 1{e_k ∈ B}. So: **infinite sequence ⇒ q_∞ ∈ {0,1} for every
such split**. Conversely (q_∞ ∈ {0,1} for all rational splits) forces the domination of ξ_0(i) successively, up to an
argument excluding dust and escape of mass into infinitely many types.

## 2. Own analysis, before reading the proof

**Jumps.** At rate ν(du), with κ = u/(u+(1−u)y):
- probability 1−y (parent in A): y → (1−u)y, q unchanged;
- probability yq: y → (1−u)y+u, q → q+κ(1−q);
- probability y(1−q): y → (1−u)y+u, q → q−κq.

**Martingale, bracket.** Drift of q: yq·κ(1−q) − y(1−q)·κq = 0. Bracket: d⟨q⟩ = q(1−q)·V(y)dt with
V(y) = y∫ (u/(u+(1−u)y))² ν(du) (+Λ({0})/y), comparable to y·ν(u>y) + y⁻¹∫_{u≤y}u²ν(du).
As y → 0, q(1−q) has compensator −V(y)q(1−q)dt, so ∫V(y_t)dt = ∞ forces q_∞ ∈ {0,1}. If ∫V < ∞, the number of jumps with
κ not small is finite and the logit of q converges, so q_∞ is strictly inside (0,1).

**Clock.** Put L = log(1/y), m(L) = ∫_{u>e^{−L}} uν(du). Two facts:
(a) ∫^L V dℓ ≍ m(L) (Fubini), so ∫^∞ V dℓ = ∞ iff there is no dust;
(b) L increases by log(1/(1−u)) at rate ν(du) and mean speed ≍ m(L) + ∫_{u>1/2} log(1/(1−u))ν(du) as long as u ≳ y;
the jumps u ≪ y cancel to second order, at rate O(V).

*Finite log moment.* ∫V dt ≈ ∫ V dℓ/(c+m) = log(c+m(∞)): infinite iff no dust. So there is fixation in all no-dust cases, none
in the dust case.

*Infinite log moment.* L dominates a driftless subordinator S of infinite mean, S_t/t → ∞. Choose h ↑ ∞ slowly with
S_t ≥ t h(t) eventually. For slowly decreasing V, ∫V(L_t)dt ≤ ∫V(t h(t))dt ≈ ∫V(ℓ)dℓ/h̃(ℓ), which can converge although
∫V = ∞. So a slowly varying Λ-density near 0 with ∫V = ∞ gives a no-dust Λ without fixation. For Λ-density 1/log(1/u):
V ≍ 1/L; stable(1/2)-type big jumps give L_t ≳ t^{2−ε}, ∫dt/L_t < ∞. With finite log moment L_t ≍ t log t
and ∫dt/(t log t) = ∞.

*A point to watch in statement (2).* The jump part near u = 1 is delicate when Λ is irregular near 0: V may grow by a factor e per
unit of L, so a pointwise generator bound with log(c+m) would need ∫(1−u)⁻¹dν, not the logarithmic moment. An
averaging (renewal) argument or a modified test function is needed.

**Threshold obtained independently**: dust ⇒ never; no dust + finite log moment ⇒ always; no dust + infinite log moment ⇒ depends on
Λ near 0, and for every such ν₁ some Λ fails. This agrees with the three claims.

---
(From here on written after reading PROOF.md. Its last section, "Remarks added after the review", summarises the first referee's
conclusions, so I saw that summary at the same time as the proof. The first referee's folder itself was opened only after section 7.)

## 3. Verdicts

| Statement | Verdict |
|---|---|
| Theorem 1 (dust, second assertion of Conj. 1.12) | **Correct** |
| Theorem 2 (no dust + log moment ⇒ Eves) | **Correct** |
| Theorem 3 (Conj. 1.10 false as stated) | **Correct** |

I re-derived each displayed formula by hand and found no gap. The thresholds match section 2. Points tested hardest:

**Common part.** The h-transform rates [1−(1−u)y] and (1−u)y in (1) are my rates of section 2 tilted by a_t; the bracket kernel becomes
y∫(1−u)r²ν. (4) holds with the constants stated. Lemma 1 is a complete proof: it treats the case where the second, third, … Eve
lies in A, which a naive argument would miss. Lemma 2 starts with outside mass δ → 0; the probability of an infinite sequence
does not depend on δ, so the bound P ≤ δ+o(1) yields **exactly 0**. This settles "positive probability → almost surely" with no
zero-one law. Lemma 3: k(y) = (1−y)y^θ is concave; the births from V cost ν(V)θ·y log(1/y), and c₀(θ) ≥ θην(V), so y₁
depends on η only and not on θ.

**Theorem 3, example Λ(du) = du/max(1, log(1/u)).**
- *Regime.* ∫uν ≥ ∫ds/s = ∞; Λ-density ≤ 1 gives Ψ(q) = O(q log q), so ∫dq/Ψ = ∞. This is "Infinite no dust" as the source
  defines it (Λ({1}) = 0 holds; ν₁ is finite, so Λ is finite).
- *Small jumps.* Ḡ includes the whole of ν, small jumps too: with s = log(1/y) their share is ≲ 1/s. The occupation bound
  U(s) ≤ Cs/m(s) (Lemma 3, V = (1/2,1), θ = 1/s) uses only that jumps outside V contribute ≤ 0 to 𝒜y^θ (Jensen), so small jumps
  cannot slow the descent in this sense. Then E∫Ḡ ≲ ∫σ⁻²·σ/m(σ)dσ = ∫σ^{−3/2}dσ < ∞. So they are summable.
- *Upward jumps of y* are covered by the supermartingale (6) and by stopping at τ.
- *Trivial remark:* in the continuous mixture σ runs from 1 while (8) is stated for s ≥ 2; monotonicity U(σ) ≤ U(2) covers [1,2].

**Theorem 2.** The difficulty I flagged in section 2 (V growing by e per unit of L) is real, and the text handles it: the
uncontrolled gain J_N from marks u > 1/2 is cancelled by the corrector KΨ_N. Checked: the first-order terms for u ≤ y sum to exactly
u²; |g''| ≤ 4g' for both functions; ∫_{y<u≤1/2}uν ≥ Ĩ−Ḡ−β; Ψ_N'(Ĩ−β) ≥ J_N/2 once Ĩ ≥ 2β+1; K = 2/c₁ and C₂ independent of N;
(9) by Fubini and domination by the integrable μ̄. In 4.4 the births with u > y are removed by stopping just before the first one, and
the final inequality P·F_N(∞) ≤ KΨ_N(∞)+F(s_T)+C₂n has the right signs. In 4.1 the sum rule Σq^x_∞ = 1 excludes escape of mass to
infinitely many atoms (the point left open in my section 1).
`check_lacunary.py` (floating point) tests (10) for a very irregular Λ (atoms at log(1/u) = 10·3^k; ν₁ with finite log moment but no
moment of order > 1): sup 𝒜'Φ_N/Ḡ stays ≤ 0.80 for N = 20 … 8000.

**Theorem 1.** Sojourn times in dyadic bands are bounded uniformly in y₀; dominated convergence against the finite measure uν(du).
Covers Discrete and both dust cases, with no use of ∫x log(1/x)ν.

**Wording.** "A logarithmic moment condition near u = 1 that cannot be weakened" should read "that cannot be weakened among
conditions on ν|(1/2,1) alone"; it is not necessary for an individual Λ (the text says so later). Cosmetic. The first assertion of
Conj. 1.12 is not claimed, so 1.12 is not fully settled.

## 4. Simulation (`sim.py`, evidence only)

Own (s,q) dynamics, 3000 paths, q₀ = 1/2, start log(1/y) = 10, Λ-density 1/max(1,log(1/u)) on (0,1/2], ν₁ of mass 1 with tail x^{−a}.
Approximations: jumps u < 0.02y dropped, deaths replaced by their mean drift, births from ν₁ ignored (rate ≤ y).

| log(1/y) reaches | E4q(1−q), a = 1/2 (infinite log moment) | a = 2 (finite) | heuristic (2.3+log 10)/(2.3+log L), a = 2 |
|---|---|---|---|
| 1e2 | 0.828 | 0.643 | 0.667 |
| 1e8 | 0.779 | 0.200 | 0.222 |
| 1e24 | 0.779 | 0.064 | 0.080 |
| 1e40 | 0.779 | 0.031 | 0.049 |

Plateau in the first case, slow logarithmic decay to 0 in the second, as predicted. Runtime 1 min.

## 5. No contradiction with known theorems

- Labbé Thm 1.6 is for CDI, Thm 1.11 for dust, Prop. 1.9 for Λ(du) = du (finite log moment). None covers the counterexample; his text
  says that other Λ in this regime are open.
- Beta(2−α,α): ν ∝ u^{−1−α}(1−u)^{α−1}, so ∫log(1/(1−u))ν < ∞ near 1 for every α ∈ (0,2): the CSBP correspondence of Birkner et al.
  never reaches the infinite-moment case. The only Beta case in this regime is α = 1.
- Duquesne–Labbé, Theorem 2 (read): a CSBP on {Z → 0, not absorbed} has an Eve if Ψ has infinite variation, and none if it has finite
  variation. No condition on large jumps appears. This does not conflict: near the first Eve, y behaves like a CSBP *with multiplicative
  catastrophes* y → (1−u)y common to all types, and these catastrophes cause the failure. With their log moment finite the CSBP
  dichotomy (infinite variation = no dust) is recovered, as in Theorems 1–2.
- They also remark that the recursive sequence of Eves "is no longer true" for generalised Fleming–Viot processes, citing Labbé.

## 6. Literature (25 December 2026)

No resolution of Conjecture 1.10 or of the second assertion of 1.12 was found.
- arXiv API ("Fleming-Viot" + "Eves"; "Eve property"): only Labbé's two papers and Duquesne–Labbé.
- OpenAlex: 22 citing works listed (its record says 24 citations). All titles read. Full texts of arXiv:2512.17418, 2503.01320, 2308.09218 searched for
  "Eve"/"Labbé": bibliography entries only. arXiv:1801.00683 (Achaz–Lambert–Schertzer) restates Conjecture 1.8 (CDI) only.
- Web search, three queries (one restricted to hexagonmath.org and zenodo.org): nothing relevant.
- zbMATH Open API ("Fleming-Viot Eves"): only Labbé's paper.
- Not reached: Semantic Scholar (HTTP 429 twice); Crossref (empty reply twice); MathSciNet and Google Scholar not tried; the French
  theses among the citing works were not opened. The search is therefore not exhaustive.

## 7. Not checked

- Quoted as known, not re-proved: conditional i.i.d. property of the lookdown process, coalescent duality, the ∫dq/Ψ criterion,
  Labbé's Proposition 1.3 (pure atomicity in the no-dust regime).
- The published EJP version was not compared with the arXiv PDF (v4) that I read.
- The simulations and `check_lacunary.py` are floating point with approximations, not proofs.
- The repository's two earlier drafts cited in the text's section 6 were not read.

---
## 8. Comparison with the first referee's report (opened after sections 1–7 were written)

- **Verdicts agree**: all three statements correct, no gap, no repair. The same wording point ("cannot be weakened") was found; I had
  already seen it in the appended remarks of PROOF.md, so it is not an independent confirmation.
- **What this report adds**: the threshold derived from the jump dynamics before reading the proof; the identification of the irregular-Λ
  difficulty in Theorem 2, with a lacunary stress test of (10) (the first referee tested Λ(du) = du); simulation to log(1/y) = 1e40 against a
  quantitative prediction; the check of Duquesne–Labbé's Theorem 2 and of the Beta/CSBP correspondence.
- **What the first report adds**: explicit c₁ = (1−2⁻⁴)/(8 log 2); a numerical test of Lemma 3 as θ → 0; a second infinite-moment
  simulation; the check of arXiv v3. Its example that the log moment is not necessary (Λ(du) = du near 0, any ν₁) is right:
  Ḡ ≥ 1 for y ≤ 1/2.
- **Simulations are consistent**: plateau 0.71 (start log(1/y) = 5) there, 0.78 (start 10) here; a later start leaves less variation.
- No disagreement on any point. Both referees and the author are AI; human checking is still needed.

Scripts: `sim.py` (about 1 min), `check_lacunary.py` (seconds); numpy, one thread.
