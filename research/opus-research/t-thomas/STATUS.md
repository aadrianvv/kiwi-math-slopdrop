# Territory t-thomas: survey and dead ends

*AI-generated research draft, not peer reviewed (25 December 2026).*

**Result.** Four questions of P. J. Cameron (arXiv:2602.22181, Questions 2.3, 10.2, 10.3; arXiv:2512.05684, §5(b) "Is it simple?") answered in [`../cameron-rigid/PROOF.md`](../cameron-rigid/PROOF.md). Nothing new on Thomas's conjecture itself.

## Shortlist

| Candidate | Outcome |
|---|---|
| Structures interpretable in betweenness, circular order, separation on ℚ | Already covered by `../thomas-order/` (all are interpretable in (ℚ;<)) |
| Finitely homogeneous NIP structures of finite rank; D-relations | No idea found that replaces the rank-one classification |
| Counterexample to Thomas from the two-trees structure of Bodirsky–Hubička–Konečný (arXiv:2612.28215), through infinite length of $F_p[M^k]$ (Evans, arXiv:2603.29606, Q1.2 and Remark 1.3) | Heuristic only: the submodules of $F_p[X\times Y]$ that I could write down form a finite list; already the degree-2 iterated sum $\sum_{i<j}x_iy_ix_jy_j$ generates everything. No counterexample, and no proof of finite length |
| Macpherson–Neumann Q7.7 / Bodirsky–Macpherson Q5.9: is every closed proper subgroup of Sym(ℕ) contained in a maximal closed one? | Needs a primitive group with a chain of closed overgroups and no maximal one; no construction |
| Bodirsky–Hubička–Konečný, questions on arity 3 and on amenable expansions | No concrete idea |
| Cameron Q10.1 (bound for $\lvert B\rvert$ in terms of the number $n$ of 2-element structures) | Circle-type examples suggest that a bound must grow with $n$; boundedness for fixed $n$ not decided |
| Cameron Q2.3, Q10.2, Q10.3 and §5(b) of arXiv:2512.05684 | Done, see above |

## Open after this work

- Amenability-type properties and reducts of the group in arXiv:2512.05684 §5(b), and of the structure $M$ of `../cameron-rigid/`.
- Whether a rigid class without a total order reduct can have a limit with a SWIR over ∅ in a finite language. (In a countable language with one relation of each arity, "a chosen point in every finite subset" seems to work; not written up.)

---

## Second round (25 December 2026, stopped early when the campaign was wound down)

No new theorem. State of the leads:

**1. The generic $H_4$-free 3-hypertournament $W$** (Bernert–Sullivan–Winkel–Yang, [arXiv:2603.27890](https://arxiv.org/abs/2603.27890), Question 8.3: "Does the generic $H_4$-free 3-hypertournament W have a finite-language Fraïssé expansion with a SWIR? Is Aut(W) simple?"). *Unfinished; both questions left open here.* One web search found no answer; Sullivan, [arXiv:2611.07292](https://arxiv.org/abs/2611.07292) (5 Nov 2026), still asks the general form, whether every ω-categorical Fraïssé structure has an ω-categorical expansion with a SWIR. Konečný, [arXiv:2611.20784](https://arxiv.org/abs/2611.20784), shows that freely ordered $H_4$-free 3-hypertournaments are Ramsey.

Notation: $s(x,y,z)=\pm1$ is the alternating orientation, $A$ the base, $b,c$ new points, $o$ a named point.
 - *Tried:* name $o$; put $s(o,b,c)=+$ and $s(a,b,c)=F(s(o,a,b),s(o,a,c))$ for all other $a$. By a hand calculation, consistency when $a$ is itself on the $b$ side or the $c$ side forces $F(-,+)=\varepsilon$, $F(-,-)=F(+,+)=-\varepsilon$; $F(+,-)=\varphi$ is free.
 - *Failed, narrowly:* a small enumeration (scratch script, not kept in the repository) of all 4-point conditions gives $H_4$-free amalgams for none of the four choices. For $\varepsilon=-1,\varphi=+1$ the only failures are 4 of the 98 types with two base points $a,a'\ne o$; all other position patterns are fine. In each of these 4 cases other values of $s(a,b,c),s(a',b,c)$ do avoid $H_4$.
 - *Why adding only free binary relations should not help (heuristic, not written as a proof):* $\{a,a',b,c\}$ is $H_4$ iff $s(a,a',b)=s(a,b,c)=-s(a,a',c)=-s(a',b,c)$. If the signs on $aa'b$, $aa'c$ are unconstrained, a rule that depends only on the pairs $ab$, $ac$ must be constant in $a$, and this contradicts $s(b',b,c)=-s(b,b',c)$.
 - *Most promising next step:* a SAT search for a local rule $F$ over two named points, possibly with an extra generic tournament. It was not run. If a rule exists, one would then have to check the SWIR axioms and try the stabiliser method of arXiv:2603.27890 for simplicity.

**2. Cameron, arXiv:2602.22181, Questions 10.1 and 10.4**: looked at again, no new idea.

**3. Other lists read, no idea found:** Bodirsky–Macpherson [arXiv:1310.6393](https://arxiv.org/abs/1310.6393), Questions 5.8–5.10; Agarwal [arXiv:1411.4820](https://arxiv.org/abs/1411.4820), §6; Bodirsky–Bodor–Marimon [arXiv:2512.21278](https://arxiv.org/abs/2512.21278), Conjectures 4.45, 4.47, 5.5 (only these statements and their surroundings were read). Macpherson's survey was not reached.

**`../cameron-rigid/`** is with a referee; nothing above uses its lemmas.
