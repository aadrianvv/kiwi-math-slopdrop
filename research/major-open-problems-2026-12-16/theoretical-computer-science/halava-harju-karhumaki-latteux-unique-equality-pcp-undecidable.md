# Both unique-equality-continuation questions for Post correspondence are undecidable

Given two word morphisms \(h,g:A^*\to B^*\), write \(v\bowtie w\) when either word is a prefix of the other. The unique equality continuation condition is
\[
 \tag{UC3}
 \forall u\in A^*\ \forall a\ne b\in A,\quad
 [h(ua)\bowtie g(ua)\ \&\ h(ub)\bowtie g(ub)]\ \Longrightarrow\ h(u)=g(u).
\]
We prove:

1. PCP is undecidable even under the stronger promise that **every** \(u\in A^*\), including equality prefixes and the empty word, has at most one next letter preserving comparability.
2. Testing whether a given PCP instance satisfies UC3 is co-recursively enumerable complete.
3. Infinite PCP is also undecidable under the stronger promise in part 1.

In all three assertions both morphisms can be nonerasing, \(h\) can have prefix-code images, and the output alphabet \(B\) can be binary. In part 2 the reduction keeps the finite PCP unsolvable regardless of the simulated computation. A fixed universal simulated machine also yields families with a fixed finite number of tiles, though no small-size optimum is claimed.

Parts 1 and 2 answer the two questions posed in the final paragraph of [Halava–Harju–Karhumäki–Latteux, *Extension of the decidability of the marked PCP to instances with unique blocks*, TCS 380 (2007), 355–362](https://doi.org/10.1016/j.tcs.2007.03.024), [author copy p.12](https://users.utu.fi/harju/articles/HHKL_unique.pdf#page=12), recorded as WORDS 2005 Questions 3.5.05.1–2 in [Néraud's list, p.24](https://eatcs.org/beatcs/index.php/beatcs/article/download/540/533#page=24). Their decidability results for unique blocks (UC1) and the asynchronous continuation property (UC2, with two independent prefixes) do not imply decidability under the strictly differently formulated UC3. [Halava–Hirvensalo–de Wolf (2001)](https://homepages.cwi.nl/~rdewolf/publ/other/pcp.pdf) established decidability when both morphisms are marked and undecidability of 2-marked PCP, neither of which gives the synchronized continuation promise here. [Ruohonen (1985)](https://www.researchgate.net/publication/266167022_Reversible_machines_and_Post%27s_correspondence_problem_for_biprefix_morphisms) proved finite and infinite PCP undecidable for biprefix, even totally synchronized, morphisms. Prefix-code properties concern comparisons between codewords within an individual morphism; the additional property here controls next-letter comparisons between two morphisms along the same domain prefix. Targeted searches did not locate a prior treatment establishing the two exact UC3 claims.

## 1. Deterministic queue computations

Use a deterministic finite-control queue machine whose normal operation pops the first ordinary data symbol \(a\), then appends a fixed finite word \(v\) and changes state according to the old state and \(a\). Such machines can simulate a deterministic Turing machine, with the initial queue supplied as data and a designated accepting control state. Here is a direct simulation to make the exact model explicit. Represent a finite tape window by \(L c_1\cdots c_m R\) with boundary markers and with exactly one cell decorated by the state and the head marker. The tape outside the window is blank. One Turing step replaces each cell by a deterministic function of its old symbol and its two neighbors, recording the write at the old head and the new head at the appropriate adjacent cell (or the same cell for a stay). A left-to-right queue pass pops \(L\) and appends \(L\); upon reading \(c_1\), it writes the updated extra left blank cell using two virtual blanks. Upon reading subsequent cells, it uses the last two old cells in finite control to append the update of the preceding cell. Upon reading \(R\), it appends the last cell's update, the extra right blank cell's update, and then \(R\). Thus each complete pass makes exactly one Turing update, with a blank margin available on each side of the old window. The local update is evaluated on virtual blank neighbors at the two edges; the new head can enter an added margin. Seeing a halting decoration enters acceptance, with the queue's remaining contents immaterial. A nonhalting computation has infinitely many queue steps, since each tape pass is finite and well defined. This uses only a finite set of controls, pop-one transitions, and words of bounded length appended per transition.

Add a new permanent sentinel \(\$\), exactly once in the initial queue and never produced by ordinary transitions. During the simulation, any state facing \(\$\) just pops and reappends it without changing that state, which has no effect on the simulated queue after forgetting \(\$\). On entering acceptance, change to a seek state, which pops and reappends ordinary data until it sees \(\$\). Pop and reappend \(\$\), and switch to an erase state. Now \(\$\) is at the end of the logical queue, so the erase state pops and discards each ordinary data symbol until the queue consists only of \(\$\). We call this a terminal configuration and leave its treatment to the reductions. At every earlier point there is exactly one sentinel. The terminal configuration is reached if and only if the Turing machine halts.

## 2. Realization by PCP tiles, with unique compatible next step

Emulate a nonempty strictly longer \(g\)-image by the overhang \(r\) defined by \(g(u)=h(u)r\). If the next tile is \((H,G)\), the new comparison is between \(H\) and \(rG\). When \(H\) is a prefix of \(r\), this consumes \(H\) from the front and appends \(G\) at the back. We use this elementary identity with no access to future tiles.

Every data symbol, including \(\$\), has two colors \(a^0,a^1\), and each queue-control state has two colors \(q^0,q^1\). State symbols and data symbols are disjoint. Choose fresh symbols \(S,E\) outside both collections. Use these tiles (each tile is one domain letter):

* **Start:** \((S,Sq_0^0 W^0)\), where \(W\) is the initial logical data queue, including its single sentinel, and the superscript \(0\) on a word colors all letters zero.
* **Rotate data:** \((a^i,a^{1-i})\) for each colored data symbol.
* **Queue transition:** for a logical transition reading \(a\) in state \(q\), emitting \(v\) and changing to \(q'\), use \((q^i a^j,v^0 q'^{\,1-i})\) for each color pair. Include the seek/erase and sentinel-preserving transitions described above, but no normal tile for the terminal erase-state/sentinel pair.

All these tiles are nonerasing. At any equality, the start tile is the only one with comparable outputs: data rotations change color, and the queue-transition bottom either starts with a data symbol or starts with the opposite state color (even if \(q'=q\)). The fresh symbols ensure the same assertion for the terminal modifications below.

Immediately after start, \(r\) is the colored initial queue with the state at its head. A queue-transition tile pops that state and its first data symbol, then appends the production and the new state to the *end* of the physical overhang. Rotate every data symbol in front of the new state to the back using data-rotation tiles. This preserves their order and ignores their changed colors. The new state is now at the head, followed by precisely the old remaining data and then the new production, as in the logical queue transition. At each intermediate point \(r\) contains one state marker and one sentinel. In particular, when the overhang begins with a state marker, at least two characters are available.

This verifies uniqueness at all reachable nonempty overhangs. If \(r\) begins with data, its first symbol determines the sole tile that can agree; if it begins with a state, its first two symbols determine the sole nonterminal tile that could agree. These are the necessary matching letters, regardless of what their tile bottoms say, because they are already present in \(r\). An enabled normal tile's top is a prefix of \(r\), and its bottom is nonempty, so the orientation \(g(u)=h(u)r\), \(r\ne\varnothing\), persists. When the simulation stops at the terminal pair, the head is \(q_{\rm erase}^{i}\$_j\) (where \(\$_j\) denotes the colored sentinel), with no remaining data: the seek stage made the sentinel the last logical symbol, and the erase stage deleted all ordinary symbols. This proves the invariants up to the terminal modification. No incomparable prefix can later become comparable, so these invariants and equality-start also cover all words relevant to UC3, not just an assumed chosen solution.

## 3. The two undecidability reductions and the infinite variant

**Finite PCP under the promise.** At the terminal pair \(q_{\rm erase}^i\$_j\), install the tile
\[
 (q_{\rm erase}^i\$_jE,\ E)
\]
for each pair of colors. This tile is not viable at an equality. Exactly at the terminal pair, \(rG=q_{\rm erase}^i\$_jE=H\), so it returns to equality. There is no other tile with that initial state/sentinel pair. Thus at every prefix there is at most one compatible next letter, even at an equality. The only way from the empty word to a nonempty equality is to start the simulation and reach its terminal configuration, so the PCP solution exists if and only if the simulated machine halts.

**Testing UC3.** Replace each terminal tile instead by the two distinct tiles
\[
 (q_{\rm erase}^i\$_jE_0,\ E_0 F_0),\qquad
 (q_{\rm erase}^i\$_jE_1,\ E_1 F_1),
\]
where the four symbols are new, with no further tile starting in \(F_0\) or \(F_1\) on top. At the nonempty terminal overhang both tiles are viable and leave \(F_0\) and \(F_1\) respectively. They are not viable at an equality. They cause no earlier branch by the first-two-symbol check, and the terminal state/sentinel prefix occurs on the compatible path exactly when the simulated machine halts. Hence failure of UC3 is equivalent to halting. Non-UC3 is recursively enumerable directly by enumerating finite \(u\) and checking pairs of different next tiles, so UC3 is co-recursively enumerable complete. The domain never returns to an equality after start in this modification; thus all its finite PCP instances are negative.

**Infinite PCP under the promise.** Omit all tiles for the terminal pair. The simulation reaches a dead end if and only if the machine halts, and otherwise gives an infinite compatible path. For nonerasing morphisms an infinite path with all finite-prefix images comparable gives equal infinite outputs, since both lengths grow without bound. As the compatible path is unique, infinite PCP on this promised family is equivalent to nonhalting. In general nonexistence of an infinite solution is recursively enumerable by finite-branching tree search on comparable prefixes.

In each construction the top images are pairwise distinct and prefix-free: different first symbols are disjoint, state tops with the same first symbol use different second data symbols except for the terminal two-tile variant, whose third symbols distinguish them and do not extend the top of any ordinary state/sentinel tile. Finally replace every output symbol by a distinct binary block of a common length. Prefix comparability of concatenated whole blocks is preserved in both directions, as are equality and nonerasingness, so this gives binary output instances with the same properties.
