# Split Kronecker squares: import and replay manifest

All source paths are relative to the campaign root at commit `3354ebe13de0c252aa5e91e571d1fe92b492ba41`. The transitive local-link closure of the complete proof follows. Keep all basenames together in a single directory so that the original relative links continue to resolve. No other branch needs importing; the older partial HSTZ and refined Saxl prototypes are superseded by this proof and are not dependencies.

- `algebra/kronecker-hstz-flexible-reserves.md`
- `algebra/kronecker-hstz-index10.js`
- `algebra/kronecker-hstz-index10.md`
- `algebra/kronecker-hstz-small-boundaries.md`
- `algebra/kronecker-projected-semigroup.md`
- `algebra/kronecker-refined-all-verifier.js`
- `algebra/kronecker-refined-all.md`
- `algebra/kronecker-refined-hstz-complete.md`
- `algebra/kronecker-refined-hstz-finite-fast.md`
- `algebra/kronecker-refined-hstz-finite-verifier.md`
- `algebra/kronecker-refined-hstz-finite.md`
- `algebra/kronecker-refined-hstz-index-12.js`
- `algebra/kronecker-refined-hstz-index-12.md`
- `algebra/kronecker-refined-hstz-indices-11-14.js`
- `algebra/kronecker-refined-hstz-indices-11-14.md`
- `algebra/kronecker-refined-hstz-intermediate-16.md`
- `algebra/kronecker-refined-hstz-large-explicit.md`
- `algebra/kronecker-refined-hstz-verify-fast.js`
- `algebra/kronecker-refined-hstz-verify.js`

The linked markdown manuscripts supply the mathematical justification, and the JS programs supply exact finite enumerations. In particular the finite fast and plain implementations are both included, even though only one full replay is necessary.

## Replay instructions

From the directory containing the imported linked manuscripts and JS verifier files, with Node.js ES2022 or newer:

```bash
node kronecker-refined-all-verifier.js
node kronecker-hstz-index10.js
node kronecker-refined-hstz-indices-11-14.js
node kronecker-refined-hstz-index-12.js
```

Four separate verifier blocks in the Markdown files also need replay. The following extracts their fenced scripts into the same working directory without modifying the manuscripts.

```bash
python3 - <<'PYTHON'
import re
from pathlib import Path
files = ["kronecker-hstz-small-boundaries.md",
         "kronecker-refined-hstz-intermediate-16.md",
         "kronecker-refined-hstz-large-explicit.md"]
for name in files:
    blocks = re.findall(r"```javascript\n(.*?)\n```", Path(name).read_text(), re.S)
    print(name, len(blocks))
    for k, block in enumerate(blocks):
        Path(f"{name}.{k}.js").write_text(block + "\n")
PYTHON
node kronecker-hstz-small-boundaries.md.0.js
node kronecker-hstz-small-boundaries.md.1.js
node kronecker-refined-hstz-intermediate-16.md.0.js
node kronecker-refined-hstz-large-explicit.md.0.js
```

For the exact finite degrees 10…64, execute the attached `finite-fixed.sh` (created from the table in `kronecker-refined-hstz-finite.md`, using the actual published self-conjugate witness at each degree) from this same directory:

```bash
bash replay/finite-fixed.sh > finite-fixed.log
```

Equivalent alternative: `node kronecker-refined-hstz-verify.js` runs the slow standalone witness search. The fast verifier with explicit witnesses avoids searching and shares the same exact recurrence. The degree-64 successful result uses the second prime because the first prime's modular zero for one target is inconclusive, not a failed multiplicity. Finite upper-tail degrees and full index-11/12/14 searches are computationally substantial; allow minutes per highest degree and several minutes for full index searches, depending on CPU. The fast run requests 4096 MiB max Node heap. There are no external packages. The ordinary OpenAI/Slonim references are external primary sources and need not be vendored.

## Exact independent replay results

- Staircase verifier: all m=1…9 and critical-hook checks through m=27 passed.
- Index 10: 52 regimes, 5,537,081 nodes, 989,341 allocation prunes, 1,516,192 band prunes, 245,808 complete-profile checks.
- Indices 11 and 14: 234,379,979 nodes; PASS.
- Index 12: 323,607,600 nodes; PASS.
- Boundary narrow block: 61 configurations, 4,808 checks; PASS.
- Boundary width block: 244 configurations, 4,189,755 histograms; PASS.
- Intermediate indices: 23,234 narrow, 5,054 ordinary, 25,872 mandatory, 279 excluded; PASS.
- Uniform m=22…100 arithmetic: 871,018 ordinary and 950,266 extra checks; PASS.
- Extra independent Python direct cyclic-pair calculation reproduces all six m=3 double-target projector values.
- Extra independent direct Young-diagram shape-difference oracle agrees with the beta-set Murnaghan–Nakayama output for n=10…16.

The extra independent cyclic/character diagnostics are helpful secondary checks, not mathematical dependencies. Their source and replay outputs can be kept for transparency. Proof correctness still relies on the analytic reduction in the atlas; the arithmetic checks cannot replace it.

- Complete fixed-witness verification: all degrees 10…64 PASS, 12,308,042 target partitions in successful passes across the 55 sizes. Total observed elapsed running time 1012.5 seconds, summing sequential n10…63 and separate n64; n64 363.6 seconds. Runtime depends on hardware. The successful degree 64 prime is 67108837 (the prior 67108859 had exactly one inconclusive modular zero; no actual omission). Node v24.24.0.

### Supplemental replay artifacts

Copy the files in the accompanying `replay/` directory beside the source atlas (or use correct relative links). The log finite-fixed.log is the complete combined 55-degree record; finite64.log separately reproduces the final degree. The other *.log files preserve each exact run described above. Run replay/independent-small.js with the original plain verifier in the same directory; run replay/small-cyclic.py with Python 3 for the independent rank-three calculation. These two extra diagnostic scripts are not dependencies.
