# Strict majority in union-closed families of nonempty sets at height at most seven

**Yang Chen** (sole human author)

**alphaXiv:** [2612.union-closed-families-height-seven](https://www.alphaxiv.org/abs/2612.union-closed-families-height-seven)

**Theorem.** Let $G$ be a nonempty finite family of distinct nonempty sets,
closed under binary union. If every strictly increasing inclusion chain
in $G$ has at most **seven members**, then some element occurs in
**strictly more than half** of the members of $G$.

The Lean proof allows an arbitrary ambient type and infinite individual
sets. It places no numerical bound on the size of the family. This is
a bounded-height result, not the unrestricted union-closed sets conjecture.

**Start here:** [formal statement and final proof](FranklHeightSeven.lean)
· [verification instructions](#verify-from-the-repository-root)
· [proof map](#proof-map)
· [related work and attribution](#related-work-and-attribution)

**Paper:** [preprint PDF](paper/Frankl-Seven-Preprint.pdf) and
[LaTeX source](paper/FranklSeven.tex). To rebuild the PDF, run
`pdflatex -halt-on-error FranklSeven.tex` twice from `paper/` using a
LaTeX installation with the packages named in the source. To independently
reproduce the seven-coordinate local calculation, run
`python3 -I paper/checks/verify-seven.py` from this repository root. The
Python check is not an input to the Lean build.

## What Lean checks

The theorem `FranklHeightSeven.predicate_majority` spells out the chain
condition and conclusion using lists and predicates, without requiring
any project-specific definition in its type. For `G : List (α → Prop)`
with no repeated members, the conclusion is

```lean
∃ x, G.length < 2 * G.countP (fun A => decide (A x))
```

The shorter `FranklHeightSeven.strict_majority` uses the equivalent named
definitions [`NoEight`](src/H7ReducedRows.lean) and
[`occ`](src/H7Profiles.lean). The intermediate
`FranklHeightSeven.impossible_model` discharges the reduced-model
obligation. Neither final theorem assumes a reduced model, restrictions
on pairs, a finite ground set, or that the maximum height is attained.

**Height convention.** Seven members means at most six strict inclusions;
the excluded chain has eight members. The empty set is not a member here.
As an elementary consequence, if a family contains the empty set and at
least one nonempty member, and its nonempty part has height at most
seven, delete the empty set first. The witness has frequency strictly
greater than $(|G|-1)/2$, hence at least $|G|/2$ in the original family.
This last observation is not a claim of strict majority with the empty
set included, nor an additional theorem in the source list below.

## Verify from the repository root

Use Python 3.10+ and **Lean 4.36.0**, release commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. There is no Lake project
to configure. The only imports outside this repository are bundled
`Init` and `Std`. The proof does not require Mathlib, a solver, or
precompiled project objects.

On Linux, with the official distribution already installed, run this
from the directory containing `FranklHeightSeven.lean`:

```bash
set -e
sha256sum --check --strict verification/inputs.sha256
sha256sum --check --strict verification/logs.sha256
sha256sum --check --strict --quiet source.sha256
export LEAN=/absolute/path/to/lean-4.36.0-linux/bin/lean
JOBS=2 python3 -I -u replay.py
```

Replace the example path with the actual Lean executable. With
[elan](https://github.com/leanprover/elan) and the pinned toolchain
installed, use `export LEAN="$(elan which lean)"` **in the repository
root** instead. This resolves the executable before the build moves
into a new temporary directory. Set `JOBS=1` for lower peak memory.
The build can run offline once the compiler is installed.

For Linux x86-64 the official [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
publishes `lean-4.36.0-linux.tar.zst` with SHA-256
`2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`.
The [Linux workflow](.github/workflows/lean.yml) shows the exact download,
checksum and extraction commands. It is configured for branch pushes
and manual dispatch, with read-only repository access. It does not
publish artifacts or require repository secrets.

**Success means exit status 0** and this final line:

```text
CLEAN REPLAY EXIT 0 (136 modules; 546 axiom reports; final statements verified)
```

The [replay script](replay.py) verifies source hashes, direct imports and
reachability against [the manifest](manifest.json). It copies the checked
sources to a fresh directory, sets `LEAN_PATH` to that directory only,
and rebuilds every module with `-j1 -DwarningAsError=true`. It checks the
printed axiom dependencies against the standard allowlist. All three
final declarations must report exactly `propext`, `Classical.choice`
and `Quot.sound`. No missing proof, new project axiom or native decision
oracle is needed. The small local trace certificates use
`decide +kernel`, not a bound on the size of the original family.

Two clean local builds of the same graph are included as complete,
unaltered logs: [primary run](verification/replay.log) and
[separate reviewer run](verification/replay-red.log). The second run
used a separate empty build directory, the same verification script,
and two workers instead of four. This is a separate execution, not a
second proof or an independent implementation of Lean. Each run checked
136 modules and 546 axiom reports. [Log checksums](verification/logs.sha256)
identify these files, not authorship or priority. A new run will differ
in timing and potentially in the order of independent modules. These
local logs are not hosted CI attestations or a substitute for replay.

## Proof map

The root file joins four overlapping dependency graphs. The
[manifest](manifest.json) records all 136 distinct modules, including the
root. The `origin` fields are historical revision labels, not import paths.
Only the files named in `file` are needed.

1. [Reduction](src/H7SourceIsolated.lean). Finite incidence profiles
   represent all relevant points, even on an infinite ground set.
   A minimal counterexample produces an intersection-closed family
   of omission rows: every point is omitted from at least half of the
   original sets. The argument bounds depth, rules out a
   [depth-four pair](src/H7RankFourFinal.lean), and obtains
   [all singleton rows](src/H7LeafFinal.lean).
2. [Final counting argument](src/H7ThreeIsolated.lean). Select points
   subject to a capacity on depth-two lines. Account for points present
   in every lower cover of a row and derive a contradiction from the
   resulting balances, using the two geometric bounds below.
3. [Triangle exclusion](src/H7TriangleFinal.lean). Exclude a depth-four
   row generated by three labels whose three pairs all have depth three.
4. [Core bound](src/H7SixFinal.lean). A depth-three core has at most
   five selected labels for each selection used in the argument.

## Related work and attribution

The proof builds on earlier bounded-height ideas. The
[Long Mathematics height-seven draft, Theorem 1](https://github.com/long-mathematics/frankl-union-closed-sets/blob/859454f3f78be79249846739fccb0b7d6b1624b6/research/height/frankl-height-seven.tex#L35-L43)
assumes an exceptional-pair graph of maximum degree at most three.
On the reduced ground $U$, a pair is exceptional if its complement
in $U$ is absent from the family. That graph degree is **not** the
depth of a pair closure. The project's
[other seven-level arguments](https://github.com/long-mathematics/frankl-union-closed-sets/blob/9e1a276f876c5bf62be0746a54cedaa12193889a/research/height/README.md)
include additional line hypotheses. No such degree or line hypothesis
is an input to the two final statements here.

Complementary closures, preimage transfers and core counting have
precedents in that work. The forcing-star approach also appears in
[Aafi Khan Malek's six-level analysis, Lemma 1](https://hexagonmath.org/pdf/2612.00751v1).
The generic [generator lemma file](src/AcceptanceGenerators.lean) is
reused from the earlier height-six development. All structural lemmas
needed here are proved in the listed Lean sources; no height-six
conclusion is taken as an axiom.

AI systems contributed substantially to the mathematical derivation,
Lean implementation, and internal review. The local rebuilds are
machine checks of the stated theorem, not external human peer review.
No claim of priority is made.


## Contributions and use of AI

Yang Chen initiated and scoped the project, selected research directions
across multiple rounds, organized the parallel work and cross-checks, set
verification criteria, and maintained the research records and versions.
OpenAI language-model agents developed the mathematical arguments,
implemented the Lean formalization and local verification code, performed
internal cross-checks, and drafted the manuscript. Yang Chen does not claim
to have derived the proof or independently reviewed it in full. The internal
checks are not independent human peer review. No claim of priority is made
for these ideas or for the result.
