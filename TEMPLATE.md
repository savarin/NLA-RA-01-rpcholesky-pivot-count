# Using this template

`math` is a mould for publishing one theorem twice: once as a paper a person can read, and once as a
Lean proof a machine can check. It is wired so that a skeptic has to trust exactly one short file.
Everything else is either checked by machine or there to help a reader.

Each new result becomes its own repository, cloned from this one. There, `README.md` is the result's
front page and this file stays the manual. Keeping them apart lets later fixes to the template merge
cleanly into every result repository.

## The five zones

    math/
    ├─ FRONT DESK        README.md            what this result is, how to check it, what's been verified
    │                    TEMPLATE.md          this manual
    │                    BLUEPRINT.md         the proof's route: each paper lemma → its Lean file
    │                    formalization.yaml   who did what, sources, AI use (the registry reads this)
    │                    comparator.json      which theorem the checker must verify, and which axioms are allowed
    │
    ├─ FOR PEOPLE        paper/               README.md (how we write) · paper.tex → paper.pdf
    │                                         style.sty (the look) · refs.bib · figures/
    │
    ├─ FOR THE MACHINE   lean/                Challenge.lean · Solution.lean · Proof.lean
    │                                         Proof/: Defs.lean · one file per paper lemma · Main.lean
    │
    ├─ CHECKS            scripts/             check_boundary.py · negative_control.sh · run_comparator.sh
    │                                         check_records.py (the records follow this standard)
    │                                         record_run.py (run the four checks once, save the records)
    │                                         build.py (a capped build) · checks/ (further checks, evidence)
    │                    .github/workflows/   build on every push; Palomar's own check, started by hand
    │                    verification/        the saved records of each check run the README lists
    │                    reviews/             audits of the paper, one file per audit
    │                    certificates/        only when the proof uses one: the data and its checker
    │
    └─ PLUMBING          lakefile.toml · lean-toolchain · lake-manifest.json · .gitignore · LICENSE
                         (pinned Lean and Mathlib versions, so a build today matches a build next year)

## The idea that holds it together: one file to trust

         a reader must trust this                    the machine checks all of this
      ┌──────────────────────────┐            ┌──────────────────────────────────────┐
      │ lean/Challenge.lean       │  same      │ lean/Solution.lean                    │
      │  the statement, ending    │◄─words────►│  the statement again, proved from ↓   │
      │  in one deliberate hole   │ (Comparator│ lean/Proof/  one file per paper lemma │
      └──────────────────────────┘   checks)  └──────────────────────────────────────┘

To believe the result, you read `Challenge.lean` and ask whether it says what you think it says.
That's about 30 lines. You never need to read the proof. Comparator, Lean's checker, confirms that
`Solution.lean` proves exactly that statement, using only Lean's three standard axioms: `propext`,
`Quot.sound` and `Classical.choice`.

So the Challenge keeps three rules, and `scripts/check_boundary.py` enforces them:

- it imports only Mathlib;
- it defines inline every term it uses;
- it has exactly one `sorry` for each theorem in `comparator.json` (a `sorry` inside a comment does
  not count).

## The placeholder, end to end

The template ships with a complete, trivial result, 1 + 1 = 2 in ℝ, so every piece is exercised
before any real mathematics arrives:

    paper/paper.tex    Lemma 2.1 (Example lemma). 1 + 1 = 2.          Lean: lean/Proof/ExampleLemma.lean
           │ same name
    lean/Proof/ExampleLemma.lean   theorem example_lemma : (1:ℝ) + 1 = 2 := by norm_num
    lean/Proof/Main.lean           theorem main_theorem  := example_lemma
    lean/Solution.lean             theorem main_theorem  := Proof.main_theorem
    lean/Challenge.lean            theorem main_theorem : (1:ℝ) + 1 = 2 := by sorry    ← the one hole

The checks then try to break it. `negative_control.sh` rewrites the statement to 1 + 1 = 3, and
Comparator must reply "statement do not match". It does. A check that would pass anything proves
nothing; this shows ours wouldn't.

## Starting a new result

Name the repository `<catalog>-<ID>-<2 to 4 words from the problem's title>`: name the question, not
the answer, so the name stays right for a proof, a disproof or a partial result. Clone the template
instead of using GitHub's "Use this template" button, so that later fixes can still be pulled in:

    git clone git@github.com:savarin/math.git <repository>
    cd <repository>
    git remote rename origin template
    git remote add origin git@github.com:savarin/<repository>.git

Nothing in the tree needs renaming. Replace the text in:

- `README.md`, `paper/`, `BLUEPRINT.md` and `formalization.yaml`;
- `lean/Challenge.lean` and its namespace `Result`, then `lean/Solution.lean` and `lean/Proof/`;
- `comparator.json` and `scripts/negative-control.json`;
- the package name in `lakefile.toml` and `lake-manifest.json`. A name with hyphens needs French
  quotes in the manifest, `"«nla-sp-01»"`, or Lake refuses to start.

## Building and checking

    lake exe cache get                     # Mathlib's prebuilt files
    lake build                             # the statement, the library and the Solution
    uv run scripts/build.py                # the same, with a time cap, for a shared machine
    uv run scripts/check_boundary.py --challenge-only   # the statement, while proofs are open
    uv run scripts/check_boundary.py       # the boundary rules and the axioms
    bash scripts/run_comparator.sh         # Comparator, as Palomar runs it
    bash scripts/negative_control.sh       # the check is not vacuous
    uv run scripts/record_run.py           # the four checks once, records saved in verification/
    uv run scripts/check_records.py        # README and layout follow the standard
    cd paper && latexmk -pdf paper.tex     # the PDF; by-products are git-ignored

Python scripts run with `uv run`; the ones above need only the standard library. A script that needs a
package declares it in an inline `# /// script` block, so `uv run` installs it on the fly.

Lake needs its packages as git clones at the pinned revisions. Copying `.lake/packages` from a
checkout whose packages have no git history makes Lake try to fetch Mathlib again. Comparator
sandboxes the build with bubblewrap, which exists only on Linux; on a trusted checkout elsewhere, run
`LOCAL=1 bash scripts/negative_control.sh`.

A sibling result repository on the same pins already has the packages as clones. Copy them with
`cp -c -R ../<sibling>/.lake/packages .lake/` (on macOS this uses no extra disk); nothing is rebuilt.

## Writing the Lean proof

- Shared definitions go in `lean/Proof/Defs.lean`. Facts that are not paper lemmas get files of their
  own, listed in `BLUEPRINT.md` as supporting facts.
- Define each object in the form Lean handles best, and prove the paper's formula for it as a lemma.
  A function defined by an integral, say, can make continuity immediate where its closed form would not.
- If a step needs only the sign of a constant, prove the sign, not the value.
- Write down what went wrong or nearly did under "Pitfalls" in `BLUEPRINT.md`, as it happens.
- Aim the negative control at the heart of the result: weaken the key hypothesis (a threshold d/2
  becoming d), not a triviality.
- Put numerical sanity checks and any further controls in `scripts/checks/`, each with a line in its
  README. Numerical checks are evidence, not proof, and the paper says so wherever it cites one.
- Palomar's rules for every `.lean` file: it declares `module` after its header comment, as the
  template's files do, and has at most 10,000 lines. Its second checker, NanoDa, fails on one-line
  alias theorems (`theorem foo := bar` at a new instance) and on heavy definitional unfolding; prove
  such steps directly.

## Writing the records

Every result repository has the same README: six sections in a fixed order, fixed sentences, and counts
that match the files. The comments in this template's `README.md` give each rule; write the result's
README by replacing the placeholder text and keeping the comments' wording. Working notes stay out of
the repository: what a reader needs is in the README, BLUEPRINT, `verification/` and `reviews/`.
`uv run scripts/check_records.py` checks the layout and the README against the files. Run it before
each commit that touches the records.

- Commit in this order: first anything a run covers (Lean, Lake files, `comparator.json`, scripts,
  certificates); then `uv run scripts/record_run.py`, which refuses to start if those files differ
  from the last commit; then the records, README row included, in a commit of their own. The run
  then covers exactly what is on the branch.
- Records name no file a reader cannot open and no path on your machine; `record_run.py` replaces
  local paths in its outputs with `.` and `~`.
- Update the catalog-status sentence on the day the catalog's status changes.
- Before pushing, read the README side by side with one other result repository's. The checker
  catches broken rules; only a side-by-side read catches a new kind of difference.

## Submitting to Palomar

Registration publishes the commit and freezes it for good, so the records must be right first.

1. Run `uv run scripts/check_records.py`. Then have a reader with no context read the records as
   Palomar's reviewer would: every count, hash, commit and file name against the files; every claim
   against its evidence; no folder, agent or project name a public reader cannot see.
2. Make the repository public and run Palomar's preflight (the workflow started by hand); a private
   repository's runner is too small for it.
3. Submit the commit. Fix every finding of the review, warnings included, in a new commit and
   resubmit. Changes you find yourself that are only minor wording or consistency are not worth
   another round.

## Taking template updates

    git pull template main

Template fixes touch this file, the scripts and the plumbing, and almost never a result's paper or
Lean files, so they merge cleanly. When the README standard changes, `check_records.py` changes with
it and says what each result's README must change.

## Reading order

1. `README.md`, the front door
2. `lean/Challenge.lean`, the one file to trust
3. `lean/Solution.lean` and `lean/Proof/`, how the proof is wired
4. `comparator.json` and `scripts/check_boundary.py`, what "checked" means
5. `scripts/negative_control.sh`, checking the checker
6. `paper/README.md`, the writing guide
7. `paper/paper.tex` and `style.sty`, the paper itself
8. `BLUEPRINT.md`, the map between the halves
9. `formalization.yaml`, credit and metadata
10. `.github/workflows/` and `lakefile.toml`, building it anywhere
11. `reviews/README.md`, what an audit must say
