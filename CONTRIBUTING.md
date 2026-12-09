# Contributing to the atlas

Start with [an issue](https://github.com/yurakuratov/neural-expressivity-atlas/issues/new/choose) for a paper, a setup correction, or an open problem. A citation and theorem locator are enough to suggest work. To coordinate a proof, record the target setup, useful imports, attempted routes, and next lemma in the issue.

## Add a result

1. Find task and architecture IDs in `catalog/`. Define input, output timing, and success for a new task. In `catalog/setups/`, reference a legacy variant, or supply `id`, `title`, `family`, a cited `paper` ID, and a `fields` object keyed by the field dictionary. Add family-specific terms to `docs/expressivity/FIELDS.md` as needed. Preserve the difference between unspecified and unrestricted choices.
2. Add the proof under `lean/Papers/` or `lean/Research/`. Use `lean/Core/` for shared components. Export stable interfaces through `NNExpressivity`.
3. Follow a JSON record in `catalog/results/`. Record the module and fully qualified declaration, quantifiers, scope, dependencies, and credit. Literature suggestions and external proofs can enter through cited paper records. A checked result needs an integrated Lean proof.
4. Run `python3 scripts/check_lean.py` and `python3 scripts/build_site.py`. Install browser dependencies with `npm ci && npx playwright install chromium`. Run `node scripts/check_site.cjs` for the Pages walkthrough. CI also exercises the full legacy atlas.
5. In the PR, explain how the formalization corresponds to the cited source. A maintainer checks the hypotheses, output contract, numerical model, and interpretation of counterexamples. Credit independent reviewers after review. Disclose agent assistance.

Lean CI resolves the catalog declarations and checks the transitive axioms of every theorem imported from the project against `propext`, `Classical.choice`, and `Quot.sound`. The check applies to the formal proposition. Each result page records its correspondence to a published statement separately.

## Publication

The main branch builds a static Pages artifact from the checked commit. Successful PR builds attach site previews. For a release, verify the live revision and downstream import, create a version tag, and summarize new theorems, changed interpretations, and public API changes. A corrected result keeps its ID and links to the previous commit in the PR.

Paper 13’s audit notes and proof-map artifacts are generated from its paper index. When the diagram changes, install pdflatex and Poppler, rebuild the site, and include the refreshed diagram in the same PR.
