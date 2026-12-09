# Contributing to the atlas

Start with [an issue](https://github.com/yurakuratov/neural-expressivity-atlas/issues/new/choose) for a paper, a setup correction, or an open problem. A citation and theorem locator are enough to suggest work. To coordinate a proof, record the target setup, useful imports, attempted routes, and next lemma in the issue.

## Add a result

1. Find task and architecture IDs in `catalog/`. Define input, output timing, and success for a new task. In `catalog/setups/`, reference a legacy variant, or supply `id`, `title`, `family`, a cited `paper` ID, and a `fields` object keyed by the field dictionary. Add family-specific terms to `docs/expressivity/FIELDS.md` as needed. Preserve the difference between unspecified and unrestricted choices.
2. Register a literature claim before formalizing it. Copy [the softmax PARITY record](catalog/results/softmax-final-parity.json), choose a permanent ID, and supply the versioned paper, exact locator, quantified statement, hypotheses, task, model, and authors. Omit the Lean fields until a proof is integrated. A simulation records both source and target setup IDs under `endpoints`. A deduction uses `derivation` for its ordered steps and `uses` for its supporting claim IDs. A checked premise alone leaves the conclusion labeled **Derived**. The site builds its incoming paper, task, setup and search links from this record.
3. To formalize the claim, keep its ID, origin, and authors. Add the module, declaration, and formalizers. Define the expected proposition independently of the proof using the public model and task semantics in `Research.AtlasContracts`; register its proposition name, result kind, setup IDs, task IDs and simulation roles in `catalog/contracts.json`. Set the result’s `contract` to that entry. CI applies the registered theorem to that expected type and inspects its axioms. For original atlas work use `origin: "atlas"`. For a repair or counterexample give it its own record, credit its contributors, and identify the audited paper and its authors separately.
4. Run `python3 scripts/check_lean.py` and `python3 scripts/build_site.py`. Install browser dependencies with `npm ci && npx playwright install chromium`. Run `node scripts/check_site.cjs` for the Pages walkthrough. CI also exercises the full legacy atlas.
5. In the PR, explain how the formalization corresponds to the cited source. A maintainer checks the hypotheses, output contract, numerical model, and interpretation of counterexamples. Record a completed independent source check in `review` with `reviewer`, `version`, and `verdict`. Disclose agent assistance.

Lean CI resolves the catalog declarations and checks the transitive axioms of every theorem imported from the project against `propext`, `Classical.choice`, and `Quot.sound`. The check applies to the formal proposition. Each result page records its correspondence to a published statement separately.

## Publication

The main branch builds a static Pages artifact from the checked commit. Successful PR builds attach site previews. For a release, verify the live revision and downstream import, create a version tag, and summarize new theorems, changed interpretations, and public API changes. A corrected result keeps its ID and links to the previous commit in the PR.

Paper 13’s audit notes and proof-map artifacts are generated from its paper index. When the diagram changes, install pdflatex and Poppler, rebuild the site, and include the refreshed diagram in the same PR.
