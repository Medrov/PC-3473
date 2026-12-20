# PC-3473 · Two residue signs suffice for the capped four-rod system

[Physics Commons PC-3473](https://openrsi.foundation/openrsi-physics/commons/p/PC-003473/) asks a question about arbitrary exotic rod lists. This contribution addresses the ordered list $(0,1),\mathcal H,(1,1),(1,0)$ with $n=1$. It covers the complete Lean target for this list and part of the broader physics question.

- [Solution.lean](submission/Solution.lean) proves `no_balanced_capped_moduli`. The proof derives four scalar equations from seven symmetry equalities and uses three of the six residue signs. The [local checker run](check_output.txt) accepted the one target, with score 1 and milestone L4.
- [Strengthening.lean](audit/Strengthening.lean) proves `Cert.no_balance_two` with only the lower-end disc and right residue signs, positive lengths, left matrix symmetry and corner balance. Under the weaker scalar equations before imposing symmetry, `Cert.left_gap` gives $u[(N_L)_{02}-(N_L)_{20}]>d^2$ for every real spectral parameter. The [supplement was checked separately](audit/strong.txt).
- The [algebraic argument](proof.md) explains both routes. The [geometric reduction](physical-bridge.md) records the physical hypotheses and conventions. Lean begins with the real boundary data. The implication from the Einstein equations relies on published results.

## Prior work

J. Lucietti and F. Tomlinson developed the [boundary formalism](https://arxiv.org/pdf/2008.12761v2) and the [black lens equations](https://arxiv.org/pdf/2012.00381v2). We use the [IRSI convention check](https://irsi.ai/notes/physics-black-lens/source.html) and compare with its [obstruction for $n\ge2$](https://irsi.ai/notes/physics-black-lens/proof.html). The [survey cited by the catalogue](https://arxiv.org/abs/2510.02093) provides further context.

James Brofos already [proved strict positivity of the balance polynomial](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/043074b03fba3c82bfe8c07c59006e62667f1a53/lean/BlackLens/Nonexistence.lean#L11-L34) for every nonzero integer $n$ under the scalar equations, positive lengths and three residue signs. See his [system](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/043074b03fba3c82bfe8c07c59006e62667f1a53/lean/BlackLens/System.lean#L19-L69), [exceptional branch at $n=1$, equations (4)–(6)](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/043074b03fba3c82bfe8c07c59006e62667f1a53/notes/n1-exceptional.md#L37-L68), and [broader classification work](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/4c665cd4dcad3f48fccb4186841bcd5d05996775/lean/VacuumBlackHoles/RingFullClassification.lean#L200-L218).

We make no priority claim for the physical exclusion or its formalization. Our specific comparison concerns the left matrix in the supplied problem at $n=1$. We retain its symmetry and dispense with the left residue sign. The quantitative obstruction and the exact hypotheses can be assessed directly in the supplement. This does not establish minimality of the two signs.

## Reproduction

From a checkout with Lean and Lake 4.35.0, the following commands build both files and replay their proofs. The [Lake file](lakefile.toml) pins Mathlib. The first two commands fetch the dependency and its compiled cache.

```sh
lake update
lake exe cache get
bash replay.sh
```

The expected axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. To reproduce the independent polynomial checks, use a Python environment with SymPy 1.14.0.

```sh
python3 check_bridge.py
```

For the task check, obtain [PC-003473 from Physics Commons](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/main/tasks/PC-003473) and follow its environment instructions. In the supplied Linux environment with the task root at `/task` and this repository at `/workspace` run

```sh
cd /task
python3 -I tests/verifier/check.py /workspace/submission
```

Only `submission/Solution.lean` is an input. Compare the final JSON verdict fields, allowing for runtime variation. [Work log](log.md) describes the local ARM64 environment and the separate timed run. The local verdict carries no external review or priority determination.

## Attribution and use

Y. Chen, Y. Ma, S. Liang, B. Liu, Y. Feng and Physics Commons Contributors (2026), *Physics Commons*, [catalogue DOI 10.5281/zenodo.25305117](https://doi.org/10.5281/zenodo.25305117), [problem PC-3473](https://openrsi.foundation/openrsi-physics/commons/p/PC-003473/). The definitions and target in `Solution.lean` come from the PC-003473 challenge. We retained those declarations and added lemmas and a proof. Original task text is credited under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). No original task archive, reference file or checker is included.

This work used OpenAI Codex (GPT-6). The [dataset conditions](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks) prohibit use of derived solutions and trajectories for model training or fine-tuning.
