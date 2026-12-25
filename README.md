# Sensitivity under a promise on unknown inputs

GitHub user dIHlHIb

[Benson et al.](https://arxiv.org/pdf/2507.00148#page=36) ask for one sensitivity argument for every budget of unknown bits. The [paper](paper.pdf) compares a promised ternary problem to ordinary Boolean tests of whether a face has one specified color. This lets [Huang's Boolean theorem](https://arxiv.org/abs/1907.00847) apply to every budget and more generally to any nonempty downward-closed family of erasure masks.

Sensitivity, block sensitivity and certificate complexity each lie between the corresponding maximum for these tests and twice that maximum. A selector between OR and AND shows all three factors are sharp in the limit. At sensitivity s, block sensitivity is at most 2s⁴ and deterministic depth at most 4s⁹.

Part of this was known. For unknown outputs, Lemma 3.8 of [Benson et al.](https://arxiv.org/abs/2507.00148) already bounds sensitivity by 2s(f) − 1, where s(f) is the ordinary Boolean sensitivity. Their example in the same section, majority on 2m + 1 bits, shows that this is tight. Its sensitivities m + 1 and 2m + 1 are those of the selector with groups of size m. They also prove the linear relation when any number of bits may be unknown. The query algorithm here adapts the usual certificate method, which they use too.

## Reproduce the finite checks

Run from this directory with Python 3.8 or later. The tests use only the standard library.

```sh
python3 -B check.py
```

The program enumerates all Boolean tables and nonempty downward-closed promises on one to three coordinates. It computes minimum hitting sets, maximum disjoint packings and optimal query depth by minimax over possible inputs. The counts are 8, 80 and 4,864, totaling 4,952. It then checks every positive budget for selector groups of sizes one and two. The slice and promised maxima are 2 and 3, then 3 and 5. These are small cases only. The general statement rests on the written proof.

## Limits

Only moves between legal words count. Unknown is an observable query answer. The result concerns query depth with unrestricted preprocessing. It gives no efficient synthesis or tree-size guarantee. The [proof](paper.tex) uses the ordinary Boolean sensitivity theorem as an input, so it is not a new proof of that theorem. It does not give optimal polynomial exponents. The fourth-power bound does not specialize to the known linear bound when all bits may be unknown. The paper recovers that case by a separate argument.

## Review and licensing

The proofs, programs and text were produced with heavy use of AI systems. Two independent reviews, both by AI systems, re-derived the proofs. The first also revised the text and added the sharp example. No human expert or journal has reviewed this work.

The code is under MIT and the text under CC BY 4.0. See [LICENSE](LICENSE).

## Partial Lean proof

Lean proves all three factor-two comparisons and the query bound D ≤ 2K·bs for downward-closed promises, expressed as implications between upper bounds. It does not prove the Boolean inequalities used for the polynomial corollaries, those corollaries themselves, the budget refinements or sharpness.

Run `sh check.sh` here with Python 3 and Lean 4.19.0. Set `LEAN` if the executable is outside PATH. See [STATUS.md](STATUS.md) for the statement comparison, limits and [axiom reports](lean/AXIOMS.txt). The proofs use no native evaluation.
