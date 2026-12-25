# Partial Lean proof

The variables S, B and K in the note refer to Boolean **tests**. The symbol B in the Lean theorem depth has a different role. It bounds **promised block sensitivity**.

| Claim | Coverage in namespace Promise |
|---|---|
| S ≤ s ≤ 2S, B ≤ bs ≤ 2B | PROVED in full as bounds by [lower, upper, sensitivity, blockSensitivity](lean/Transfer.lean) |
| K ≤ C ≤ 2K, including stable positive certificates and the two-witness case | PROVED in full as bounds by [certLower, positive, negative, certUpper](lean/Certificates.lean) |
| D ≤ 2K·bs | PROVED in full as a tree existence bound by [color, both and depth](lean/Depth.lean) |
| Huang's inequality and Boolean certificate estimate | NOT covered |
| bs ≤ 2s⁴, C ≤ 2s⁵, D ≤ 4s⁹ | NOT covered |
| L = max(s,n−k−1) bounds, linear case and budget-specific arguments | NOT covered as separate results. The general comparisons apply to such promises. |
| Selector values, simultaneous sharpness, previous bounds and enumeration | NOT covered |

## Reading the definitions

* Take I = Fin n. Family allows sets of indices (predicates), requires one admissible set and closure under subsets. Word uses none for an observable unknown, some b for a stable input. Total and Fn describe Boolean assignments and functions. Mask selects none, Legal tests the mask. Extends fixes every some b. Stable quantifies over **all** completions. fill provides one and unique excludes two stable colors. output is the pair of stable propositions, both false exactly in the mixed case.
* test is one such proposition. slice fixes the entire mask. Every assignment off that mask corresponds to exactly one word in the slice. restrictFace copies assignment bits there. word embeds total assignments, always legal by downward closure. pureTest identifies their tests. No inclusion of illegal changes is needed.
* Change asks for a domain endpoint with different output agreeing outside a set. Thus the actual nonempty difference set can be smaller. Independent requires pairwise disjointness. Single allows at most one element, hence exactly one for a change. Shrinking preserves disjointness and the two shapes used. AtMost bounds the length of every such list at an input. Ternary uses all legal starts and legal endpoints. Boolean uses all legal starts, both colors and same-mask endpoints. lower and upper transfer arbitrary bounds, with upper splitting by the target color at a mixed input.
* Agree fixes listed symbols including unknowns. Cert forces equality on the domain. TC and BC require a list of length at most k for each relevant input or test. Duplicates can be deleted, as can unknown positions for a fixed mask. Forces requires agreement only at listed stable positions and works across masks.
* Depth allows leaves on constant domains and queries with one subtree per ternary response and a unit depth charge. A Round stores disjoint sets, legality, agreement on queried positions and changes at every surviving negative example. color charges only fresh stable coordinates to the packing but can query the whole list, including repeats. both adds the two tree heights. The premises BC and Ternary are bounds supplied to depth. It does not establish their numerical values in general.
* For finite n all minima and maxima exist by finiteness, with querying or listing all n positions always sufficient. Substituting least valid bounds recovers the displayed comparisons. This interpretation of extrema is external. Lean itself allows any coordinate type with the stated bounds. [Checks](lean/Checks.lean) proves both depth hypotheses with bound one for an unrestricted one-bit identity and checks the mixed input.

## Rebuilding and trust

Run `sh check.sh` in this directory with Python 3 and Lean 4.19.0 on PATH. You may also set `LEAN` to the executable. The script uses the installed standard library, builds serially in a fresh temporary directory, prints the axioms and compares them with [the recorded output](lean/AXIOMS.txt). It needs no downloads.

The proof checks rely on Lean's kernel and standard library. The allowed standard axioms are `propext`, `Classical.choice` and `Quot.sound`. No theorem uses `native_decide` or `Lean.ofReduceBool`.

As with the paper, the formalization and its review used AI extensively. No human expert or journal has reviewed this work.
