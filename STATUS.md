# Lean coverage

**PROVED** for the complete mathematical theorem. [`Promise.main`](lean/Main.lean) applies to every n, every Boolean function and every nonempty family of legal masks closed under subsets. `Bounds` gives the ten inequalities for the same seven exact measures. `Promise.exampleMain` instantiates it with two-bit exclusive OR and at most one unknown. [`Selector.simultaneous`](lean/Sharp.lean) proves the sharpness clause. `exampleSharp` instantiates the comparison with factor 3/2.

The variables S, B and K in the paper refer to Boolean **tests**. The symbol B in the Lean theorem depth has a different role. It bounds **promised block sensitivity**.

| Claim | Coverage in namespace Promise |
|---|---|
| S ≤ s ≤ 2S, B ≤ bs ≤ 2B | PROVED in full as bounds by [lower, upper, sensitivity, blockSensitivity](lean/Transfer.lean) |
| K ≤ C ≤ 2K, including stable positive certificates and the two-witness case | PROVED in full as bounds by [certLower, positive, negative, certUpper](lean/Certificates.lean) |
| D ≤ 2K·bs | PROVED in full as a tree existence bound by [color, both and depth](lean/Depth.lean) |
| Existence of all seven finite measures and the four exact comparisons | PROVED by `attained` and `comparison` in `Extrema`. Also `order` proves S ≤ B ≤ K and s ≤ bs ≤ C ≤ D. |
| Boolean certificate estimate K ≤ S·B | PROVED by `booleanEstimate` with a duplicate-free enumeration. |
| Boolean degree bound | PROVED by `Cube.degree`. Above dimension s² the alternating sum on each subcube vanishes. |
| Boolean sensitivity theorem | PROVED by `Cube.fourth` on every finite coordinate type with a covering list. |
| bs ≤ 2s⁴, C ≤ 2s⁵, D ≤ 4s⁹ | PROVED by `main`, combining `Cube.fourth`, `slicePower` and `polynomial`. No external inequality is assumed. |
| L = max(s,n−k−1) bounds, linear case and budget-specific arguments | PROVED by `enlarge`, `budgetCert`, `budgetBounds` and `fullBudget` for all n and k. `budgetExample` uses two-bit AND. |
| Selector values for every m ≥ 1 and k ≥ 1 | PROVED by `Selector.everyBudget` in `Sharp`. `Selector.exampleOne` checks m = 2 and k = 1. |
| Simultaneous sharpness at k = 1 | PROVED by `Selector.simultaneous` for every rational factor below two. |
| Earlier 2s(f) − 1 bound for unknown outputs, majority example and Python enumeration | NOT covered |

## Reading the definitions

* Take I = Fin n. Family allows sets of indices (predicates), requires one admissible set and closure under subsets. Word uses none for an observable unknown, some b for a stable input. Total and Fn describe Boolean assignments and functions. Mask selects none, Legal tests the mask. Extends fixes every some b. Stable quantifies over **all** completions. fill provides one and unique excludes two stable colors. output is the pair of stable propositions, both false exactly in the mixed case.
* test is one such proposition. slice fixes the entire mask. Every assignment off that mask corresponds to exactly one word in the slice. restrictFace copies assignment bits there. word embeds total assignments, always legal by downward closure. pureTest identifies their tests. No inclusion of illegal changes is needed.
* Change asks for a domain endpoint with different output agreeing outside a set. Thus the actual nonempty difference set can be smaller. Independent requires pairwise disjointness. Single allows at most one element, hence exactly one for a change. Shrinking preserves disjointness and the two shapes used. AtMost bounds the length of every such list at an input. Ternary uses all legal starts and legal endpoints. Boolean uses all legal starts, both colors and same-mask endpoints. lower and upper transfer arbitrary bounds, with upper splitting by the target color at a mixed input.
* Agree fixes listed symbols including unknowns. Cert forces equality on the domain. TC and BC require a list of length at most k for each relevant input or test. Duplicates can be deleted, as can unknown positions for a fixed mask. Forces requires agreement only at listed stable positions and works across masks.
* Depth allows leaves on constant domains and queries with one subtree per ternary response and a unit depth charge. A Round stores disjoint sets, legality, agreement on queried positions and changes at every surviving negative example. color charges only fresh stable coordinates to the packing but can query the whole list, including repeats. both adds the two tree heights. The premises BC and Ternary are bounds supplied to depth. It does not establish their numerical values in general.
* In `Extrema` a finite coordinate type comes with a covering list. Use `List.finRange n` and `finCover` for n bits. `Values` records the least valid uniform bounds for all seven measures. The proof reads every coordinate, obtains a certificate on each path, and charges disjoint changes to distinct certificate entries. `finiteExample` uses the one-bit identity with every mask allowed.

## The fourth-power bound

The proof uses integers throughout. `Dimension` proves the dimension comparison by elimination without division. In `Signed` the signed cube adjacency operator squares to the dimension times the identity. `Balance` applies this to a vector supported on one color class. If the dimension exceeds s² and every vertex has at most s neighbors of its own color, both classes have equal size. `Degree` applies this after changing the color according to parity.

`Blocks` shows that taking a difference across a block lowers the degree on the remaining coordinates. `Mix` averages over independent flips of disjoint blocks, clearing the common denominator. Starting at output zero, the slope at zero is the number of blocks. `Poly`, `Stencil` and `Endpoint` bound this slope using a central finite difference on a square grid. Iteration in `Amplify` removes the constant factor. `Fourth` verifies the degree and range at each composition, giving at most (s²)² blocks, including the case s = 0.

## Rebuilding and trust

Run `sh check.sh` here with Python 3 and Lean 4.19.0 on PATH, or set `LEAN` to the executable. The script builds the modules one at a time in a fresh temporary directory using the installed standard library. It checks for one report per `#print axioms` command, sorts the reports including duplicates and compares the result byte for byte with [AXIOMS.txt](lean/AXIOMS.txt).

Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The proofs use no native evaluation.

The formalization was written with heavy use of AI systems. No human expert or journal has reviewed this work.
