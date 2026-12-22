# Audit 1: `SGCrit` (Lean) vs. "Edges at regular vertices of Schrijver graphs are critical"

This is an independent, read-only text review, finished 2026-12-22 11:10 UTC. I built nothing, ran nothing (no `lake`, `lean` or scripts) and downloaded nothing. No statement from these files went to any external service. As instructed, I took Lean's acceptance of the proofs and the reported axiom output as given.

Files reviewed (md5, unchanged between 11:04 and 11:10 UTC):

| file | md5 |
|---|---|
| `main.tex` | `262d964eaac8a2ce69b314a437d56204` |
| `SGCrit/Spec.lean` | `c1fd71d8d827d443e1174e95014aa6d2` |
| `SGCrit/Basic.lean` | `927a3b75097ad3f461beedd305e874d4` |
| `SGCrit/Structure.lean` | `6865a7a2167e007c0d6087dae8db393d` |
| `SGCrit/Count.lean` | `e81c66fe2997224f5a992d91ebdfae30` |
| `SGCrit/Key.lean` | `8bc22b41efd6cfb08acfb05f5aaccd77` |
| `SGCrit/Special.lean` | `31273caf0a223d3c14676d013c37f815` |
| `SGCrit/Colouring.lean` | `cec60195e9485310a9b0654e7720eb0d` |
| `SGCrit/Main.lean` | `492d1dbaaaff4da2dff3309359a04858` |
| `SGCrit/audit/Axioms.lean` | `b8b89d075b2729abb33bd7b3578b8b3c` (changed 11:03 UTC, during this review) |
| `SGCrit/Example.lean` | `4597306006f55872a8953069292e09fe` (new file, 11:02 UTC, during this review) |

## Summary

**Verdict: SOUND WITH FIXES.** There are no MUST findings. The fixes are one process check and some docstring wording.

- **Statements.** `stmt_colouring`, `stmt_critical`, `premise_LS` and `LovaszSchrijver` match the paper's definitions and Theorem 1.1 exactly. None has an extra hypothesis, and none is weaker than the paper. They hold in all degenerate cases and are not vacuous.
- **Named premise.** The premise is the Schrijver (1978) lower bound, building on Lovász (1978). It is true in every case where it is used.
- **Colouring.** `Edge.colour` is the paper's colouring f.
- **`IsZe`.** It gives exactly the paper's c_e and Z_e. I checked this by hand on Example 2.2 and on the §5 remark.
- **Claims and rotation.** Claims 1–4 are easy to find in `Key.lean`, and the rotation step is correct.
- **Release text.** No internal or project vocabulary, personal names or AI references appear in any `.lean` file.

## Answers to the questions

**Q1. Statement fidelity: yes.**
- **Definitions (`Spec.lean:24-47`).** These match main.tex:40-42: `cycSucc`, `CycIndep`, `SGVert`, `SG` (adjacent = distinct and disjoint), `IsRegular` ({i, i+1, i+2} meets V) and `IsCriticalEdge` (χ(G − e) < χ(G) in ℕ∞).
- **`U ≠ W` in `SG`.** It only removes the loop at ∅ when k = 0. For k = 0 the graph has no edges, so both statements are vacuous there, as they should be.
- **n < 2k, k ≥ 1.** `SGVert` is empty.
- **n = 1.** `cycSucc 0 = 0`, so no nonempty set is independent and there are no edges. The paper excludes this case.
- **n = 2.** `cycSucc` swaps 0 and 1, so SG(2,1) = K_2. Every nonempty set is "regular", which also matches the paper's wording read literally.
- **n = 3.** SG(3,1) = K_3, and every nonempty set is regular.
- **Colour count.** Whenever an edge exists we have 1 ≤ k and 2k ≤ n, so `n - 2 * k + 1` = d + 1 with no truncation.
- **d = 0 (n = 2k).** main.tex:40 assumes d ≥ 1 "throughout", and main.tex:50 treats d = 0 as trivial. Lean includes this case and proves it with the same argument (D = ∅, one colour). This is a harmless generalisation.
- **Non-vacuous.** For example, V = {0,3,6}, W = {1,5,8} in SG(9,3) is such an edge.
- **Not trivially true.** Regularity is used (`Structure.lean` `gapStart_mem`, `gap`, `D_cases`). Also, (d+1)-colourability of SG − e fails for some edges (by ST20 Thm 20, cited at main.tex:42).
- **`stmt_critical` (`Spec.lean:67-69`)** is Theorem 1.1 under `premise_LS n k` for the same (n, k). Its proof (`Main.lean:93-101`) is the last sentence of main.tex:114.

**Q2. The named premise is correct and true where it is used.**
- **What it says.** `premise_LS n k` = ¬ Colorable (n − 2k + 1), that is, χ ≥ n − 2k + 2.
- **Same graph as Schrijver's.** For every n ≥ 2 (n = 2 included), Lean's SG(n,k) is the standard Schrijver graph, so Schrijver's theorem applies verbatim for n ≥ 2k ≥ 2.
- **k = 1.** SG(n,1) = K_n, which is not (n−1)-colourable.
- **n = 2k.** The only independent k-sets of C_{2k} are the evens and the odds; for k = 1 these are {0} and {1}. They are adjacent, so the graph is K_2 and not 1-colourable.
- **Where the premise is false.** It fails for k = 0 (one vertex) and for n < 2k (truncation turns the bound into "not 1-colourable"). `LovaszSchrijver` (`Spec.lean:62-63`) excludes both cases through `1 ≤ k → 2 * k ≤ n`. In `stmt_critical` such (n, k) have no edges, so nothing is lost.
- **`critical_of_LS`.** It derives `1 ≤ k` and `2k ≤ n` from the edge (`Main.lean:107-117`), so the premise is only ever used where it is true.

**Q3. The proof route is faithful.**
- **`Edge.colour` (`Colouring.lean:28-33`) is f:**
  - Z_e ↦ c_e. This is well defined by `isZe_c_unique`.
  - The other special vertices get `none`, which plays the role of s.
  - Otherwise the vertex gets `max'` of the unblocked elements of U ∩ D. The order on `Fin` is the shifted order on [n].
  - The final `else none` is never reached for vertices (`colour_of_nonspecial`, via `key`).
  - `Blocked` (`Colouring.lean:24`) is the paper's "blocked" (main.tex:105).
- **`IsZe` (`Special.lean:71-74`) gives c_e and Z_e.**
  - X ∪ Y = V ∪ W gives V \ X = Y \ W. So X Δ V = (X\V) ∪ (Y\W), and min(X Δ V) = min(a, b) = min Q_e by the paper's own remark (main.tex:80).
  - `cycSucc c ∈ V` holds iff min Q_e ∈ V, which holds iff c_e has type A (main.tex:80).
  - `z ∈ X ∧ X ≠ V` holds iff e ≠ {V, W} with X the end containing 1.
- **Example 2.2 by hand (0-based).**
  - V = {0,3,6}, W = {1,5,8}, D = {2,4,7}. Element 2 has type A; 4 and 7 have type B.
  - X = {0,3,5}, Y = {1,6,8}. Then X\V = {5} and V\X = {6}, so min(X Δ V) = 5 and c = 4 (the paper's 5).
  - Since 5 ∉ V, c has type B and Z = Y = {1,6,8} (the paper's {2,7,9}). This matches the paper.
  - §5 remark: U = {0,2,4} (the paper's {1,3,5}) is disjoint from Y, so 4 is blocked. No special edge has c_e = 2, so `colour U = some 2` (the paper's 3). This matches too.
  - The new `Example.lean:35` proves the first fact.
- **Claims in `Key.lean`.**
  - Claim 1 is the type-A branch of `key` (`Key.lean:443-452`), using `claim1_left` (`:203`) and `right_count` (`:84`).
  - Claim 2 is `right_count` in the type-B branch (`:453-459`).
  - Claim 3 is `claim3` (`:260`), applied with a = 0 (`:464`) and with a = c* (`:502`). Here `IsT` is the paper's t(I).
  - Claim 4 is `claim4` (`:373`), proved for either type.
  - The final count is at `:511-513`.
- **The agreed deviations.** I checked by hand that `right_count` gives the second half of Claim 1 and all of Claim 2. It uses |Z| = k and the three disjoint sets U ∩ (c,n), {c+1} and Z ∩ (c,n), all inside (V ∪ W) ∩ (c,n). Concrete blocking implies `Blocks` (`isZe_blocks`), so `key` is formally stronger than Lemma 3.1.
- **Rotation (`Main.lean:22-90`).** It is correct:
  - `rot (n − v₀)` sends v₀ to 0.
  - It preserves independence, regularity, size and disjointness (`Basic.lean:97-123`).
  - The pulled-back colouring is proper because `rotSet` is injective (`Main.lean:79-90`).
  - |Option D| = n − 2k + 1 (`Main.lean:63-67`).

**Q4. Documentation is accurate apart from findings 2–4.**
- I searched every `.lean` file for names, AI or tool references, internal file or process words, `sorry`/`axiom` and TODOs, and found none.
- The framing words used are "premise-free" and "named premise" ("global named premise" in `Main.lean`).

**Q5. Beyond the findings below, I found nothing embarrassing.**

## Findings

**1. SHOULD: re-run the build and axiom check on the final file set.**
- *Problem.* `SGCrit/Example.lean` (new) and `SGCrit/audit/Axioms.lean` both changed during this review. `Axioms.lean` now imports `SGCrit.Example` (`audit/Axioms.lean:2`) and prints `SGCrit.Example.example_2_2` (`:11`). The review request's claims ("all files compile, no warnings", five axiom lines) predate these changes. If `Example.lean` fails to compile, the axiom-check file breaks.
- *Content.* The statement of `example_2_2` (`Example.lean:35`) is correct (see Q3). Together with `isZe_unique` it pins down Z_e and c_e for that edge. It does not check the paper's claim that this is the *only* special edge other than {V, W} (main.tex:96). The docstring does not claim that, so this is optional.
- *Fix.* Rebuild all modules, including `Example.lean` and `audit/Axioms.lean`. Record all six axiom lines and freeze the file set by checksum.

**2. SHOULD: docstrings call colouring-only results "Theorem 1.1".**
- *Where.* `Colouring.lean:4` ("the proof of Theorem 1.1 from Lemma 3.1"), `Colouring.lean:87` (`colour_proper`: "Proof of Theorem 1.1 from Lemma 3.1") and `Colouring.lean:142-143` (`exists_colouring`: "Theorem 1.1 for a normalised edge: a colouring of all `k`-subsets ...").
- *Problem.* Theorem 1.1 is the criticality statement. These results give only the proper (d+1)-colouring; the criticality step needs `premise_LS` and happens in `Main.lean`. In addition, `col` is defined on all subsets of `Fin n`, and properness is only asserted for independent k-subsets.
- *Fix.*
  - `Colouring.lean:4`: "the colouring part of the proof of Theorem 1.1".
  - `Colouring.lean:87`: "Colouring part of the proof of Theorem 1.1 (from Lemma 3.1): `f` is proper on `SG(n,k) - VW`."
  - `Colouring.lean:142-143`: "Theorem 1.1, colouring part, for a normalised edge: a map from subsets of `Fin n` to the colours `s` and `D` that is proper on `SG(n,k) - VW`."
  - This matches the "colouring part" wording already used at `Spec.lean:49` and `Main.lean:21`.

**3. NOTE: the identification min(X Δ V) = min Q_e is stated as fact but not formalised.**
- *Where.* `Special.lean:8` ("that is `min Q_e`") and `Special.lean:69` ("this minimum is `min Q_e`").
- *Problem.* The identification is true: X Δ V = (X\V) ∪ (Y\W), and main.tex:80 gives min Q_e = min(a, b). But Lean formalises no components, so this is the one place where `IsZe`'s agreement with the paper's c_e and Z_e rests on the paper rather than on Lean. This was agreed with the author.
- *Fix.* Add "(by the remark after the definition of c_e in §2 of the note; components are not formalised here)".

**4. NOTE: two small docstring inaccuracies in `Key.lean`.**
- *`Key.lean:11`.* It says "(property (P1))", but `Blocks` uses only the [0, c) part of (P1), not the P_0 part or the per-component part. *Fix:* "(part of property (P1))".
- *`Key.lean:252`.* It says "a vertex of `V`". Everywhere else, "vertex" means a vertex of SG(n,k). *Fix:* "an element of `V`".

**5. NOTE: attribution and naming of the premise.**
- *Problem.* `Spec.lean:18` and `:61` say "a theorem of Lovász and Schrijver", which reads like a joint result. `Spec.lean:56-57` states it correctly: Lovász's Kneser bound, shown by Schrijver to hold for SG(n,k). Also, the public name `LovaszSchrijver` (`Spec.lean:62`) is the usual name of an unrelated lift-and-project hierarchy.
- *Fix (optional).* Use the wording "Schrijver's theorem (1978), extending Lovász's bound (1978)" at `:18` and `:61`. Consider a name such as `SchrijverBound`.

**6. NOTE: release packaging.**
- *Problem.* The reviewed directory has no root module (`SGCrit.lean`), lakefile, `lean-toolchain` or README. The folder name `audit/` is process vocabulary.
- *Fix.*
  - Add the missing files, with pinned Lean and Mathlib versions.
  - Rename `audit/` to something neutral, such as `AxiomsCheck/`.
  - In the README, say that only Theorem 1.1 (with Lemma 3.1 and Example 2.2) is formalised. Remark 4.2 and the computational claims in the abstract and §5 are not: the SG(18,6) and SG(12,4) examples, and the n ≤ 27 and SAT runs.
