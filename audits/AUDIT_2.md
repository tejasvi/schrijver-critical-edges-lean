# Audit 2: SGCrit version 2 (Theorem 1.2 and Lemma 5.1) against the note, version 2

**This is an independent, read-only review.** It started at 2026-12-23 04:44 UTC and this report was written at 2026-12-23 04:58 UTC (both times from `date -u`). I did not write any of the code.

- I ran no `lean`, `lake`, Python or other build tool or script, and downloaded nothing.
- I sent no statement, file content or file name to any external service.
- I changed, moved or deleted no existing file.
- I took Lean's acceptance of the proofs and the recorded compiler output as given.

## Files

I took every checksum at the start of the review and again just before writing. None changed, and every file was last modified before the review started.

| file | sha256 | use |
|---|---|---|
| note v2, `main.tex` | `09afefca4451f8c423b9a29199cee6817febb7ca8a63ae7938f46be25260965d` | Sections 1-3, Remark 4.1, Sections 5-6. The sha matches the review request and the README draft. |
| `SGCrit/Spec2.lean` (new) | `24b1de95f522070201176b0fb51cc1e402c75bacd6ee2f8ed7f79fca1c737a60` | read in full |
| `SGCrit/Lemma51.lean` (new) | `ae041aef51e8a72457cf7fa5b3238ac7b4dd24cfe9296daa772766e1d078b55d` | read in full |
| `SGCrit/Arc.lean` (new) | `8cb4b083c2c4b50070d2139f4c5a663a0f73d632cc90314aa4f5931cde820d4f` | read in full |
| `SGCrit/Five.lean` (new) | `56b27573f8ade618ccc888c17f7ffbad99824efb6b8de71e9793182f4aae7a5b` | read in full |
| `SGCrit.lean` (changed) | `74c26f0f7ed20fa309c3e555cab991e0d74c6ed239508f2ae8324e68d331efd1` | read; diffed against v1 |
| `AxiomsCheck/SGCritAxioms.lean` (changed) | `69ffe219423f79be9f099c1fffc4be1cba73dee1a6cdd361b7d6dc96fb86008b` | read; diffed against v1 |
| `SGCrit/Spec.lean` (unchanged) | `8afebd3c340c5df6f4e3bda7fb66440d2914005bc6c6111280345d5d9b5c821a` | read in full (definitions used by Spec2) |
| `SGCrit/Basic.lean` (unchanged) | `c0faea480b33914ae61a5728de6aa7ae08c1c1c90e0151880a8f8a9ea9b1e645` | `cycPred`, `rot`, `rotSet` only |
| `SGCrit/Main.lean` (unchanged) | `bd858153d03c6ae8b1d9dfb7991ad18e226213dbe5f18ce762978e92149539c6` | declarations and docstrings only |
| `SGCrit/Structure.lean` (unchanged) | `8fc4419e758fb7cb3c43d2cdf07168ce61f143b7465851f192eee3c531f97b8c` | `cmp` and sha only |
| `SGCrit/Count.lean` (unchanged) | `b5eb1b2f14eeae882804dc397cb001a60540a340ad912d52463963b4a9a4b44d` | `cmp` and sha only |
| `SGCrit/Key.lean` (unchanged) | `3ed48d628b34b8d97783779bd0792057343a4e58bb55c33d427a1ebaed93a484` | `cmp` and sha only |
| `SGCrit/Special.lean` (unchanged) | `0002e999fc15cedda6cdfc2fff9979f4a4d4ada53954713154770fd562b65bfd` | `cmp` and sha only |
| `SGCrit/Colouring.lean` (unchanged) | `7d27cb579454ffc1c3517a5d2ec1f0f440942b94a1e9238254759f9e5a30ed9d` | `cmp` and sha only |
| `SGCrit/Example.lean` (unchanged) | `8551a9f7a39aa7c49ec1843ebcde668d76fb5307bf0d7788dbd047942c505214` | `cmp` and sha only |
| `lakefile.toml`, `lean-toolchain` (unchanged) | `ff95dab9ba60dcfad1a263599a4efac3c0843c873a8d57f5156a9c959e383ce4`, `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` | read |
| README draft, version 2 | `31cb91dbc967322c6e7d8f9bdaddba18c19e6e757e6b8076b0c7c8f224ba44c8` | read in full |
| build log A, `RESULTS.txt` (all files) | `d65a2506d8945e3b1b24293ccc5eb509f4b3e3aba34175c22e7df00996488a75` | read, with all `.out` files and the command lines in the `.time` files |
| build log B, `RESULTS.txt` (Lemma51, Arc, Five, root module, axiom check) | `f5610570399124709e28844e9d4dec5a19959e305f44cf0439d95ce751f08f5c` | read, with all `.out` and `.time` files |
| build log B, `AxiomsCheck_SGCritAxioms.out` | `e7b71fbc7a213903213087f5ea88e67fc9af4ea312df4b6ee468a3c415bfd56e` | read |
| version-1 audit and its response | `85191baeda67fb4d4ce7c24422f435ee4264dabf49a92257956f6e1225fb5afc`, `971daf9ebdf5904f841bdbb306b9fd1fb9f4762982c7539f221399ae927fa415` | read for context |

## Method

1. **Note.** I checked the note's sha256. I read the definitions (interlacing, special vertices and edges, flipping), Lemma 5.1 and its proof, the proof of Theorem 1.2, and the numbering: Theorems 1.1 and 1.2, Example 2.2, Lemma 3.1, Claims 1-4 (Section 4), Remark 4.1 (end of Section 4), Lemma 5.1, and Section 6 (remarks and computations).
2. **Unchanged files.** `cmp` shows that the nine version-1 modules, `lakefile.toml` and `lean-toolchain` are byte-identical to the version-1 tree. The diffs of `SGCrit.lean` and `AxiomsCheck/SGCritAxioms.lean` against version 1 add only an import, three docstring lines and six `#print axioms` lines.
3. **Build provenance.** All 15 source checksums match the build logs: the five files of log B match log B, and `Spec2.lean` and the nine unchanged modules match log A.
   - Every `.out` file of log B is empty. So are log A's for `Spec2.lean` and the unchanged modules.
   - Log A's failures (Arc, and the three files after it) and its deprecation warnings (in Lemma51) are for older versions. Log B recompiled those files into the same `.olean` directory.
   - Every compile ran plain `lean` with `-DautoImplicit=false -DrelaxedAutoImplicit=false`. So no identifier in a statement can have been bound automatically.
4. **Statements.** I compared `SGCrit/Spec2.lean` with the note line by line, including the degenerate cases k = 0, k = 1, n ≤ 3, n = 2k and n = 2k+1.
5. **Proofs.** I read every proof in Lemma51, Arc and Five as a mathematical argument. The aim was not to redo Lean's work, but to check that each argument is the intended one and that each docstring says what its statement says.
   - For `Norm5.colorable` I checked all nine leaves of the case split by hand: the parity bookkeeping, the choice of `c` and its two neighbours, and the arc roles passed to `Norm5.only`.
6. **Greps.** I searched all Lean files for `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `unsafe`, `instance`, notation, macro and syntax commands, `set_option` and `attribute`. None occurs.
   - I also listed every occurrence of `premise_LS` and `premise_ST20`.
7. **README.** I read the README draft against the code and the note. I searched it and all Lean files for the framing words and the internal vocabulary that the release wording rules exclude, and found none.

## Answers to the questions

### A. Statement faithfulness

**`fwd`.** `fwd x y = (y + n - x) % n` is the number of forward steps from `x` to `y`, in `[0, n)`. There is no truncation, since `x < n`.

**`Interlacing` and alternation.** Let X and Y be disjoint with |X| = |Y| = k, as for the ends of an edge. Then `Interlacing X Y` holds if and only if the elements of X and Y alternate along C_n.
- *Alternation implies `Interlacing`.* Let x ≠ x' be elements of X. The first element of X ∪ Y after x (going forward) lies in Y. It comes before x', because it is not x' (which lies in X). So it lies strictly between x and x' on the way from x to x'. The same argument works with X and Y exchanged.
- *`Interlacing` implies alternation.* Let k ≥ 2. Apply the first clause to each x and its successor x⁺ in X: each of the k open arcs (x, x⁺) contains an element of Y. These arcs are disjoint and |Y| = k, so each contains exactly one element of Y, which is alternation. For k = 1 both clauses are vacuous and alternation is trivial. For k = 0 there is no edge.
- *The other pairs.* Pairs that are not consecutive in X add nothing. Both orders of (x, x') are quantified, so the definition says that both arcs between x and x' contain an element of Y, which is the cyclic reading of "between".
- *Index shift.* Interlacing is invariant under rotation (`fwd_rot`, `Interlacing.rotSet`), so the shift i ↦ i - 1 between [n] and `Fin n` does not matter.

**`premise_ST20` is not stronger than the cited theorem.** As the note states it, [ST20, Theorem 20] says that no non-interlacing edge is critical. Whenever SG(n,k) has an edge (n ≥ 2k ≥ 2), `SG n k`, `IsCriticalEdge` (χ in ℕ∞, on a finite graph) and `Interlacing` on the ends of an edge are the standard notions. So `premise_ST20 n k` is exactly that theorem for SG(n,k). The edge cases:
- **k = 0.** `SG n 0` has one vertex, ∅, and no edge, because adjacency requires distinct ends. So the premise is vacuously true, and `stmt_thm12` assumes 1 ≤ k anyway.
- **k = 1.** SG(n,1) = K_n. For singleton ends both clauses of `Interlacing` are vacuous, so every edge is interlacing and the premise is vacuously true. In `stmt_thm12` this is SG(5,1) = K_5, where every edge is indeed critical, and `premise_LS 5 1` (K_5 is not 4-colourable) is true.
- **Small n.** For n < 2k, or n ≤ 1, there is no edge. For n = 2k (including SG(2,1) = K_2) and for n = 2k+1, every edge is interlacing, because W meets every gap of V exactly once. So the premise is vacuous there too.

So `premise_ST20 n k` is never stronger than the theorem as the note states it. Both named inputs hold at (2k+3, k) for every k ≥ 1, so `thm12` is not vacuous. I could check the premise only against the note's description of [ST20, Theorem 20], not against [ST20] itself (see finding 2).

**`stmt_colouring5` and `stmt_thm12`.** These are exactly the colouring part and the statement of Theorem 1.2: d + 1 = 4 colours, k ≥ 1, and both named inputs at (2k+3, k). They are not vacuous. The colouring part is not trivially true either: by [ST20, Theorem 20], SG(2k+3,k) - e is not 4-colourable when e is not interlacing.

**`IsSpecialPair k V W X Y`.** It says that X and Y are disjoint independent k-sets contained in V ∪ W. These are the "disjoint special vertices" of Section 2, which Section 5 reuses. The pair is ordered, and `stmt_lemma51` makes up for this by listing both orders.

**`stmt_lemma51` and `stmt_lemma51_critical`.**
- **Only special edge.** "{X,Y} is the only special edge other than {V,W}" becomes `IsSpecialPair k V W X Y` together with "every special pair is (V,W), (W,V), (X,Y) or (Y,X)". This is correct.
- **Position of c.**
  - c ∈ D is `c ∉ V`, `c ∉ W`.
  - c + 1 ∈ Y is `cycSucc c ∈ Y`.
  - c - 1 ∈ Y is `∀ x, cycSucc x = c → x ∈ Y`. Since `cycSucc` is a bijection of `Fin n`, this says `cycPred c ∈ Y`; `cycPred` is not defined in `Spec.lean`.
- **Conclusion.** The conclusion is (n - 2k + 1)-colourability, that is (d + 1)-colourability, of SG(n,k) - VW. The critical version adds `premise_LS n k`, which is exactly what the note uses (χ = d + 2).
- **Allowing {X,Y} = {V,W} is harmless.** In that case the hypotheses say that {V,W} is the only special edge and that some c ∈ D has both neighbours in W, or both in V.
  - The formal statement is therefore a generalisation, and it implies the note's Lemma 5.1.
  - `lemma51` covers this case with the same argument: the counting step uses only |Y| = k and Y = (V ∪ W) \ X.
  - The docstrings do not mention the generalisation (finding 5).
- **Indexing.** [n] corresponds to `Fin n` via i ↦ i - 1, and c ± 1 to `cycSucc` and `cycPred`. This is consistent with `Spec.lean`.

### B. Named inputs

- **Colouring parts.** `colouring5`, `colouring5_last`, `Norm5.colorable`, `lemma51` and `basic_colouring` neither take nor use a named input.
  - `premise_LS` and `premise_ST20` occur only in `critical_of_colorable`, `lemma51_critical` and `thm12`.
  - `Norm5.colorable` calls `colouring` (Theorem 1.1, colouring part, with no named input).
- **`thm12` (`Five.lean:608-618`).** The "only if" branch uses only `hST`, in a proof by contradiction. The "if" branch uses only `colouring5` and `hLS` (through `critical_of_colorable`).
  - The "only if" direction is `premise_ST20 (2k+3) k` itself, in contrapositive form. The note also takes this direction from [ST20, Theorem 20], so this is faithful (but see finding 7).
- **Axioms.** In log B, each of the 12 declarations listed in `AxiomsCheck/SGCritAxioms.lean` depends only on `[propext, Classical.choice, Quot.sound]`, and none depends on `sorryAx`. The named inputs are hypotheses, not axioms, as intended.

### C. Proof structure

**Lemma 5.1 (`col51`, `lemma51`).** The colouring is the note's:
- X gets colour c, every other special vertex gets s, and every other vertex gets an element of U ∩ D, chosen different from c when U ∩ X = ∅.
- *Such an element exists.* Otherwise U \ {c}, which has k - 1 elements, lies in Y \ {c - 1, c + 1}, which has k - 2. The case k = 1 is covered too: c - 1 and c + 1 are distinct elements of Y, so |Y| ≥ 2.
- *Properness.* Two adjacent special vertices form a special pair. That pair is {V,W}, which is the deleted edge, or {X,Y}, whose ends have colours c and s. A vertex that meets D and is disjoint from X avoids c. Two adjacent vertices that both meet D get colours from disjoint sets.

**First deviation: the basic colouring instead of [ST20, Proposition 21] (`basic_colouring`).** If {V,W} is the only special edge, the same three cases show that the basic colouring is proper on SG - VW. This is sound. `Five.lean` uses it exactly where the note cites Proposition 21: when D is a single run, and when D has two runs and both components have odd size.
- The README describes this correctly. The module docstring of `Five.lean` gets the one-run case wrong (finding 1).

**Rotation.**
- `colouring5` rotates some v ∈ V to n - 1. This needs k ≥ 1, which the proof derives from V ≠ W.
- `colouring5_last` then rotates min D to 0. The predecessor of min D is outside D, by minimality or because it is n - 1.
- `exists_norm` turns "0 ∈ D, n - 1 ∉ D, |D| = 3" into D = {0, a, b} with 0 < a < b ≤ n - 2.
- `colorable_of_rot` pulls a colouring back correctly: `rotV` is injective, preserves adjacency, and sends the edge VW to the edge (rV)(rW). `Interlacing.rotSet` shows that rotation preserves interlacing.

**Classification of special edges.** Since 0 ∈ D, the components of C_n[V ∪ W] are the nonempty arcs among (0,a), (a,b) and (b,n), and none of them wraps around. The arc (b,n) is never empty.
- *`agr_succ` and `agr_arc`.* Along an arc inside V ∪ W, the truth value of "x ∈ X ⇔ x ∈ V" is constant, because each of X and V contains exactly one of any two consecutive elements of V ∪ W.
- *`Norm5.classify`.* I checked all eight disjunct selections: it lists the 2³ agreement patterns correctly.
- *`of_arc` and `Norm5.only`.* `of_arc` turns each arc role into a conclusion. The roles are: no element of V ∪ W, odd length, equal to P, or the complement of P. The conclusion is either X' ∈ {V, W, `flipL V W P`, `flipL W V P`} or a contradiction. `Norm5.only` combines the three arcs.

**Counting lemmas.**
- *`card_ne_of_odd` and `card_ne_of_odd'`.* Suppose Z agrees with W on an arc A ⊆ V ∪ W of odd length and with V elsewhere, or the other way round. Then |Z| = k forces |V ∩ A| = |W ∩ A|, so |A| would be even. This is a pure parity argument and holds for every arc inside V ∪ W.
- *`card_even_arc`.* Pair lo+1 with lo+2, lo+3 with lo+4, and so on. This involution maps V ∩ A into W ∩ A and back, because both V and W are independent. It stays inside A because |A| is even.
- *`flip_special`.* The flipped sets are independent exactly because the two positions next to the arc lie outside V ∪ W (`flipL_indep`). Their size is k by `card_even_arc`.

All of these are sound and match the README's σ(P) remarks.

**`app51`.**
- Interlacing puts c - 1 and c + 1 in different ends of {V,W} (`alt_nbr`, which needs n ≥ 3).
- Flipping a set that contains exactly one of them puts both in the same end.
- Lemma 5.1 is then applied with that end as Y; both orders are handled.
- This is the first paragraph of the note's proof of Theorem 1.2.

**Second deviation: three runs of one element, split by the parities of the arcs.** The three arc lengths a - 1, b - a - 1 and n - b - 1 are at least 1 and add up to 2k. So either all three are even, or exactly one is.
- *All even.* Then every arc has length at least 2, and `Norm5.regular` shows that V meets every three consecutive positions:
  - two consecutive positions of V ∪ W contain an element of V, because W is independent;
  - the two neighbours of a singleton run of D lie one in V and one in W, by interlacing.

  So Theorem 1.1 applies (its colouring part).
- *Exactly one even.* The other two arcs are odd. So the only special edges are {V,W} and the flip of the even arc, and Lemma 5.1 applies at the element of D between the even arc and an odd one.

This is sound, but the split differs from the note's. For example, odd arcs of lengths 3 and 3 next to an even arc give two regular ends, yet the proof sends this case to Lemma 5.1. An arc {w} next to an odd arc of length 3 makes V non-regular while W is regular. Both splits are exhaustive. The README describes this correctly. The phrase "covers the same edges" in the module docstring is vaguer (finding 3).

**The nine leaves of `Norm5.colorable`.** I checked each one.
- *Three runs, by the parities of the arcs (0,a), (a,b), (b,n):*
  - (odd, odd, even): flip (b,n), with c = 0, whose neighbours are n - 1 ∈ (b,n) and 1 ∈ (0,a);
  - (odd, even, odd): flip (a,b), with c = a;
  - (even, odd, odd): flip (0,a), with c = 0;
  - (even, even, even): V is regular.
- *a ≥ 2, b = a + 1.* The arcs have lengths a - 1 and 2k + 1 - a.
  - If both are odd, the basic colouring is used.
  - If both are even, (b,n) is flipped with c = 0, and (0,a) has the complement role.
- *a = 1, b ≥ 3.* The arcs have lengths b - 2 and 2k + 2 - b.
  - If both are odd, the basic colouring is used.
  - If both are even, (b,n) is flipped with c = b.
- *a = 1, b = 2 (one run).* The only arc is (2,n), of length 2k. It has the role "all of V ∪ W" with P = ∅, so {V,W} is the only special edge and the basic colouring is used.

### D. Docstrings and README

- **Numbering.** Every reference in the new and in the unchanged files agrees with note v2: Sections 2-6, Example 2.2, Lemma 3.1, Claims 1-4, Remark 4.1 at the end of Section 4, Lemma 5.1, Theorems 1.1 and 1.2, and the computations in Section 6.
- **Wording.** "With no named input" and "named input" are used consistently. None of the excluded framing words or internal vocabulary appears in the README draft or in any Lean file.
- **Axiom list.** README lines 51-54 list the same 12 declarations, in the same order, as `AxiomsCheck/SGCritAxioms.lean` lines 18-29 and the output in log B. Each depends on `[propext, Classical.choice, Quot.sound]`.
- **Inaccuracies.** See findings 1-10.

### E. Other observations

- **Unused hypothesis in `stmt_thm12`.** The hypothesis `1 ≤ k` is not used: `thm12` binds it as `_`. This is harmless, since k = 0 has no edges, and it mirrors the note. No change is needed.
- **No other unused or hidden hypotheses.** I found no unused hypotheses in `stmt_lemma51` or `stmt_colouring5`. `Norm5` assumes only what the theorem gives (n = 2k + 3, an edge, interlacing) plus the normalisation, which `colouring5` discharges.

## Findings

**1. SHOULD-FIX. `SGCrit/Five.lean` lines 13-16 (module docstring, first bullet): the one-run case is described wrongly.**
- *What it says now.* "If moreover all nonempty arcs have odd length, `{V, W}` is the only special edge and the basic colouring works ... Otherwise exactly one more special edge is obtained by flipping an arc of even length, and Lemma 5.1 applies with `c` the element of `D` between the two nonempty arcs."
- *Problem.* When D = {0, 1, 2} is a single run, the only nonempty arc, (2, n), has even length 2k, so the text sends this case to the "otherwise" branch. But flipping that arc gives {W, V}, not a new special edge, and there are no "two nonempty arcs". The code (lines 472-474) uses the basic colouring here. The README (lines 89-90) has this right.
- *Fix.* Replace the bullet with: "If one of the three arcs is empty, `D` has one or two runs. If `D` is a single run (`D = {0, 1, 2}`), or has two runs and both nonempty arcs have odd length, then `{V, W}` is the only special edge and the basic colouring works (`basic_colouring`; the note cites [ST20, Proposition 21] in both cases). Otherwise `D` has two runs and both nonempty arcs have even length; flipping one of them gives the only special edge other than `{V, W}`, and Lemma 5.1 applies with `c` the run of one element."

**2. SHOULD-FIX. README lines 47-49 (also lines 76 and 97), `SGCrit/Spec2.lean` lines 9, 13, 29 and 35, and `SGCrit/Five.lean` line 15: the numbering used for [ST20] is not stated.**
- *Problem.* The note's bibliography says that the "numbering of results follows arXiv:1912.03724v1". The README cites only the journal version (Acta Math. Hungar. 161 (2020)), with "Theorem 20", and the Lean files say "[ST20, Theorem 20]" and "[ST20, Proposition 21]" without identifying [ST20].
  - `premise_ST20` is the one unproved input specific to Theorem 1.2. If the journal numbering differs, a reader checking that input would look up the wrong result.
  - I could not check whether the two numberings differ, because no external lookup was allowed.
- *Fix.*
  - README line 48: after the journal reference, add "; results are numbered as in arXiv:1912.03724v1, as in the note".
  - Add a line to the module docstring of `Spec2.lean` that identifies [ST20] in the same way.

**3. NIT. `SGCrit/Five.lean` lines 19-20: "covers the same edges" is vague.**
- *Problem.* The two splits correspond only in the sense that both are exhaustive; their subcases differ (see C).
- *Fix.* Use the README's wording (lines 91-95): "The note splits this case by the regularity of `V` and `W`. The split by the parities of the arcs is also exhaustive: it uses Theorem 1.1 only when all three arcs are even, and Lemma 5.1 otherwise, including some cases where `V` or `W` is regular. When neither end is regular, the two odd arcs are the note's `{w}` and `{v}`."

**4. NIT. `SGCrit/Spec2.lean` lines 9-12 and 29-30, and README lines 21-23: the docstrings do not link `Interlacing` to the note's definition.**
- *Problem.* The note says "the elements of X and Y alternate along C_n". The code uses the "between any two elements" form. The two are equivalent for the ends of an edge (proof in A), but the docstrings do not say so, and the equivalence is not proved in Lean.
- *Fix.* Add: "For the two ends of an edge (`|X| = |Y| = k`) this says that the elements of `X` and `Y` alternate along `C_n`, which is how the note states it. Each of the `k` open arcs between cyclically consecutive elements of `X` contains an element of `Y`, hence exactly one."

**5. NIT. `SGCrit/Spec2.lean` lines 58-60 and 69-70, and README lines 38-40: the docstrings do not mention two features of the formal statement of Lemma 5.1.**
- *Problem.*
  - (a) The formal hypothesis is "every special edge is {V,W} or {X,Y}". It allows {X,Y} = {V,W}, so the statement slightly generalises the lemma (harmlessly; see A). The docstring says "the only special edge other than {V, W}".
  - (b) c - 1 ∈ Y is written as `∀ x, cycSucc x = c → x ∈ Y`.
- *Fix.* Add: "Formally, every special edge is `{V, W}` or `{X, Y}`. This also allows `{X, Y} = {V, W}`, so the statement slightly generalises the lemma. `c - 1 ∈ Y` is written as: every `x` with `cycSucc x = c` lies in `Y`."

**6. NIT. README lines 87-88: the classification sentence leaves out a case.**
- *Problem.* "Every special edge agrees with `V` on all components, on none, or on all but exactly one" leaves out "on exactly one". That case covers three of the eight patterns. `Norm5.classify` includes it ("in either sense").
- *Fix.* "Each end of a special edge agrees with `V` on all components, on none, on all but exactly one, or on exactly one (`Norm5.classify`)."

**7. NIT. README lines 3-4 and 34-37: the README does not say that the "only if" direction of Theorem 1.2 is the named input itself.**
- *Problem.* The "only if" direction is `premise_ST20 (2k+3) k` itself, in contrapositive form (`Five.lean:611-613`). Lean adds nothing to it beyond restating it. The README says that this direction "uses only" that input, and its first sentence speaks of a "formalization of Theorems 1.1 and 1.2" without mentioning named inputs. This is faithful to the note, which cites [ST20, Theorem 20] for this direction, but it should be explicit.
- *Fix.*
  - Lines 36-37: "The "only if" direction is the named input `premise_ST20 (2k+3) k` itself (in contrapositive form), as in the note, which cites [ST20, Theorem 20] for it. The "if" direction uses only `premise_LS (2k+3) k`."
  - Line 3: add "relative to named inputs for the results it cites from the literature".

**8. NIT. `SGCrit/Five.lean` lines 6 and 70, and README line 86: mixed index conventions.**
- *Problem.* `Five.lean` writes `D = [n] \ (V ∪ W)` with 0-based elements ({0, a, b}), but `Spec.lean` reserves `[n]` for the note's {1, ..., n}. The README's "D = {1, a, b} (in the note's numbering)" uses a and b one larger than `Norm5.a` and `Norm5.b`.
- *Fix.* Write `D = Fin n \ (V ∪ W)` in `Five.lean`. In the README, add "(in Lean `{0, a, b}`, with `a` and `b` one smaller)".

**9. NIT. `SGCrit/Five.lean` line 478: the docstring of `exists_norm` mentions a rotation that the theorem does not perform.**
- *Problem.* The docstring says "After rotating, ...". The theorem does not rotate; it assumes 0 ∉ V ∪ W and n - 1 ∈ V ∪ W.
- *Fix.* "If `0 ∈ D` and `n - 1 ∉ D`, then `D = {0, a, b}` with `0 < a < b ≤ n - 2`."

**10. NIT. `SGCrit.lean` line 8: the root module docstring is out of date.**
- *Problem.* "The statements are in `SGCrit.Spec`" has not been true since `Spec2` was added; the next sentence says so.
- *Fix.* "The statements of Theorem 1.1 are in `SGCrit.Spec`; ..."

**11. NIT (process). README lines 104-107: the release needs one full build.**
- *Problem.* The recorded compiler output for the current files comes from two development runs.
  - Log A compiled every file. Arc failed, and so did the three files after it. Its Lemma51 was an older version, with deprecation warnings.
  - Log B recompiled the five changed files against log A's `.olean` files.

  The checksums are consistent, so this is enough for this review. But the README describes a single build in dependency order with no errors and no warnings.
- *Fix.*
  - Produce the release's `build_final/` from one clean run of the frozen file set, and take the axiom output from that run.
  - Optionally, explain "waves" (line 107), for example "groups of files compiled in parallel".

## Verdict

**SOUND WITH FIXES.**
- **Statements.** The new statements in `SGCrit/Spec2.lean` say what the note says. `Interlacing` is equivalent to alternation for the ends of an edge. `premise_ST20` is never stronger than [ST20, Theorem 20] as the note states it, including when k = 0 or k = 1, so `thm12` is not vacuous. The formal Lemma 5.1 is a harmless generalisation.
- **Proofs.** They are sound as mathematical arguments, including the two deviations from the note (the basic colouring instead of [ST20, Proposition 21], and the split by parities instead of by regularity).
- **Named inputs.** They are used exactly as claimed.
- **Axioms.** The axiom output is standard.
- **Fixes.** All findings concern documentation and process; none is BLOCKING. Findings 1 and 2 should be fixed before release.
