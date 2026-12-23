# Verification summary

| Check | Result |
|---|---|
| Forbidden tokens (`sorry`, `admit`, `native_decide`, `axiom`) in the 15 Lean files | 0 |
| Final build `build_final`: modules with exit code 0 | 15/15 |
| Compiler output (errors or warnings) of the 14 library modules | none |
| `#print axioms` lines of `AxiomsCheck/SGCritAxioms.lean` within `[propext, Classical.choice, Quot.sound]` | 12/12 |
| Lean files whose SHA-256 equals the hash recorded by the build | 15/15 |
| Files of version 1 (other than `SGCrit.lean` and the axiom check) unchanged | 11/11 |

## Lean sources (3308 lines)

| File | Lines | SHA-256 |
|---|---:|---|
| `lean/SGCrit/Spec.lean` | 72 | `8afebd3c340c5df6f4e3bda7fb66440d2914005bc6c6111280345d5d9b5c821a` |
| `lean/SGCrit/Basic.lean` | 143 | `c0faea480b33914ae61a5728de6aa7ae08c1c1c90e0151880a8f8a9ea9b1e645` |
| `lean/SGCrit/Spec2.lean` (new in version 2) | 89 | `dde249f8c566d788b3ab2d2b44c3f1b40609d195887dacb1ebb07efcf96422e3` |
| `lean/SGCrit/Structure.lean` | 247 | `8fc4419e758fb7cb3c43d2cdf07168ce61f143b7465851f192eee3c531f97b8c` |
| `lean/SGCrit/Count.lean` | 117 | `b5eb1b2f14eeae882804dc397cb001a60540a340ad912d52463963b4a9a4b44d` |
| `lean/SGCrit/Key.lean` | 517 | `3ed48d628b34b8d97783779bd0792057343a4e58bb55c33d427a1ebaed93a484` |
| `lean/SGCrit/Special.lean` | 293 | `0002e999fc15cedda6cdfc2fff9979f4a4d4ada53954713154770fd562b65bfd` |
| `lean/SGCrit/Colouring.lean` | 154 | `7d27cb579454ffc1c3517a5d2ec1f0f440942b94a1e9238254759f9e5a30ed9d` |
| `lean/SGCrit/Example.lean` | 42 | `8551a9f7a39aa7c49ec1843ebcde668d76fb5307bf0d7788dbd047942c505214` |
| `lean/SGCrit/Main.lean` | 121 | `bd858153d03c6ae8b1d9dfb7991ad18e226213dbe5f18ce762978e92149539c6` |
| `lean/SGCrit/Lemma51.lean` (new in version 2) | 298 | `ae041aef51e8a72457cf7fa5b3238ac7b4dd24cfe9296daa772766e1d078b55d` |
| `lean/SGCrit/Arc.lean` (new in version 2) | 559 | `8cb4b083c2c4b50070d2139f4c5a663a0f73d632cc90314aa4f5931cde820d4f` |
| `lean/SGCrit/Five.lean` (new in version 2) | 626 | `cee3d8860faa2e2f8c6db4e4274bfd936ec9c57b30c5ac16d07a1e319b989698` |
| `lean/SGCrit.lean` (extended in version 2) | 14 | `aa7b45d4079bfeaa7d80be03be3b5b06b4b2439bb35d74f7dab0c630eeaa6ae8` |
| `lean/AxiomsCheck/SGCritAxioms.lean` (extended in version 2) | 16 | `69ffe219423f79be9f099c1fffc4be1cba73dee1a6cdd361b7d6dc96fb86008b` |

## Build configuration

| File | SHA-256 |
|---|---|
| `lean/lakefile.toml` | `ff95dab9ba60dcfad1a263599a4efac3c0843c873a8d57f5156a9c959e383ce4` |
| `lean/lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
