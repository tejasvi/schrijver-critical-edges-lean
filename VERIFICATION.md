# Verification summary

| Check | Result |
|---|---|
| Forbidden tokens (`sorry`, `admit`, `native_decide`, `axiom`) in the 36 Lean files | 0 |
| Final build `build_final`: modules with exit code 0 | 36/36 |
| Compiler output (errors or warnings) of the 35 library modules | none |
| `#print axioms` lines of `AxiomsCheck/SGCritAxioms.lean` within `[propext, Classical.choice, Quot.sound]` | 31/31 |
| Lean files whose SHA-256 equals the hash recorded by the build | 36/36 |
| Files of version 3 (other than `SGCrit.lean` and the axiom check) unchanged | 26/26 |

## Lean sources (8513 lines)

| File | Lines | SHA-256 |
|---|---:|---|
| `lean/SGCrit/Spec.lean` | 72 | `8afebd3c340c5df6f4e3bda7fb66440d2914005bc6c6111280345d5d9b5c821a` |
| `lean/SGCrit/GaleSign.lean` (new in version 4) | 159 | `b5c70692d2ad64677e1464351898e1cec1c2f38145ef6bc3066df896c63ccddc` |
| `lean/SGCrit/Basic.lean` | 143 | `c0faea480b33914ae61a5728de6aa7ae08c1c1c90e0151880a8f8a9ea9b1e645` |
| `lean/SGCrit/Spec2.lean` | 89 | `dde249f8c566d788b3ab2d2b44c3f1b40609d195887dacb1ebb07efcf96422e3` |
| `lean/SGCrit/Structure.lean` | 247 | `8fc4419e758fb7cb3c43d2cdf07168ce61f143b7465851f192eee3c531f97b8c` |
| `lean/SGCrit/Spec3.lean` | 73 | `811c21fae2c3d12995d3246b4b1a94f68b250b6fac17483f611de4c02ee903c3` |
| `lean/SGCrit/Count.lean` | 117 | `b5eb1b2f14eeae882804dc397cb001a60540a340ad912d52463963b4a9a4b44d` |
| `lean/SGCrit/Spec4.lean` (new in version 4) | 112 | `135a5190535ae37c0240e2437fa63aa8d045c84548a5dbf11ef7224c6f8ef1ee` |
| `lean/SGCrit/Key.lean` | 517 | `3ed48d628b34b8d97783779bd0792057343a4e58bb55c33d427a1ebaed93a484` |
| `lean/SGCrit/Spec5.lean` (new in version 4) | 108 | `63d9b3d4c82f9ed9b795a94806fdb7e4691bbe180c31d55ad0cc4594535a8aaa` |
| `lean/SGCrit/Special.lean` | 293 | `0002e999fc15cedda6cdfc2fff9979f4a4d4ada53954713154770fd562b65bfd` |
| `lean/SGCrit/Colouring.lean` | 154 | `7d27cb579454ffc1c3517a5d2ec1f0f440942b94a1e9238254759f9e5a30ed9d` |
| `lean/SGCrit/Example.lean` | 42 | `8551a9f7a39aa7c49ec1843ebcde668d76fb5307bf0d7788dbd047942c505214` |
| `lean/SGCrit/Main.lean` | 121 | `bd858153d03c6ae8b1d9dfb7991ad18e226213dbe5f18ce762978e92149539c6` |
| `lean/SGCrit/Lemma51.lean` | 298 | `ae041aef51e8a72457cf7fa5b3238ac7b4dd24cfe9296daa772766e1d078b55d` |
| `lean/SGCrit/Arc.lean` | 559 | `8cb4b083c2c4b50070d2139f4c5a663a0f73d632cc90314aa4f5931cde820d4f` |
| `lean/SGCrit/Lemma61.lean` | 233 | `b1cbcb4665220118d6656a6cdc4eaebb136d75f7c2337faf49a51ab7d67feafa` |
| `lean/SGCrit/Five.lean` | 626 | `cee3d8860faa2e2f8c6db4e4274bfd936ec9c57b30c5ac16d07a1e319b989698` |
| `lean/SGCrit/GaleComb.lean` (new in version 4) | 325 | `ac36cfc9ba928ce5b2195c6daf574da4bc7827968de69eaca09b152474005674` |
| `lean/SGCrit/Lemma61Gen.lean` (new in version 4) | 212 | `90974f41f6d6cc6d6b7e532f3188fc2b09a2b3d89682b0946302cb1d23d74174` |
| `lean/SGCrit/Arc6.lean` | 137 | `3be40b7811574b86d438e1437861e087bc030d011381d1991ed3ad7cf78eed67` |
| `lean/SGCrit/Gale.lean` (new in version 4) | 316 | `d08ac8c532838c72f5b3f808f005ff8702da26c8501c161f89dd7c5c5c0e1765` |
| `lean/SGCrit/Six.lean` | 412 | `4d45b3b99b968eca0bcc41f25565455a88bb93d83f20afa954ab2d1b551ce55e` |
| `lean/SGCrit/Lemma62.lean` | 481 | `a03db0667464e235c08dc67156afbde72e09b700984b9c39f9b59e9515cdaa26` |
| `lean/SGCrit/BorsukHom.lean` (new in version 4) | 209 | `2a07bd892f3b46b60fc8bf1af7bbb67b1ab0c0d0fe8b7a4a7e83487cd5a27764` |
| `lean/SGCrit/SixTools.lean` | 361 | `9e38fb587e58c98e8ac526c7675b5a473b9be270d9347b54a494ce96377285d4` |
| `lean/SGCrit/Lemma62Gen.lean` (new in version 4) | 143 | `ef06fe962f196e3baaa44c7c0272f718d2bb9d15b880d9554123ab375788ea32` |
| `lean/SGCrit/SixA.lean` | 296 | `de0a9878df8889e92cf256caf45a7cfd1a1360096919a9a2a39cca4d11e42297` |
| `lean/SGCrit/SixB.lean` | 292 | `9794fdb99122d1e9ca18c8213be75949ff693b2f5946b36422148374bff5ead8` |
| `lean/SGCrit/SixC.lean` | 236 | `80ab747a974e6ec7fb36fb15713e186fafb75aeb35add63ea13630eec7ee504e` |
| `lean/SGCrit/SixD.lean` | 463 | `269c4172979b6b5fb74f76d056603f99885fc0778d469f1297706718439c6b77` |
| `lean/SGCrit/SixE.lean` | 331 | `fac739510ddcf8e85758a59dfc7b180214397992f5a2931a5811db01f5d04dca` |
| `lean/SGCrit/FromBU.lean` (new in version 4) | 155 | `7a46684213039f0bb2a131584d203fe144cc891120b851b14e2a98bd9c2579f7` |
| `lean/SGCrit/Example124.lean` (new in version 4) | 114 | `d73d26488ad8996802dd8b26d85c5672fa0dbe0e00d22ddafa5bc1e56f7887ef` |
| `lean/SGCrit.lean` (extended in version 4) | 32 | `9c06642375e343b74886c8036f37b13325993c8718d6877a9462e9c29ea6f1f7` |
| `lean/AxiomsCheck/SGCritAxioms.lean` (extended in version 4) | 35 | `b51071195278994dfd441e55d367adc3e77797011743cbf95f60f1b602d90704` |

## Build configuration

| File | SHA-256 |
|---|---|
| `lean/lakefile.toml` | `ff95dab9ba60dcfad1a263599a4efac3c0843c873a8d57f5156a9c959e383ce4` |
| `lean/lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
