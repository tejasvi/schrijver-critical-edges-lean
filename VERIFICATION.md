# Verification summary

| Check | Result |
|---|---|
| Forbidden tokens (`sorry`, `admit`, `native_decide`, `axiom`) in the 315 Lean files | 0 |
| `set_option` lines (all `maxHeartbeats`, in `SGCrit/SixC.lean` and `SGCrit/SixD.lean`, unchanged since version 3) | 5 |
| Final build `build_final`: modules with exit code 0 | 315/315 |
| Compiler output (errors or warnings) of the 314 library modules | none |
| `#print axioms` lines of `AxiomsCheck/SGCritAxioms.lean` within `[propext, Classical.choice, Quot.sound]` | 179/179 |
| Lean files whose SHA-256 equals the hash recorded by the build | 315/315 |
| Files of version 10 unchanged (all except the root module, the axiom check, and documentation in `SGCrit/SpecD.lean` and `SGCrit/SpecI.lean`) | 232/236 |
| New Lean files in version 11 | 79 |

## Lean sources (32555 lines)

| File | Lines | SHA-256 |
|---|---:|---|
| `lean/SGCrit/Spec.lean` | 75 | `62e82817c594baff8c26491c5c4f84f18bceee451f3747e33f69181beb458bb5` |
| `lean/SGCrit/QGXG/Low/Cochain.lean` | 251 | `6ca76f432264f4b53aeedb5e4197873e96fd6d2d76b314b8794beb56a391327c` |
| `lean/SGCrit/Rup.lean` | 203 | `babdb973908793c4e3846a799563e49c152995a5703ba9e57d24256dfe4fd49c` |
| `lean/SGCrit/GaleSign.lean` | 159 | `b5c70692d2ad64677e1464351898e1cec1c2f38145ef6bc3066df896c63ccddc` |
| `lean/SGCrit/Basic.lean` | 143 | `c0faea480b33914ae61a5728de6aa7ae08c1c1c90e0151880a8f8a9ea9b1e645` |
| `lean/SGCrit/Mask.lean` | 85 | `9fb8916a5532204411cb8ec2c88574310aaa510893ed30cbf42400bfda0255a8` |
| `lean/SGCrit/Spec2.lean` | 90 | `8b1d65e06f408938c6c2b096140983ba679ccac65eb2c4a1f96a5c5f366ea814` |
| `lean/SGCrit/D5WGen.lean` | 46 | `ced9dff94f623f2b909a4f4e099bac5b5f7aaeb2e0f61ded5c218d28ea96b03e` |
| `lean/SGCrit/Structure.lean` | 247 | `8fc4419e758fb7cb3c43d2cdf07168ce61f143b7465851f192eee3c531f97b8c` |
| `lean/SGCrit/Cert.lean` | 101 | `5693ff4c1460e3c011a772f44299bbb47e6693b5bc3884d8e4391c9ab0b3e7e5` |
| `lean/SGCrit/Spec3.lean` | 74 | `d7668fc9c81d87e565a52d282488f1fb90a06449f2771e76a0f7996dc19fd3ca` |
| `lean/SGCrit/D5WSteps.lean` | 165 | `d3a79647b28e8381dea2b03ffb2c225a98022c2c47ee7d6a66f17c07af52582d` |
| `lean/SGCrit/Count.lean` | 117 | `b5eb1b2f14eeae882804dc397cb001a60540a340ad912d52463963b4a9a4b44d` |
| `lean/SGCrit/Gen.lean` | 195 | `8d8d0e7823a8c57a93af14987d35b280c741ea3e496b03b71d2c64110f199e44` |
| `lean/SGCrit/Spec4.lean` | 113 | `b5c833bbb249db879a6de50b219b61f407e71856cc703a03150a6d662088377d` |
| `lean/SGCrit/Fan/Chain.lean` | 487 | `f5c454106fe67e2877a6f7e67eaa278693ac482d5bef6894bc8384db9f9e1275` |
| `lean/SGCrit/Key.lean` | 517 | `3ed48d628b34b8d97783779bd0792057343a4e58bb55c33d427a1ebaed93a484` |
| `lean/SGCrit/QGXG/Basic.lean` | 241 | `0a40a4d6ca40a55f01cd319ccbd457a6c881bca890433c081299361466f6b645` |
| `lean/SGCrit/Spec5.lean` | 111 | `778e8eb34b2e39768868cd9969cc3a8179f3ea020f06a735cc266082d3786062` |
| `lean/SGCrit/SpecD.lean` (changed in version 11) | 68 | `3f853ffe87b4490240aea9cc58883b90022497421e788c950af8cfeb71c27bad` |
| `lean/SGCrit/Special.lean` | 293 | `0002e999fc15cedda6cdfc2fff9979f4a4d4ada53954713154770fd562b65bfd` |
| `lean/SGCrit/QGXG/Const.lean` | 160 | `7fa29388df8d15ca659ec817cf5a6c889361360a4b77859c8b416db57fff7c5b` |
| `lean/SGCrit/SpecC.lean` | 58 | `d14ae83d81b218fe17fdd20ae8834776dec4f9764d1bdd2258d2d6080c2dfa11` |
| `lean/SGCrit/SpecE.lean` | 31 | `2b67fd193d70d8ae243e5824519cbb09f724856dcfd478aec4a60f514572e192` |
| `lean/SGCrit/Colouring.lean` | 154 | `7d27cb579454ffc1c3517a5d2ec1f0f440942b94a1e9238254759f9e5a30ed9d` |
| `lean/SGCrit/Example.lean` | 42 | `8551a9f7a39aa7c49ec1843ebcde668d76fb5307bf0d7788dbd047942c505214` |
| `lean/SGCrit/QGXG/Move.lean` | 150 | `e7576a80c6e0f2062122edea5f9c8d9f5554a02404ff11137f91d4a87e001567` |
| `lean/SGCrit/SpecI.lean` (changed in version 11) | 111 | `6b8bc20aab613f00f809d9ca72a8d3692f9fab5f24a1738f1a9924a8e618f9d3` |
| `lean/SGCrit/Main.lean` | 121 | `bd858153d03c6ae8b1d9dfb7991ad18e226213dbe5f18ce762978e92149539c6` |
| `lean/SGCrit/Shape/LongKey.lean` (new in version 11) | 317 | `7ed271d6b8d54f6b8e3c2bab4f892a10bc3d84fcda99814cab65c3f745402fe3` |
| `lean/SGCrit/QGXG/L2.lean` | 224 | `62ec1dc5b908cf3c13a7f1d87db4e0e0634c7d9c42efba7b0d33ec2a74bff8d9` |
| `lean/SGCrit/QGXG/Low/Sign.lean` | 514 | `ffc79b33df01cb89d0145054e4ca0accf6a97b79215d760caed376445dcd5d4c` |
| `lean/SGCrit/Lemma51.lean` | 298 | `ae041aef51e8a72457cf7fa5b3238ac7b4dd24cfe9296daa772766e1d078b55d` |
| `lean/SGCrit/Shape/LongCol.lean` (new in version 11) | 413 | `fa455fcf72db6cc535bf6c06fc05b99c3e98dfb28d71db2b953371c57513acd0` |
| `lean/SGCrit/Ordered/Tucker.lean` | 501 | `0efa5297d35463486971b6a2056752011a7cedd632b561a11d2b9a6ef8676b52` |
| `lean/SGCrit/QGXG/L2b.lean` | 331 | `81e6bcead7c85410197bb676d3d9a8a50e76d9da882c9234387ad04949636441` |
| `lean/SGCrit/Arc.lean` | 559 | `8cb4b083c2c4b50070d2139f4c5a663a0f73d632cc90314aa4f5931cde820d4f` |
| `lean/SGCrit/QGXG/L2c.lean` | 375 | `13b1025694789c0635fb61e4b47fef5f23985d5318653d32b26c7405375ca450` |
| `lean/SGCrit/Lemma61.lean` | 233 | `b1cbcb4665220118d6656a6cdc4eaebb136d75f7c2337faf49a51ab7d67feafa` |
| `lean/SGCrit/Ordered/Fan.lean` | 295 | `97bbbb7f8e13c1b8284d300bed750e8e2f573a5a8d5e7099e599020e0e165d85` |
| `lean/SGCrit/Five.lean` | 626 | `cee3d8860faa2e2f8c6db4e4274bfd936ec9c57b30c5ac16d07a1e319b989698` |
| `lean/SGCrit/D5WCheck.lean` | 28 | `c7aad4b2758d068d0d3bcc65977d625dde32f6b3bdd71da62970e914a236ecb7` |
| `lean/SGCrit/GaleComb.lean` | 325 | `ac36cfc9ba928ce5b2195c6daf574da4bc7827968de69eaca09b152474005674` |
| `lean/SGCrit/QGXG/L3.lean` | 229 | `87d86b3bd107e88e94edbd54382e3b1cc56afd97722b44a8109f02cd95982d83` |
| `lean/SGCrit/Arc6.lean` | 137 | `3be40b7811574b86d438e1437861e087bc030d011381d1991ed3ad7cf78eed67` |
| `lean/SGCrit/Fan/Blocks.lean` | 289 | `4ce75d3a57307bcd82425f060017416f06a1ce02873e3632240c9f0c2ce1e661` |
| `lean/SGCrit/Lemma61Gen.lean` | 212 | `90974f41f6d6cc6d6b7e532f3188fc2b09a2b3d89682b0946302cb1d23d74174` |
| `lean/SGCrit/Cover.lean` | 210 | `8a7ef3a46cad3ffe3fd480adf76f4600be1da7e544b2a3cf23211de7acb5a228` |
| `lean/SGCrit/Lemma62.lean` | 481 | `a03db0667464e235c08dc67156afbde72e09b700984b9c39f9b59e9515cdaa26` |
| `lean/SGCrit/Gale.lean` | 316 | `d08ac8c532838c72f5b3f808f005ff8702da26c8501c161f89dd7c5c5c0e1765` |
| `lean/SGCrit/QGXG/L3b.lean` | 302 | `8676a5533eded9a395642f527d99714bcce58892159e093f2d129c1f2b1a0591` |
| `lean/SGCrit/Six.lean` | 412 | `4d45b3b99b968eca0bcc41f25565455a88bb93d83f20afa954ab2d1b551ce55e` |
| `lean/SGCrit/SixTools.lean` | 361 | `9e38fb587e58c98e8ac526c7675b5a473b9be270d9347b54a494ce96377285d4` |
| `lean/SGCrit/BorsukHom.lean` | 209 | `2a07bd892f3b46b60fc8bf1af7bbb67b1ab0c0d0fe8b7a4a7e83487cd5a27764` |
| `lean/SGCrit/Fan/Bound.lean` | 194 | `e9347f20640cabeb2f870f5987cb6c2316e11f78bbb5975d3b3b0f85e605bae3` |
| `lean/SGCrit/RotEdge.lean` | 43 | `1b091919b722b2ed4d969a2100fc0103fc734be895556b51aee6678e842f1f97` |
| `lean/SGCrit/SixA.lean` | 296 | `de0a9878df8889e92cf256caf45a7cfd1a1360096919a9a2a39cca4d11e42297` |
| `lean/SGCrit/Lemma62Gen.lean` | 143 | `ef06fe962f196e3baaa44c7c0272f718d2bb9d15b880d9554123ab375788ea32` |
| `lean/SGCrit/QGXG/L4a.lean` | 222 | `3818fbf5cdff5995b9df18d24c5170d074eab528447f66b20aab2786f369e66d` |
| `lean/SGCrit/SixB.lean` | 292 | `9794fdb99122d1e9ca18c8213be75949ff693b2f5946b36422148374bff5ead8` |
| `lean/SGCrit/QGXG/KS2.lean` | 342 | `a89362a1575ead3971cef57bd2a2d8048b7f7def588d4414e92c2a0b8d46ba28` |
| `lean/SGCrit/QGXG/L4b.lean` | 114 | `a8a4c7fee54dab13baf58048e060e7f98c81e8682081f187592bdef5f5a52900` |
| `lean/SGCrit/SixC.lean` | 236 | `80ab747a974e6ec7fb36fb15713e186fafb75aeb35add63ea13630eec7ee504e` |
| `lean/SGCrit/QGXG/L4c.lean` | 512 | `9083a4f5e5938b152c8e5acb2bcb66c8cef473eb523a3a37d18641e3b84cc805` |
| `lean/SGCrit/SixD.lean` | 463 | `269c4172979b6b5fb74f76d056603f99885fc0778d469f1297706718439c6b77` |
| `lean/SGCrit/QGXG/Base.lean` | 233 | `5dab58357765bbc98236544ab727422f686f3a44175b9343bfd75cb4dfa66b39` |
| `lean/SGCrit/SixE.lean` | 331 | `fac739510ddcf8e85758a59dfc7b180214397992f5a2931a5811db01f5d04dca` |
| `lean/SGCrit/QGXG/Rec.lean` | 358 | `20203326d3ec20ac410748818f898165c63a7fef58312b7f9f76411b7584a2e9` |
| `lean/SGCrit/FromBU.lean` | 155 | `7a46684213039f0bb2a131584d203fe144cc891120b851b14e2a98bd9c2579f7` |
| `lean/SGCrit/SpecF.lean` | 73 | `d717df6164439e8f9937b8405f42b445be0650d404560fd7dcd9c3c1a13ae03e` |
| `lean/SGCrit/QGXG/Conv.lean` | 645 | `ea11eecba1b481f64aa7838b563950cf674cd00cc2e9ccd268eeb60f893218b7` |
| `lean/SGCrit/Contract.lean` | 423 | `a1daacc9fae3ec85234398d4036fd89ca013fc8bdc7340a33b76b36b7922f6db` |
| `lean/SGCrit/QGXG/ConvRec.lean` | 225 | `9de9eb7e23105f1ac7bdd9615b1d6ee58a144da85895413d20242f2b84992bae` |
| `lean/SGCrit/D5WSem.lean` | 270 | `01514f5b9cba4083542618a1e5a3948e4bf01b2e6eeaa91271c77df26c6c694f` |
| `lean/SGCrit/Example124.lean` | 114 | `bde095b03954955feae0553f2a783ff0f12035ce38c6ed2d450bbdd5ff25b57f` |
| `lean/SGCrit/CorL.lean` | 221 | `8626b0393ad70c4d6d3020d9c138508293ea20c59d3a608b32c640354d0bed20` |
| `lean/SGCrit/D5W.lean` | 33 | `fa1137f60ad0c2d5f3175066481b450a2db591b18d4385dcd2da754a8daa1a36` |
| `lean/SGCrit/QGXG/CoreDown.lean` | 309 | `ba65cc24371714e1ba8981452dd84cda5a1e2ff6ca891102a3909d8ff8ff209f` |
| `lean/SGCrit/QGXG/Thm15.lean` | 110 | `a7e59ab870cc5e4d4020f46fc9eed72855a461c563a6c8da3347c0306d6f525c` |
| `lean/SGCrit/Thresh.lean` | 108 | `d8a2321d07b9bcaca76587afaaa0594405bf1acd8d70cbb8fa19dc9a65ef3da1` |
| `lean/SGCrit/QGXG/Low/Verts.lean` | 403 | `844667a4887105d6bb9d9b048c351f8c92e637b7a8cd9eae55c78aea87f9ee47` |
| `lean/SGCrit/QGXG/Lab.lean` | 97 | `a7a1f13bffaa861490ef040f44486fc437143ba01d19bbc79c8e82b72b2d1ec8` |
| `lean/SGCrit/SpecG.lean` | 44 | `90cd29bce91ecb7c238876be0797e62c3717bd5ba0140554c01f1df00ec9e751` |
| `lean/SGCrit/RotMask.lean` | 150 | `fbf21e21ea76836dc522d45b61fe90d1d0369f24588c1c85100dd55ce7840111` |
| `lean/SGCrit/D5/V3.lean` | 16 | `19c4b3493d4c6adf5933622d85ee22bd9a055c40eb567c429916f791a320c163` |
| `lean/SGCrit/D5/V4.lean` | 16 | `1c82150b702ed0054f200e301fc12117ba2a6b833d428728e4c9b5215cdd6a3e` |
| `lean/SGCrit/D5/V5.lean` | 16 | `e03c7ae434970d7c4f182b4548c1654ce2571e8d882f5690e21d42ffe2aed142` |
| `lean/SGCrit/D6/V4.lean` | 16 | `3f077693a0a9f8628433e93c16d2825621f14c66daa09f3df03ec97773beaf84` |
| `lean/SGCrit/CovChunks.lean` | 16 | `6c681ec4484a5c9c65f5a6e0a5f4d749f2a6b78ed609be8494759a1b8ab23580` |
| `lean/SGCrit/QGXG/Thm15KS2.lean` | 58 | `cda038686c6685e66568e0e4e20a734e86e20ba96a7000f78eb09229c39b86f4` |
| `lean/SGCrit/SpecH.lean` | 64 | `e075fc5c8f28bf8503bb09a7a26a06469c1d93b77190dcdb2d5067d80703de2a` |
| `lean/SGCrit/D6/C4o.lean` | 28 | `0bd267b590a9547d748abdc6e92f79c2fd9bc19a7a7b8545dbf7dd7eaa298ca3` |
| `lean/SGCrit/D6/C4g.lean` | 27 | `7122813ed862b15306365a2a99381af20df6fb9ca3786bca13828166c6f2bad1` |
| `lean/SGCrit/D6/C4h.lean` | 28 | `94a415ca5c34dc102f4e38701cae8dc78878b77685594acd4532a66841899358` |
| `lean/SGCrit/D6/C4n.lean` | 28 | `91d4b5cac79f0768152f3d721680ade946e07201021c68a18c3db06e339a06fa` |
| `lean/SGCrit/D6/C4i.lean` | 28 | `5a85dc8feb67c85edc19b9d791c9d3ed27f2d7793c506b8d93178d7216d25237` |
| `lean/SGCrit/D6/C4j.lean` | 28 | `c076a79556d79aba204ff988f703540825efff35447a96b4602e2da91272130b` |
| `lean/SGCrit/D6/C4k.lean` | 28 | `4133f70e230bbcbc18bf4eabcfd91650b8ae125e698328ced213b53f3f948156` |
| `lean/SGCrit/D6/C4a.lean` | 21 | `9d8086a7325335ba01c36ee3dd5298914a1022a7be5376ba6aed843d49647ea2` |
| `lean/SGCrit/D6/C4b.lean` | 21 | `c4db7a462fb8a426fb1306826cb2330d58fdbd1907d335c4db0df1b065cf2c13` |
| `lean/SGCrit/D6/C4f.lean` | 23 | `7e51deb40dacaf75b37e078b7a8dcabb6a3306b357d53eede89ad10685d6b924` |
| `lean/SGCrit/D6/C4e.lean` | 22 | `4f233eba615a19cec488fb2b9b5fee25c5f018ae51c96f503ab6ccd047e9ed7d` |
| `lean/SGCrit/D6/C4c.lean` | 22 | `e8b67392248e6890fb651fbe7446192f66535ffbcde94ed7ed293c168f1510d5` |
| `lean/SGCrit/D6/C4p.lean` | 28 | `60b9015281fb7bfd18e4af9ee0e3217be1c64f6feb2ceeb426a776aadd9c43cc` |
| `lean/SGCrit/D6/C4l.lean` | 28 | `15b92f2105f803eda34b07aff8c6f843013baff7032f0c65b540d3c7bbf04c9f` |
| `lean/SGCrit/D6/C4d.lean` | 21 | `e9b4efc63e44543d02c687df8d07a952f132cf5513131174d0bc97f4841bfc0a` |
| `lean/SGCrit/D6/C4m.lean` | 28 | `520f336d43887f0eb6ec3825c35a352359766a72ea3c51c682c6b6c7be4d1d72` |
| `lean/SGCrit/D5/C3a.lean` | 54 | `6f1f4af8712f5a5e61dad8ad55202efd56ca3664ee7e9105396e532e550db1ad` |
| `lean/SGCrit/D5/C3b.lean` | 54 | `26f1edb3f51088f5a7a0dbb32d1a4b7cf1194cf52329f23659d24975ac39c514` |
| `lean/SGCrit/QGXG/Low/Rec.lean` | 350 | `48b2551fca1701441601377dfcaa4783a15c0bf34d112b50b352f356f65af1f6` |
| `lean/SGCrit/D6/V5.lean` | 16 | `64d8a18d2188d6e3122a73a75b8430c0d9e93c20813e2eab45004c6b1cb6e181` |
| `lean/SGCrit/QGXG/Col.lean` | 310 | `f97b112266f94f40618836be12dfb838239dfd9ab8f9078ffbd7e0589b31b4ca` |
| `lean/SGCrit/QGXG/Low/Bd.lean` | 192 | `3c905ec788365b053c01f2d33e28d15ebced139d3ca13da66b7d02d5fafa1a13` |
| `lean/SGCrit/SmallReg.lean` | 113 | `58c11389b83328be046617f9dd2633d82a8295a9e62dc73a8e5413fa2ed436bf` |
| `lean/SGCrit/D7/V6.lean` | 67 | `37f6fa8aedf8be838787a4c8f05fe6c510dcd0d038b3fcb06d1ed357da8a4d3d` |
| `lean/SGCrit/D5/C3e.lean` | 54 | `1ced73e43c862ef7ad1161edb49ce1b9e4e2509b193dc0252280d14d42a50c7e` |
| `lean/SGCrit/D5/C4a.lean` | 24 | `69285c42e5fb0fb9acd5bcc27714e10895b9f551c9faae3e97ec82fa1290d591` |
| `lean/SGCrit/QGXG/ColInd.lean` | 463 | `2a06058f823e423fd5053e54da2df317ec09d6437e10b839352e5265573e60b1` |
| `lean/SGCrit/D6/C5d.lean` | 21 | `939ad8bcf3e5833c3c6afb82837badf6e4079740913c0d39924acba36fa28f96` |
| `lean/SGCrit/D6/C5b.lean` | 21 | `74febe63def0336a320a4502a54fb7213b1644d1e644d3541e85207cce31f990` |
| `lean/SGCrit/D6/C5c.lean` | 20 | `20343a6fb975f00c13978f4c18d0d5857dc142fdc326a483cd06cb7f1a6fb072` |
| `lean/SGCrit/D6/C5a.lean` | 21 | `e408c8e7a79531df5fed1604cf033f0bc4454ab2aad4b9d034bfb5369e1b805a` |
| `lean/SGCrit/D6/Cov4.lean` | 31 | `b7c5a2a7fbe48bd7f8f116d309dc5cfcd9911987d238cef4972e67b171bebe96` |
| `lean/SGCrit/D7/V4.lean` | 43 | `5365df1d911009fbc06d9f5ab1b7d4769a1b46b0a822357d19436539367ecf38` |
| `lean/SGCrit/QGXG/Low/Bound.lean` | 90 | `035a8fb020510b96421b9ed59f2123649bcb17cb893935682c9278b27b599fe8` |
| `lean/SGCrit/SpecJ.lean` | 53 | `193887f147fd076689c5c77127719d8bffce2f001eae4de781bb7fb3bc96b588` |
| `lean/SGCrit/QGXG/Thm15Rec.lean` | 34 | `9593617285a0eff7d190c2f8a3ce74420d7d38208519465a81e6c64b35a67388` |
| `lean/SGCrit/D7/C6b.lean` | 13 | `6b5d595af0cc9407d3f62d183c312b71fa58707cd6eba913b82b330e656a2771` |
| `lean/SGCrit/D7/C6a.lean` | 13 | `5da273f34e68b7c9112a91d30384f7030f485f09b5a9580f0636e5a79bd3d72b` |
| `lean/SGCrit/D7/C4ao.lean` | 22 | `076b731bb09cf18252c16be6e6d0e34c5705c1352a9fcd24670f67d1362f841f` |
| `lean/SGCrit/D7/C4ai.lean` | 22 | `48d72768834ce86ed41e3072cf3c7308cd0b61c5e4e228f2d1dbc278b829afa3` |
| `lean/SGCrit/D7/C4ak.lean` | 22 | `9692703e49c7f7d3e406fc1d4db4d30fcf519a5ef680619eae7461244b07faf1` |
| `lean/SGCrit/SpecK.lean` | 57 | `633fd20bec884782f85a1c0b1a865de00d73d07e19b338be57d8f594b20a9839` |
| `lean/SGCrit/D7/C4be.lean` | 22 | `64f80da81d0531caeb34d9145acbb93161c2fbd7d9b65be90e746307184fd091` |
| `lean/SGCrit/D7/C4am.lean` | 22 | `affccde7934ccab8d7560c461b2283200eaf891eed144e53023c630b1e22a845` |
| `lean/SGCrit/D7/C4ay.lean` | 22 | `e7961708465b0da272f8cc3f9bdca051e0cc7af82249eb7c1d05fa1e9a59dcf0` |
| `lean/SGCrit/QGXG/Crit.lean` | 54 | `e1449279e4b180a404f30da499cb6108dcc30d1822cdb6208db8fb0a043ef271` |
| `lean/SGCrit/D7/C4bm.lean` | 22 | `1f96a31b0ed7dfe0d965341ccc45c84f424b435ba8e505dff506318482c1fabe` |
| `lean/SGCrit/D7/C4aa.lean` | 22 | `b23d7dee777afa02f9b0055ebea29f13bbeb5bed0874b9a6e478782a1b33532e` |
| `lean/SGCrit/D7/C4ac.lean` | 22 | `161c2ad24c620e3afba1d9798f5092107985da95c7d8baa72909a3ae0382303c` |
| `lean/SGCrit/QGXG/CritAll.lean` | 71 | `643f1304cb6ca50aa2111e0e6be4e89429c7ee01483da4ba77d294120ac450a9` |
| `lean/SGCrit/D7/C4bl.lean` | 22 | `c8ecee2084430600cc3c62993f2dd624736402a8ce1065583c263bfecb770484` |
| `lean/SGCrit/D7/C4ae.lean` | 22 | `f2b16bb3f5bea0935b6e3ae42fcf539d03f6698ec3c845b872e8febbd214126c` |
| `lean/SGCrit/D7/C4aj.lean` | 22 | `dbc46ce15ed982b96c15e3406479c5f43b48d85abc8152637324642597afb74e` |
| `lean/SGCrit/SpecL.lean` | 99 | `d1ddc10a7e61d0c2dc8bfb14faae7fb3d895c5f6362eb1e5f120dad48a7bd4ce` |
| `lean/SGCrit/D7/C4bk.lean` | 22 | `678d360f7da160895e4e539a47864982cfa018f95473f939cc047e82360c5a92` |
| `lean/SGCrit/D7/C4ap.lean` | 22 | `cfbd1f76f7e3a144de0b32cb66a552916b648146f1a08e5f7a75d9bd7aa2db6c` |
| `lean/SGCrit/D7/C4at.lean` | 22 | `77df8136db655de6853c38a7a82b2b169897317d5d1352763404b2a36d112a99` |
| `lean/SGCrit/D7/C4bg.lean` | 22 | `179b7d0976a029dbdd66e3bf6d2ad6fd4c21d6235444040475a8f3e826ac4cc5` |
| `lean/SGCrit/D7/C4au.lean` | 22 | `19924b950f5e79a79160a340799b1589d4e9e964bafcb568e18d4237fcc5cf6a` |
| `lean/SGCrit/D7/C4aw.lean` | 22 | `225a135be9cd9e0b9be93883b885b89d08d044b51e51baf9cd0afb02ed2b4f41` |
| `lean/SGCrit/D7/C4az.lean` | 22 | `79591567861a79f235a05744ccc151a783487ea35282c3cb11397aa3e71fb823` |
| `lean/SGCrit/D5/C3f.lean` | 55 | `ae72d74dcafc4c2c68dde0ef72ae0aa2c8060ed37b630f620a1faef47dd6e0f7` |
| `lean/SGCrit/D7/C4aq.lean` | 22 | `bf2cf749a156f53e4eb569b164fef5f39087463600605868dce50613ca37b293` |
| `lean/SGCrit/D7/C4bo.lean` | 22 | `5e571c1229abb8b39598dc2d702b5c3bf597c0c4da5eb858583a4096737519ec` |
| `lean/SGCrit/D7/C4as.lean` | 22 | `7ae0472d37825c30624e001b5760228f0a9bc3d6d897603eb74f826ba42e086d` |
| `lean/SGCrit/D7/C4av.lean` | 22 | `1e850cb83961759b7897315e919a46e882ad60eafe06a7e933011d3e1cb0b62f` |
| `lean/SGCrit/D7/C4bn.lean` | 22 | `5d0d16e9dfe15d21ff3db0558d97bf82cea82b9100f1da5e89061633b0307e55` |
| `lean/SGCrit/D7/C4ba.lean` | 22 | `331d4f997f6180f2bd17a9c5d593e99a1912d79423895c8417f7a40ccd00952f` |
| `lean/SGCrit/D7/C4bb.lean` | 22 | `9b3559d64e0f15f1ff8a1bb19109c001ecc3d35cd3a21dfd6b5e8e7dd37cead7` |
| `lean/SGCrit/D7/C4bj.lean` | 22 | `e9f38043ee827b271f01d39ccedef9552193cda210c25fa6d86021643ab9a147` |
| `lean/SGCrit/D7/C4bc.lean` | 22 | `51b871e12034e441a44848f7fcc790fb7ebd0264d611559d5372afc3858aadfc` |
| `lean/SGCrit/D7/C4bf.lean` | 22 | `43c7539112cb0a4083673211a3c046cf78b0f594ff8eb38eecaf808d2bf2e6ba` |
| `lean/SGCrit/D7/C4bi.lean` | 22 | `2eb6e2f9528ed33ec6c73ea90fc83686787c4a1afaa8b929c02782b8cc19ac01` |
| `lean/SGCrit/D7/C4bh.lean` | 22 | `173edf177e32f5e9c1e7c8f09f07080cf98cd5ae6d5b11444501c7f7abef22f4` |
| `lean/SGCrit/D7/C4ag.lean` | 22 | `381105173bab3ef04f21160cfd4cfa1bb2aafc0e3f9e1e8513c6f045cbbb1208` |
| `lean/SGCrit/Shape/Word.lean` (new in version 11) | 513 | `7bf786da5bdcf1331b67722d69972eab75e4f5d0ca1fde2883b28dd4884aa532` |
| `lean/SGCrit/D7/V5.lean` | 31 | `944cd2dc64d79663c87f583c958ea870cc1f47c6fde168f4bdef95e766b167df` |
| `lean/SGCrit/Ordered/Word.lean` | 327 | `0c67892e678889d9ff9be70157123c34df71c7f7692e3e7a72ce52d6a55571c5` |
| `lean/SGCrit/D5/C3c.lean` | 54 | `15a4883b4ab6fd495acfd2b0e160db83e34e5bf782bc995a6024da55615ed3b8` |
| `lean/SGCrit/D7/C4bd.lean` | 22 | `606060ef1faf4624eb735a80d1567cb32238ea6dc6ba911dc44809a37b243da2` |
| `lean/SGCrit/D7/C4al.lean` | 21 | `2bdcf38e7d1a86eee85ee8da17089f87818209a3b50b6584a73987afb94d74f2` |
| `lean/SGCrit/D7/C4ar.lean` | 22 | `09693375b2f57c27d9f91fb33d677f99a35f1e84ea303010390ff25f1946573c` |
| `lean/SGCrit/D7/C4bp.lean` | 22 | `3fbfc92572c7aec86288845c4e5ea1f922ea4073b14c16a10184216cfff6261c` |
| `lean/SGCrit/D7/C4ab.lean` | 22 | `9ca984f5170770cbf58ca048d3f7e70a7360f1f555bc553e93f0f555ef873d58` |
| `lean/SGCrit/D7/C4ad.lean` | 22 | `bdcf21ddda6122a41b04c6166cb7cbf55f7f33df4b0ee749e5fb4ce31511ba29` |
| `lean/SGCrit/D7/C4ax.lean` | 22 | `7ca43238198a3349ea57492404d4e8a7f4637fef47af652c4f302dad1dac5eab` |
| `lean/SGCrit/D7/C4ah.lean` | 22 | `a3a94e5acdf5bc6b2e4db22970b7633a95660d62a94101d1f19864b4a767a885` |
| `lean/SGCrit/D7/C4bq.lean` | 22 | `9ea8ec59fcd952013be0640a06308a390aa5bcf2d38b97b257f6e352ff6136e7` |
| `lean/SGCrit/D7/C4an.lean` | 22 | `07b512cc601cb83094ad16a42773ad1dd3c614e4cb349f967ff823f3aa0147a2` |
| `lean/SGCrit/D5/C4b.lean` | 24 | `07a67b0e462650cab7bca4ce6fc46a805957d7a1d938535f087a221d56c4b340` |
| `lean/SGCrit/D7/C4af.lean` | 22 | `6e9a5b095473f2150645ef70dc8827b8ce92c1e894dad5d78789ba2d12c9a7bd` |
| `lean/SGCrit/Shape/Star.lean` (new in version 11) | 505 | `430e096bbd1dc54ab96a25e5601b4777699f9aa3770e3167714f0738855d494e` |
| `lean/SGCrit/D7/Cov4a.lean` | 51 | `233692e9b0884e065f9e070defd7b15d8dcf4bf402ba12bf0491359322fd60ed` |
| `lean/SGCrit/Ordered/Bound.lean` | 259 | `929654e27cb4a16d3f514d0e29591bd758aece02af4aa3ab9bd9983af98a24e0` |
| `lean/SGCrit/D5/C3d.lean` | 53 | `f3a6c722744a7bc9e0171ea748445d495abd54974bcb7e26c655b557e75fd1e8` |
| `lean/SGCrit/Shape/Cover.lean` (new in version 11) | 251 | `e52ed6675100d948dcaf6aa2fba268b913b4bc61cd50420f37318fb1090fecaf` |
| `lean/SGCrit/Ordered/Zigzag.lean` | 159 | `c178f5baf91b0c5b33f9e4fdd7d0f6a9e45a74f3485318ab0ebf40f84a94f854` |
| `lean/SGCrit/Shape/Table.lean` (new in version 11) | 208 | `3ea150e881b4bba9027e98606ac87dc70035d1a4105ba7c4c8e9a1821b6ce4bc` |
| `lean/SGCrit/Ordered/Ramsey.lean` | 102 | `0019f7b367030762a3bcece8c21f990bc3f01bfb8bd10786bb7370fa797d174d` |
| `lean/SGCrit/D8/V7.lean` (new in version 11) | 46 | `9e3bc8f38351226b8852012745cbadd339f09234b8f4f5febbcb394c7fcb1888` |
| `lean/SGCrit/D7/C5f.lean` | 17 | `91cba96c2359850aae0419f24b7c02f108ee8735e94c02ece64ac0986fd5ea7e` |
| `lean/SGCrit/D7/Cov4f.lean` | 51 | `26c9a558b45566c942d1cd46dfe9bc214dc8b3143afdd9d77bc62c3f218c8192` |
| `lean/SGCrit/D7/C6d.lean` | 13 | `b732aad811e01e0ed10cb6a8b85fc69a7db659acaa46bafd415de156507df1a5` |
| `lean/SGCrit/D7/C6c.lean` | 13 | `204ce83ff77c44da38d864703ade6161ce5b3e32f67e5dc35f256597e71c7c3e` |
| `lean/SGCrit/D8/V5.lean` (new in version 11) | 42 | `23c39919a2cf2a4d6375457b77b1397247c3df662266eb353658c313ade4826d` |
| `lean/SGCrit/D7/C5d.lean` | 16 | `423e397ebc16affc2f2e81d5f1b84290acd422d0530c1771255dcd7f47c22274` |
| `lean/SGCrit/D7/C5a.lean` | 16 | `d186551e32209a50d40517bc0b4089e8b87ad916d6a2461949ffa2245c5f7cb8` |
| `lean/SGCrit/D8/C5c.lean` (new in version 11) | 78 | `22c663c695615523b3bf2880158bd46c566e5487978445de931a562cf344e1e5` |
| `lean/SGCrit/D7/C5e.lean` | 16 | `5ab2dbf7fb95d8cc1dc02a87ae32d98f62c6b22069c919e5ee5ba5dc83c200fb` |
| `lean/SGCrit/D7/C5b.lean` | 15 | `aee63b6c52ab4bc67665f052667e906e0bd5fed4a6359ab5d1d273f7a66c20e3` |
| `lean/SGCrit/D8/C5d.lean` (new in version 11) | 78 | `9353f58ce57515aeeee1f5d83eca1e2d44b3d70bbfd9d092072a0c781314ae10` |
| `lean/SGCrit/D7/C5c.lean` | 15 | `5efc7e514a19cb02b6c970874223270c0806b75c894d61f10ae7fb507630ad0c` |
| `lean/SGCrit/D8/V6.lean` (new in version 11) | 44 | `7afbb13358ec7a4864ddf4d433511e57a3b70c39481fd789abf550e577c75944` |
| `lean/SGCrit/D8/C5e.lean` (new in version 11) | 78 | `0966792599cdb2be2b6290069fe4b8f7743d36ad66199685877a7a35ab557468` |
| `lean/SGCrit/D6/Cov5.lean` | 19 | `3b88e536a3d6b4dadd698fb24007e620fa5d7d101389d4ecafa963943a637557` |
| `lean/SGCrit/D5/Cov.lean` | 27 | `e3d36302ba27fd5398d75421616e206885a72a61509a5c15adb3e0309079d16b` |
| `lean/SGCrit/D7/Cov4d.lean` | 51 | `2170b20ec515feef4d9135956d8dc13fa94519a33d78e19c6e511742c048db2b` |
| `lean/SGCrit/D8/C5f.lean` (new in version 11) | 73 | `821470e1449722eb4dd9736de0e37da9b207f0989caa5738590d9db2ba7ba962` |
| `lean/SGCrit/D7/Cov6i.lean` | 12 | `526a91f659943e56a04dd87bbe85d8d5de9983c91582a42e33fc7e438be7db25` |
| `lean/SGCrit/D7/Cov5e.lean` | 14 | `0391cafa7988012413aa306409030cfb6770fde0a54dcaff21ff6b4adc0956e3` |
| `lean/SGCrit/D7/Cov4h.lean` | 51 | `955cc712c4c6b9db2ba8d8568c7e018e0f0f6622d60a6e99adb0c041bcbb0b60` |
| `lean/SGCrit/D8/C5a.lean` (new in version 11) | 78 | `9c133e947da6edc4774c3a9a2d80cc1efebe0fc59a0c156fad134abb368fb43a` |
| `lean/SGCrit/D7/Cov4e.lean` | 51 | `71a97a16a11dd98858463d6fb914837195346877ccedc72ae3734e1df4df3551` |
| `lean/SGCrit/D8/C5b.lean` (new in version 11) | 78 | `eb14f89030718eef45b00d17b6bd8f7b32b9b5af48ca6b780f923e4d8f5b3936` |
| `lean/SGCrit/D7/Cov6h.lean` | 12 | `a47cca304b5d0b87dede67d59b2a959732e0ee0f7842a6d8ca4da35ff39672d0` |
| `lean/SGCrit/D7/Cov4b.lean` | 51 | `0caeee49eddeee3a179e9be9688ba717ccae38f48d19859c313284594fe7028f` |
| `lean/SGCrit/D7/Cov6g.lean` | 12 | `04e7e734b2f8c4565b3322fafcbb9e5ab884d84aa5a6c936b5bdffb035ebf836` |
| `lean/SGCrit/D7/Cov6b.lean` | 12 | `2cf62f977cacdb0061a41b0af47689b567c235b20c623fab493818cef2bb5183` |
| `lean/SGCrit/D7/Cov6e.lean` | 12 | `30e4b629b6f950ecfcd689e6089e2201d9782cd889e09268f3d0f551219718da` |
| `lean/SGCrit/D8/C6.lean` (new in version 11) | 41 | `707e6673fd0294d4688075e824307dba853511e19df72bd3fa9ed31ac8724750` |
| `lean/SGCrit/D9/V8.lean` (new in version 11) | 54 | `51f15880cde919842a8bb761db2df570c06c3ae6927a963ee217f7cc0801122d` |
| `lean/SGCrit/D7/Cov5c.lean` | 14 | `96b718b6d8a9e95212f4029f7b34f9262eea2aeb5377980cdfc5802878c8a3f4` |
| `lean/SGCrit/D5Thm.lean` | 75 | `b4fb732084c9310c2e55d2c2565989537951005f97e4229bb61c5eacc4405800` |
| `lean/SGCrit/D7/Cov5a.lean` | 14 | `470cd859d55164866cbb6f5fd3403807ff0554c0847a425d4574a5a075f9f0d0` |
| `lean/SGCrit/D8/V4.lean` (new in version 11) | 40 | `2515166348a192dfcef6f148d49ea31342304b8ee721398402e8bbac27d33147` |
| `lean/SGCrit/D7/Cov6a.lean` | 12 | `34477346cd9d775732c06712901037474439b18841c6f06b22ec23515d01e651` |
| `lean/SGCrit/D8/C7.lean` (new in version 11) | 22 | `75571996973ca18c06c0c1c67b82e17b9c535591e4a3d07be8e62440a7b71625` |
| `lean/SGCrit/Ordered/Circular.lean` | 103 | `eba6e8516c557a114077945190233a8572a8b6acebb13bc0d821a051e7f7e7ae` |
| `lean/SGCrit/D7/Cov6f.lean` | 12 | `fb079185c112819379b0c2b9fc97a6eae3d62eea9de5e1923ad81badaf95d714` |
| `lean/SGCrit/D7/Cov6p.lean` | 12 | `0ceaff9eb9ecc609efd90ef05fbf57a2d1b6118bec73e4c49096906caa9f3579` |
| `lean/SGCrit/D7/Cov5d.lean` | 14 | `4cdf73d78635876c15a5a1fb1f94b07474dc90ee5bc08e6167cb3a617266032b` |
| `lean/SGCrit/D7/Cov6c.lean` | 12 | `4774d6743b077e9bd068e5785c7a87eec10fd98b2c73be4879e35452b13b7986` |
| `lean/SGCrit/D8/V3.lean` (new in version 11) | 38 | `7b85476939f0463e2e1421bf9834ce5d6f2179274895116b1461dc6f69f0e799` |
| `lean/SGCrit/D8/C4c.lean` (new in version 11) | 44 | `442f762f1386944dacd7c3a72ae624fb2ee9b276a07636fb6abba85339644615` |
| `lean/SGCrit/D8/V2.lean` (new in version 11) | 36 | `b3c11164bca6a5c8f34f68d2141a02f865dc3ff007e2d57c89a325cc65e98beb` |
| `lean/SGCrit/D9/V1.lean` (new in version 11) | 40 | `2eeccdb795f8b6c89568db240f4aed2df6833c7f8f586de0e24f76c90e1bcee3` |
| `lean/SGCrit/D7/Cov6j.lean` | 12 | `f7b8673ba6ce68617992b9914c1a95279f0b01794701d806ea380f24b7d1100c` |
| `lean/SGCrit/D7/Cov6q.lean` | 12 | `41ffa7d972857d28f97400dd40bb514e61e444a3ad49d39e407c6f549edd67cc` |
| `lean/SGCrit/D7/Cov6n.lean` | 12 | `2571f704a21d81495bd91067827dc24519b314fda635ac9f368bf5742dfc558a` |
| `lean/SGCrit/D7/Cov5b.lean` | 14 | `798762458f14a1632c6ff8e018f51aaab89bafd5841b8225d5e177413062f202` |
| `lean/SGCrit/D7/Cov6d.lean` | 12 | `e901a81982cf8460847ed3fc61d2513917a464b089a7f88e3963220123c25a2b` |
| `lean/SGCrit/D7/Cov6l.lean` | 12 | `d8b4eeb4dd59eb5c45531c1bb958f45707836181f6842103608ecf44ad4c388f` |
| `lean/SGCrit/D7/Cov4g.lean` | 51 | `addd56a4d97ab51ebb4f563c0a9162583383aec8dfd394d93e5bdcd49bbef539` |
| `lean/SGCrit/D8/C4a.lean` (new in version 11) | 78 | `4e42292e169b830bc9051b686aeb49e81ee5a4438e21a83efe8eb0a24e1815eb` |
| `lean/SGCrit/D8/C4b.lean` (new in version 11) | 78 | `a285f18a1104abba5ba00a6cd704cfeb4b59bcfe0abaa488c440cc2e02079fa3` |
| `lean/SGCrit/D7/Cov4i.lean` | 51 | `43df1a38bfb8e40880f41415e125de8b54d39a4ac5d7bf023ed6b93b60578b0a` |
| `lean/SGCrit/D9/C8.lean` (new in version 11) | 22 | `23ec2a687692d00fb2d0b6e062798b1c6981a233ddd92ed434c62730d453bca5` |
| `lean/SGCrit/D7/Cov5.lean` | 29 | `c935060b491fd040c1678dc066c6a1d6d11c1e4db13ea29bcfa15187ee7d3af2` |
| `lean/SGCrit/D8/C3.lean` (new in version 11) | 62 | `4804deaa778990c7306c4702e5dd147580a4d28f81f43456d8fc61beae82e485` |
| `lean/SGCrit/Thm14.lean` | 55 | `f4b000a5ba2f5049e187cda76cf45d57df13ddae219828fc08fc7da1b16143eb` |
| `lean/SGCrit/D8/C2.lean` (new in version 11) | 29 | `a2f79d91465d95ee379208a567d86429167f79f2f682339a918f8c0b677c1df6` |
| `lean/SGCrit/D9/C1.lean` (new in version 11) | 22 | `641d3fd9a090f6346bec74c02b3d8eb7e03825a39dc6d15fded998841580016e` |
| `lean/SGCrit/D7/Cov4c.lean` | 51 | `7b3ce66412374f96dd8419d7c2ad6beaa747269265a39a48e07c72ed6f1d4e64` |
| `lean/SGCrit/D6Thm.lean` | 52 | `7ce5334284e784b286c732a18b5fe01db0fd846b8dec6ed57b1ec88681d7f172` |
| `lean/SGCrit/D7/Cov6m.lean` | 12 | `df85d584b97dbd49fbc39c1fab85b335ba98649deb480dad651b72944b8d419f` |
| `lean/SGCrit/D7/Cov6k.lean` | 12 | `a8660ad09ddc2a8ab1dea249ebc88e2edd3ad919859a3c40a77ce5715436ef1b` |
| `lean/SGCrit/D8/Words.lean` (new in version 11) | 56 | `655cd80782266fa834479c2c694d7de32828dfd7c038f6f46d0aadd3b7f54ae5` |
| `lean/SGCrit/D9/V2.lean` (new in version 11) | 42 | `cd9bd7ef38b9924f02371e0532ad94e6c17d268df0fd34cb0ec14331ca677498` |
| `lean/SGCrit/D9/V3.lean` (new in version 11) | 44 | `252e11bc3363da87dbbcf9b2b2511264fa9abf51915cf500acfab6a55aa71492` |
| `lean/SGCrit/D9/V4.lean` (new in version 11) | 46 | `9906109f8181474e49a954cab0380f458fcd90bec1735293beff862ef31ce981` |
| `lean/SGCrit/D7/Cov6o.lean` | 12 | `df12f13f4d02e37f94fa4cf7498fa88a87c1506dcf29bdd352f3584f9e80146a` |
| `lean/SGCrit/D8/CovSmall.lean` (new in version 11) | 28 | `710727a59b599fbd08bf21036808d3ddd49b6e2992b42167648df5a0b22b1390` |
| `lean/SGCrit/D9/C4d.lean` (new in version 11) | 78 | `a207e93906f7254d3250e648f63a50ce04a6a41b1e6f6e17bbcaa565fc18b6ff` |
| `lean/SGCrit/D8/CovBase.lean` (new in version 11) | 99 | `7b3df1a94b80854ab1dd16216af5fd101acb52aeac984a4ea6ad7dd20b0db2d7` |
| `lean/SGCrit/D9/C4e.lean` (new in version 11) | 78 | `1d7bb8d9f2d4910333feed3ba287c3da910525bced99e624c9fbf5461c729a8e` |
| `lean/SGCrit/D9/C4a.lean` (new in version 11) | 78 | `7bb3c24fb799619018ecd3c2aec0b77da75554f00c5ac8c010c30adb3dfdf76a` |
| `lean/SGCrit/D9/V7.lean` (new in version 11) | 52 | `45cb70a06fee131fce6de2e157af4d8a53e72dfd02f28ff3a91d1b0ad4a5a3cd` |
| `lean/SGCrit/D9/C2.lean` (new in version 11) | 25 | `1c2dd8cfe7fa295ccd491d019a91b9b830b8835ce4c756217eddf8c47b38653d` |
| `lean/SGCrit/D9/V5.lean` (new in version 11) | 48 | `456495206ea26b106849093f4ba37deef1a6e0564c91168a645b128280086904` |
| `lean/SGCrit/D9/V6.lean` (new in version 11) | 50 | `4461daf6f2ab9b12a6b1c5dbdaff5c41e6ecddc48cb4125e39b29f39f000cf16` |
| `lean/SGCrit/D9/C7b.lean` (new in version 11) | 24 | `4d300f827278cd1a128398093e092106d27ed899cf94a334726195013338f1a1` |
| `lean/SGCrit/D9/C7a.lean` (new in version 11) | 40 | `99b47cff3f1fe22ce2f528ace68981b591eb04c43ac886029e128d9394d59d3c` |
| `lean/SGCrit/D9/C5g.lean` (new in version 11) | 78 | `9a41237f5f4d170b56ccec9d8521bea77fe340589492f3a457534487cc72088f` |
| `lean/SGCrit/D9/C6c.lean` (new in version 11) | 42 | `6b8626365ead73262495b1f346deca3c768157fdd82e072d8c4ee43dcbdde362` |
| `lean/SGCrit/D9/C5h.lean` (new in version 11) | 76 | `ced7fd971f5a972c27c5e98d7709e7df5293e7139a3074f8f9a9634b03f76640` |
| `lean/SGCrit/D9/C5i.lean` (new in version 11) | 78 | `bce4805f2a0c92cb575c79d991a197f6a096b9db1d9aceee179d5a83c0a750e6` |
| `lean/SGCrit/D9/C5a.lean` (new in version 11) | 78 | `5ad38d6e6033a02b3df9a18306f9187825f43c61b759e97e9fd92c19033f20e0` |
| `lean/SGCrit/D9/C6a.lean` (new in version 11) | 55 | `6bf280b51114397b46a91a22944c125af1d6edc94eb4a7e619bb6b1d28d311fb` |
| `lean/SGCrit/D9/C5j.lean` (new in version 11) | 74 | `0bbb88d1663315115201e8e2a6aded86ce74a2dc920f397566dcdd43d13ec0bf` |
| `lean/SGCrit/D9/C5l.lean` (new in version 11) | 69 | `4dbaaaf5268085e473252d7b4a200450a450df85b41ccf13f96c49a192410f0c` |
| `lean/SGCrit/D9/C4b.lean` (new in version 11) | 78 | `0570112c47e3376f487ad2a5f7e2b8d07cae44b98d65e7ce6a16bb0b00b90fd7` |
| `lean/SGCrit/D9/C5m.lean` (new in version 11) | 78 | `8940307ba03227a4007041a434ba2575c8a649d1753a6ef299641efe8933ccb3` |
| `lean/SGCrit/D9/C5b.lean` (new in version 11) | 78 | `ab8f142f308e4bb2e9f91bb3f5b41b4e5631df9b9440dda94941480a64f3b0dd` |
| `lean/SGCrit/D9/C5c.lean` (new in version 11) | 78 | `62f495f9a2dedd2dfe06db485aef18c9fc57bf98bda57a2554db3760f78427d9` |
| `lean/SGCrit/D9/C5d.lean` (new in version 11) | 78 | `40e989af96692b4e87ae5cfd1e7967d3e833b3d1eb7bf5afab58e6d858568983` |
| `lean/SGCrit/D9/C6b.lean` (new in version 11) | 51 | `954ef44eb4fc5255492a6f36862555106a3bf6f1328c3e4d6a09b904ea8c4a81` |
| `lean/SGCrit/D9/C5e.lean` (new in version 11) | 78 | `baacbb6e61ab9d8bbf535b32d92740ad264af97ef5eb7ce32d96489fb05573f0` |
| `lean/SGCrit/D9/C5f.lean` (new in version 11) | 78 | `d1e3cc1d951b1085aa77b00088ec742eaac1a8fa1d271752d67085987231f6a5` |
| `lean/SGCrit/D9/C5k.lean` (new in version 11) | 64 | `9dfeac7a6ab721632380acf44b6fd9e35b3a479339f6c1bc29a2038d3af3a9e6` |
| `lean/SGCrit/D9/C6d.lean` (new in version 11) | 25 | `1d7b91d3a6e6b82ce8298900023ac9ce8f76af0d94ed68599321b516000bb6ba` |
| `lean/SGCrit/D9/C4c.lean` (new in version 11) | 78 | `179d2a24a4b9c52b56c68be247d8a49ae73619101ed149f9855165bcf56c03e0` |
| `lean/SGCrit/D7/Cov4.lean` | 70 | `66a3d46c71572ee64307d297ff3a3de04796f1885ef454106e42200151c54391` |
| `lean/SGCrit/D9/C3.lean` (new in version 11) | 71 | `e829d381bb948f69b17e005939c633be6c48da1781ff18bf437531546bb06a8d` |
| `lean/SGCrit/D9/C4f.lean` (new in version 11) | 46 | `88da2e33dc8524f0bcaea916e6f45622408c3fdb3a848d364c9233863b380739` |
| `lean/SGCrit/D7/Cov6.lean` | 39 | `b8431c725da40be4d8f4bc61dbd267fe791b5f0d3bec993d9e41cfbae22493c2` |
| `lean/SGCrit/D9/C5n.lean` (new in version 11) | 18 | `efb25fc191ac88d061cc12e51707e6b9959a382b93340524d781eaecc7a959db` |
| `lean/SGCrit/D9/Words.lean` (new in version 11) | 83 | `5d7afa47a545edf44bbc3d55a776b11c326f6f856c87fa8b0ce4479b0530b6cf` |
| `lean/SGCrit/D7Thm.lean` | 57 | `e52a7ec8856622d9ef9c14f551ae65d99a2cd2c791bfe6ecd53e1650ce227a9e` |
| `lean/SGCrit/D9/Covb.lean` (new in version 11) | 22 | `89456d406204e0e289ab9f2f1f4fa251f317a75aa3c43894504b0b66b3a47663` |
| `lean/SGCrit/D9/CovSmall.lean` (new in version 11) | 37 | `2ae46420e26390fbe16d6e9637e8b9d9db10f6d631e95b5831c6b50758458984` |
| `lean/SGCrit/D9/Covc.lean` (new in version 11) | 58 | `756e0c82d2784357b67ed84f19d83e01c8c9346f1a3dc55bd623282a2965da3c` |
| `lean/SGCrit/D9/Cova.lean` (new in version 11) | 16 | `45583f40f45a52ddc9731825fb6302a2e21607596522b2779fb8020050fd6a42` |
| `lean/SGCrit/Thm14All.lean` | 23 | `3d41e518368768ff926a71e456d41b4f1f872f3628bceeffc47c81c6b48ce0c5` |
| `lean/SGCrit/Fan/Thms.lean` | 182 | `04560be6c47a848cba0358ab51827af667818dbd2b57d220299c7717c7a21b4a` |
| `lean/SGCrit/SpecM.lean` (new in version 11) | 85 | `f4502da93323d3c634750915943659fd98d7eb57d4a19f5aa33e1a0bca9710d7` |
| `lean/SGCrit/D8Thm.lean` (new in version 11) | 35 | `d54a0fee7ee39543ce33a755eb6ca48e90c9170453d3e581efd2c14190c7b511` |
| `lean/SGCrit/Shape/Zero.lean` (new in version 11) | 147 | `8d518f23df0fe34d1d6d7977951106dad74609e92c118ac8a6f4f94974b9df2b` |
| `lean/SGCrit/Shape/LongThm.lean` (new in version 11) | 180 | `bb851d5e891cd15c3eadd38def53486af550e597e0f2837e1f8348679fc5ab62` |
| `lean/SGCrit/D8All.lean` (new in version 11) | 17 | `fefd5c48ce0531cfb84e7a31c66dbc7717c972d350647fbae63505112e4bf4fe` |
| `lean/SGCrit/D9/CovBase.lean` (new in version 11) | 48 | `1ef3325f5331d39e0e1bd1b725fa2341d3fad35a898eb86ceb31d48def8f20dc` |
| `lean/SGCrit/D9Thm.lean` (new in version 11) | 45 | `5bc5a3b593356a1163b19e52f760cc2cfc69eb873260cfc21413b67ff2c860a3` |
| `lean/SGCrit/D9All.lean` (new in version 11) | 38 | `42c96e204016f26dcd41363fdc8d9a64df34c22ef076b446edc7007c333021fc` |
| `lean/SGCrit.lean` (changed in version 11) | 139 | `9f4cebe1a14a67c4479874717b888663f75bd9d0eb8b821df7ab272431b66c36` |
| `lean/AxiomsCheck/SGCritAxioms.lean` (changed in version 11) | 183 | `237ef5b144c98367adfcd0d4f5c6925f0ed5664b80936d536b382865caa167cf` |

## Build configuration

| File | SHA-256 |
|---|---|
| `lean/lakefile.toml` | `ff95dab9ba60dcfad1a263599a4efac3c0843c873a8d57f5156a9c959e383ce4` |
| `lean/lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
