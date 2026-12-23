# Verification summary

| Check | Result |
|---|---|
| Forbidden tokens (`sorry`, `admit`, `native_decide`, `axiom`) in the 180 Lean files | 0 |
| `set_option` lines (all `maxHeartbeats`, in `SGCrit/SixC.lean` and `SGCrit/SixD.lean`, unchanged since version 3) | 5 |
| Final build `build_final`: modules with exit code 0 | 180/180 |
| Compiler output (errors or warnings) of the 179 library modules | none |
| `#print axioms` lines of `AxiomsCheck/SGCritAxioms.lean` within `[propext, Classical.choice, Quot.sound]` | 48/48 |
| Lean files whose SHA-256 equals the hash recorded by the build | 180/180 |
| Files of version 4 unchanged (other than the root module, the axiom check and the documentation strings of `Spec4`, `Spec5`, `Example124`) | 31/31 |
| New Lean files in version 5 | 144 |

## Lean sources (13721 lines)

| File | Lines | SHA-256 |
|---|---:|---|
| `lean/SGCrit/GaleSign.lean` | 159 | `b5c70692d2ad64677e1464351898e1cec1c2f38145ef6bc3066df896c63ccddc` |
| `lean/SGCrit/Spec.lean` | 72 | `8afebd3c340c5df6f4e3bda7fb66440d2914005bc6c6111280345d5d9b5c821a` |
| `lean/SGCrit/Spec2.lean` | 89 | `dde249f8c566d788b3ab2d2b44c3f1b40609d195887dacb1ebb07efcf96422e3` |
| `lean/SGCrit/Basic.lean` | 143 | `c0faea480b33914ae61a5728de6aa7ae08c1c1c90e0151880a8f8a9ea9b1e645` |
| `lean/SGCrit/Mask.lean` (new in version 5) | 85 | `9fb8916a5532204411cb8ec2c88574310aaa510893ed30cbf42400bfda0255a8` |
| `lean/SGCrit/Structure.lean` | 247 | `8fc4419e758fb7cb3c43d2cdf07168ce61f143b7465851f192eee3c531f97b8c` |
| `lean/SGCrit/Cert.lean` (new in version 5) | 101 | `5693ff4c1460e3c011a772f44299bbb47e6693b5bc3884d8e4391c9ab0b3e7e5` |
| `lean/SGCrit/Spec3.lean` | 73 | `811c21fae2c3d12995d3246b4b1a94f68b250b6fac17483f611de4c02ee903c3` |
| `lean/SGCrit/Spec4.lean` (changed in version 5) | 111 | `feaf0e34a60bab37ad14b31226fc8407d35c630aac8a009489f72fe81e54661d` |
| `lean/SGCrit/Gen.lean` (new in version 5) | 195 | `8d8d0e7823a8c57a93af14987d35b280c741ea3e496b03b71d2c64110f199e44` |
| `lean/SGCrit/Count.lean` | 117 | `b5eb1b2f14eeae882804dc397cb001a60540a340ad912d52463963b4a9a4b44d` |
| `lean/SGCrit/Spec5.lean` (changed in version 5) | 110 | `08fcd80c34811481ad6193d848e850b7b1381004524b57ed770504ce0a292d67` |
| `lean/SGCrit/SpecD.lean` (new in version 5) | 65 | `b92e2235955ecb56c09f394d9f40823f504553bec18b167de06be4852eb91162` |
| `lean/SGCrit/Key.lean` | 517 | `3ed48d628b34b8d97783779bd0792057343a4e58bb55c33d427a1ebaed93a484` |
| `lean/SGCrit/SpecC.lean` (new in version 5) | 56 | `98333bba2c3892b1c9ae83dee4f43c7f9e407b81d3be81f0dfa0f6e4def08c80` |
| `lean/SGCrit/Special.lean` | 293 | `0002e999fc15cedda6cdfc2fff9979f4a4d4ada53954713154770fd562b65bfd` |
| `lean/SGCrit/Colouring.lean` | 154 | `7d27cb579454ffc1c3517a5d2ec1f0f440942b94a1e9238254759f9e5a30ed9d` |
| `lean/SGCrit/Example.lean` | 42 | `8551a9f7a39aa7c49ec1843ebcde668d76fb5307bf0d7788dbd047942c505214` |
| `lean/SGCrit/Main.lean` | 121 | `bd858153d03c6ae8b1d9dfb7991ad18e226213dbe5f18ce762978e92149539c6` |
| `lean/SGCrit/Lemma51.lean` | 298 | `ae041aef51e8a72457cf7fa5b3238ac7b4dd24cfe9296daa772766e1d078b55d` |
| `lean/SGCrit/Arc.lean` | 559 | `8cb4b083c2c4b50070d2139f4c5a663a0f73d632cc90314aa4f5931cde820d4f` |
| `lean/SGCrit/Lemma61.lean` | 233 | `b1cbcb4665220118d6656a6cdc4eaebb136d75f7c2337faf49a51ab7d67feafa` |
| `lean/SGCrit/GaleComb.lean` | 325 | `ac36cfc9ba928ce5b2195c6daf574da4bc7827968de69eaca09b152474005674` |
| `lean/SGCrit/Lemma61Gen.lean` | 212 | `90974f41f6d6cc6d6b7e532f3188fc2b09a2b3d89682b0946302cb1d23d74174` |
| `lean/SGCrit/Five.lean` | 626 | `cee3d8860faa2e2f8c6db4e4274bfd936ec9c57b30c5ac16d07a1e319b989698` |
| `lean/SGCrit/Cover.lean` (new in version 5) | 210 | `8a7ef3a46cad3ffe3fd480adf76f4600be1da7e544b2a3cf23211de7acb5a228` |
| `lean/SGCrit/Gale.lean` | 316 | `d08ac8c532838c72f5b3f808f005ff8702da26c8501c161f89dd7c5c5c0e1765` |
| `lean/SGCrit/Arc6.lean` | 137 | `3be40b7811574b86d438e1437861e087bc030d011381d1991ed3ad7cf78eed67` |
| `lean/SGCrit/RotEdge.lean` (new in version 5) | 43 | `1b091919b722b2ed4d969a2100fc0103fc734be895556b51aee6678e842f1f97` |
| `lean/SGCrit/BorsukHom.lean` | 209 | `2a07bd892f3b46b60fc8bf1af7bbb67b1ab0c0d0fe8b7a4a7e83487cd5a27764` |
| `lean/SGCrit/Lemma62.lean` | 481 | `a03db0667464e235c08dc67156afbde72e09b700984b9c39f9b59e9515cdaa26` |
| `lean/SGCrit/Six.lean` | 412 | `4d45b3b99b968eca0bcc41f25565455a88bb93d83f20afa954ab2d1b551ce55e` |
| `lean/SGCrit/Lemma62Gen.lean` | 143 | `ef06fe962f196e3baaa44c7c0272f718d2bb9d15b880d9554123ab375788ea32` |
| `lean/SGCrit/SixTools.lean` | 361 | `9e38fb587e58c98e8ac526c7675b5a473b9be270d9347b54a494ce96377285d4` |
| `lean/SGCrit/SixA.lean` | 296 | `de0a9878df8889e92cf256caf45a7cfd1a1360096919a9a2a39cca4d11e42297` |
| `lean/SGCrit/SixB.lean` | 292 | `9794fdb99122d1e9ca18c8213be75949ff693b2f5946b36422148374bff5ead8` |
| `lean/SGCrit/SixC.lean` | 236 | `80ab747a974e6ec7fb36fb15713e186fafb75aeb35add63ea13630eec7ee504e` |
| `lean/SGCrit/SixD.lean` | 463 | `269c4172979b6b5fb74f76d056603f99885fc0778d469f1297706718439c6b77` |
| `lean/SGCrit/SixE.lean` | 331 | `fac739510ddcf8e85758a59dfc7b180214397992f5a2931a5811db01f5d04dca` |
| `lean/SGCrit/FromBU.lean` | 155 | `7a46684213039f0bb2a131584d203fe144cc891120b851b14e2a98bd9c2579f7` |
| `lean/SGCrit/Contract.lean` (new in version 5) | 423 | `a1daacc9fae3ec85234398d4036fd89ca013fc8bdc7340a33b76b36b7922f6db` |
| `lean/SGCrit/Example124.lean` (changed in version 5) | 114 | `bde095b03954955feae0553f2a783ff0f12035ce38c6ed2d450bbdd5ff25b57f` |
| `lean/SGCrit/CorL.lean` (new in version 5) | 221 | `8626b0393ad70c4d6d3020d9c138508293ea20c59d3a608b32c640354d0bed20` |
| `lean/SGCrit/SmallReg.lean` (new in version 5) | 113 | `58c11389b83328be046617f9dd2633d82a8295a9e62dc73a8e5413fa2ed436bf` |
| `lean/SGCrit/Thresh.lean` (new in version 5) | 108 | `d8a2321d07b9bcaca76587afaaa0594405bf1acd8d70cbb8fa19dc9a65ef3da1` |
| `lean/SGCrit/D5/V5.lean` (new in version 5) | 16 | `e03c7ae434970d7c4f182b4548c1654ce2571e8d882f5690e21d42ffe2aed142` |
| `lean/SGCrit/D5/V4.lean` (new in version 5) | 16 | `1c82150b702ed0054f200e301fc12117ba2a6b833d428728e4c9b5215cdd6a3e` |
| `lean/SGCrit/RotMask.lean` (new in version 5) | 150 | `fbf21e21ea76836dc522d45b61fe90d1d0369f24588c1c85100dd55ce7840111` |
| `lean/SGCrit/D5/V3.lean` (new in version 5) | 16 | `19c4b3493d4c6adf5933622d85ee22bd9a055c40eb567c429916f791a320c163` |
| `lean/SGCrit/D5/C4b.lean` (new in version 5) | 24 | `07a67b0e462650cab7bca4ce6fc46a805957d7a1d938535f087a221d56c4b340` |
| `lean/SGCrit/D5/C4a.lean` (new in version 5) | 24 | `69285c42e5fb0fb9acd5bcc27714e10895b9f551c9faae3e97ec82fa1290d591` |
| `lean/SGCrit/D5/C3c.lean` (new in version 5) | 54 | `15a4883b4ab6fd495acfd2b0e160db83e34e5bf782bc995a6024da55615ed3b8` |
| `lean/SGCrit/D5/C3f.lean` (new in version 5) | 55 | `ae72d74dcafc4c2c68dde0ef72ae0aa2c8060ed37b630f620a1faef47dd6e0f7` |
| `lean/SGCrit/D5/C3a.lean` (new in version 5) | 54 | `6f1f4af8712f5a5e61dad8ad55202efd56ca3664ee7e9105396e532e550db1ad` |
| `lean/SGCrit/D5/C3e.lean` (new in version 5) | 54 | `1ced73e43c862ef7ad1161edb49ce1b9e4e2509b193dc0252280d14d42a50c7e` |
| `lean/SGCrit/D5/C3b.lean` (new in version 5) | 54 | `26f1edb3f51088f5a7a0dbb32d1a4b7cf1194cf52329f23659d24975ac39c514` |
| `lean/SGCrit/D5/C3d.lean` (new in version 5) | 53 | `f3a6c722744a7bc9e0171ea748445d495abd54974bcb7e26c655b557e75fd1e8` |
| `lean/SGCrit/D6/V5.lean` (new in version 5) | 16 | `64d8a18d2188d6e3122a73a75b8430c0d9e93c20813e2eab45004c6b1cb6e181` |
| `lean/SGCrit/D6/V4.lean` (new in version 5) | 16 | `3f077693a0a9f8628433e93c16d2825621f14c66daa09f3df03ec97773beaf84` |
| `lean/SGCrit/CovChunks.lean` (new in version 5) | 16 | `6c681ec4484a5c9c65f5a6e0a5f4d749f2a6b78ed609be8494759a1b8ab23580` |
| `lean/SGCrit/D6/C5d.lean` (new in version 5) | 21 | `939ad8bcf3e5833c3c6afb82837badf6e4079740913c0d39924acba36fa28f96` |
| `lean/SGCrit/D6/C5a.lean` (new in version 5) | 21 | `e408c8e7a79531df5fed1604cf033f0bc4454ab2aad4b9d034bfb5369e1b805a` |
| `lean/SGCrit/D6/C5b.lean` (new in version 5) | 21 | `74febe63def0336a320a4502a54fb7213b1644d1e644d3541e85207cce31f990` |
| `lean/SGCrit/D6/C5c.lean` (new in version 5) | 20 | `20343a6fb975f00c13978f4c18d0d5857dc142fdc326a483cd06cb7f1a6fb072` |
| `lean/SGCrit/D5/Cov.lean` (new in version 5) | 27 | `e3d36302ba27fd5398d75421616e206885a72a61509a5c15adb3e0309079d16b` |
| `lean/SGCrit/D6/C4n.lean` (new in version 5) | 28 | `91d4b5cac79f0768152f3d721680ade946e07201021c68a18c3db06e339a06fa` |
| `lean/SGCrit/D6/C4j.lean` (new in version 5) | 28 | `c076a79556d79aba204ff988f703540825efff35447a96b4602e2da91272130b` |
| `lean/SGCrit/D6/C4p.lean` (new in version 5) | 28 | `60b9015281fb7bfd18e4af9ee0e3217be1c64f6feb2ceeb426a776aadd9c43cc` |
| `lean/SGCrit/D6/C4i.lean` (new in version 5) | 28 | `5a85dc8feb67c85edc19b9d791c9d3ed27f2d7793c506b8d93178d7216d25237` |
| `lean/SGCrit/D6/C4k.lean` (new in version 5) | 28 | `4133f70e230bbcbc18bf4eabcfd91650b8ae125e698328ced213b53f3f948156` |
| `lean/SGCrit/D6/C4m.lean` (new in version 5) | 28 | `520f336d43887f0eb6ec3825c35a352359766a72ea3c51c682c6b6c7be4d1d72` |
| `lean/SGCrit/D6/C4o.lean` (new in version 5) | 28 | `0bd267b590a9547d748abdc6e92f79c2fd9bc19a7a7b8545dbf7dd7eaa298ca3` |
| `lean/SGCrit/D6/C4h.lean` (new in version 5) | 28 | `94a415ca5c34dc102f4e38701cae8dc78878b77685594acd4532a66841899358` |
| `lean/SGCrit/D6/C4l.lean` (new in version 5) | 28 | `15b92f2105f803eda34b07aff8c6f843013baff7032f0c65b540d3c7bbf04c9f` |
| `lean/SGCrit/D6/C4g.lean` (new in version 5) | 27 | `7122813ed862b15306365a2a99381af20df6fb9ca3786bca13828166c6f2bad1` |
| `lean/SGCrit/D6/C4f.lean` (new in version 5) | 23 | `7e51deb40dacaf75b37e078b7a8dcabb6a3306b357d53eede89ad10685d6b924` |
| `lean/SGCrit/D6/C4c.lean` (new in version 5) | 22 | `e8b67392248e6890fb651fbe7446192f66535ffbcde94ed7ed293c168f1510d5` |
| `lean/SGCrit/D6/C4e.lean` (new in version 5) | 22 | `4f233eba615a19cec488fb2b9b5fee25c5f018ae51c96f503ab6ccd047e9ed7d` |
| `lean/SGCrit/D6/C4b.lean` (new in version 5) | 21 | `c4db7a462fb8a426fb1306826cb2330d58fdbd1907d335c4db0df1b065cf2c13` |
| `lean/SGCrit/D6/C4a.lean` (new in version 5) | 21 | `9d8086a7325335ba01c36ee3dd5298914a1022a7be5376ba6aed843d49647ea2` |
| `lean/SGCrit/D6/C4d.lean` (new in version 5) | 21 | `e9b4efc63e44543d02c687df8d07a952f132cf5513131174d0bc97f4841bfc0a` |
| `lean/SGCrit/D7/V6.lean` (new in version 5) | 67 | `37f6fa8aedf8be838787a4c8f05fe6c510dcd0d038b3fcb06d1ed357da8a4d3d` |
| `lean/SGCrit/D7/V5.lean` (new in version 5) | 31 | `944cd2dc64d79663c87f583c958ea870cc1f47c6fde168f4bdef95e766b167df` |
| `lean/SGCrit/D7/V4.lean` (new in version 5) | 43 | `5365df1d911009fbc06d9f5ab1b7d4769a1b46b0a822357d19436539367ecf38` |
| `lean/SGCrit/D6/Cov4.lean` (new in version 5) | 31 | `b7c5a2a7fbe48bd7f8f116d309dc5cfcd9911987d238cef4972e67b171bebe96` |
| `lean/SGCrit/D6/Cov5.lean` (new in version 5) | 19 | `3b88e536a3d6b4dadd698fb24007e620fa5d7d101389d4ecafa963943a637557` |
| `lean/SGCrit/D7/C6a.lean` (new in version 5) | 13 | `5da273f34e68b7c9112a91d30384f7030f485f09b5a9580f0636e5a79bd3d72b` |
| `lean/SGCrit/D7/C6b.lean` (new in version 5) | 13 | `6b5d595af0cc9407d3f62d183c312b71fa58707cd6eba913b82b330e656a2771` |
| `lean/SGCrit/D7/C5f.lean` (new in version 5) | 17 | `91cba96c2359850aae0419f24b7c02f108ee8735e94c02ece64ac0986fd5ea7e` |
| `lean/SGCrit/D7/C5a.lean` (new in version 5) | 16 | `d186551e32209a50d40517bc0b4089e8b87ad916d6a2461949ffa2245c5f7cb8` |
| `lean/SGCrit/D7/C5d.lean` (new in version 5) | 16 | `423e397ebc16affc2f2e81d5f1b84290acd422d0530c1771255dcd7f47c22274` |
| `lean/SGCrit/D7/C5e.lean` (new in version 5) | 16 | `5ab2dbf7fb95d8cc1dc02a87ae32d98f62c6b22069c919e5ee5ba5dc83c200fb` |
| `lean/SGCrit/D7/C5b.lean` (new in version 5) | 15 | `aee63b6c52ab4bc67665f052667e906e0bd5fed4a6359ab5d1d273f7a66c20e3` |
| `lean/SGCrit/D7/C5c.lean` (new in version 5) | 15 | `5efc7e514a19cb02b6c970874223270c0806b75c894d61f10ae7fb507630ad0c` |
| `lean/SGCrit/D7/C6c.lean` (new in version 5) | 13 | `204ce83ff77c44da38d864703ade6161ce5b3e32f67e5dc35f256597e71c7c3e` |
| `lean/SGCrit/D7/C6d.lean` (new in version 5) | 13 | `b732aad811e01e0ed10cb6a8b85fc69a7db659acaa46bafd415de156507df1a5` |
| `lean/SGCrit/D7/C4an.lean` (new in version 5) | 22 | `07b512cc601cb83094ad16a42773ad1dd3c614e4cb349f967ff823f3aa0147a2` |
| `lean/SGCrit/D7/C4ar.lean` (new in version 5) | 22 | `09693375b2f57c27d9f91fb33d677f99a35f1e84ea303010390ff25f1946573c` |
| `lean/SGCrit/D7/C4am.lean` (new in version 5) | 22 | `affccde7934ccab8d7560c461b2283200eaf891eed144e53023c630b1e22a845` |
| `lean/SGCrit/D7/C4ac.lean` (new in version 5) | 22 | `161c2ad24c620e3afba1d9798f5092107985da95c7d8baa72909a3ae0382303c` |
| `lean/SGCrit/D7/C4ab.lean` (new in version 5) | 22 | `9ca984f5170770cbf58ca048d3f7e70a7360f1f555bc553e93f0f555ef873d58` |
| `lean/SGCrit/D7/C4aa.lean` (new in version 5) | 22 | `b23d7dee777afa02f9b0055ebea29f13bbeb5bed0874b9a6e478782a1b33532e` |
| `lean/SGCrit/D7/C4av.lean` (new in version 5) | 22 | `1e850cb83961759b7897315e919a46e882ad60eafe06a7e933011d3e1cb0b62f` |
| `lean/SGCrit/D7/C4aq.lean` (new in version 5) | 22 | `bf2cf749a156f53e4eb569b164fef5f39087463600605868dce50613ca37b293` |
| `lean/SGCrit/D7/C4au.lean` (new in version 5) | 22 | `19924b950f5e79a79160a340799b1589d4e9e964bafcb568e18d4237fcc5cf6a` |
| `lean/SGCrit/D7/C4ao.lean` (new in version 5) | 22 | `076b731bb09cf18252c16be6e6d0e34c5705c1352a9fcd24670f67d1362f841f` |
| `lean/SGCrit/D7/C4as.lean` (new in version 5) | 22 | `7ae0472d37825c30624e001b5760228f0a9bc3d6d897603eb74f826ba42e086d` |
| `lean/SGCrit/D7/C4aw.lean` (new in version 5) | 22 | `225a135be9cd9e0b9be93883b885b89d08d044b51e51baf9cd0afb02ed2b4f41` |
| `lean/SGCrit/D7/C4ay.lean` (new in version 5) | 22 | `e7961708465b0da272f8cc3f9bdca051e0cc7af82249eb7c1d05fa1e9a59dcf0` |
| `lean/SGCrit/D7/C4bi.lean` (new in version 5) | 22 | `2eb6e2f9528ed33ec6c73ea90fc83686787c4a1afaa8b929c02782b8cc19ac01` |
| `lean/SGCrit/D7/C4bf.lean` (new in version 5) | 22 | `43c7539112cb0a4083673211a3c046cf78b0f594ff8eb38eecaf808d2bf2e6ba` |
| `lean/SGCrit/D7/C4ad.lean` (new in version 5) | 22 | `bdcf21ddda6122a41b04c6166cb7cbf55f7f33df4b0ee749e5fb4ce31511ba29` |
| `lean/SGCrit/D7/C4ba.lean` (new in version 5) | 22 | `331d4f997f6180f2bd17a9c5d593e99a1912d79423895c8417f7a40ccd00952f` |
| `lean/SGCrit/D7/C4bd.lean` (new in version 5) | 22 | `606060ef1faf4624eb735a80d1567cb32238ea6dc6ba911dc44809a37b243da2` |
| `lean/SGCrit/D7/C4ai.lean` (new in version 5) | 22 | `48d72768834ce86ed41e3072cf3c7308cd0b61c5e4e228f2d1dbc278b829afa3` |
| `lean/SGCrit/D7/C4ax.lean` (new in version 5) | 22 | `7ca43238198a3349ea57492404d4e8a7f4637fef47af652c4f302dad1dac5eab` |
| `lean/SGCrit/D7/C4bj.lean` (new in version 5) | 22 | `e9f38043ee827b271f01d39ccedef9552193cda210c25fa6d86021643ab9a147` |
| `lean/SGCrit/D7/C4bc.lean` (new in version 5) | 22 | `51b871e12034e441a44848f7fcc790fb7ebd0264d611559d5372afc3858aadfc` |
| `lean/SGCrit/D7/C4az.lean` (new in version 5) | 22 | `79591567861a79f235a05744ccc151a783487ea35282c3cb11397aa3e71fb823` |
| `lean/SGCrit/D7/C4bk.lean` (new in version 5) | 22 | `678d360f7da160895e4e539a47864982cfa018f95473f939cc047e82360c5a92` |
| `lean/SGCrit/D7/C4bb.lean` (new in version 5) | 22 | `9b3559d64e0f15f1ff8a1bb19109c001ecc3d35cd3a21dfd6b5e8e7dd37cead7` |
| `lean/SGCrit/D7/C4ag.lean` (new in version 5) | 22 | `381105173bab3ef04f21160cfd4cfa1bb2aafc0e3f9e1e8513c6f045cbbb1208` |
| `lean/SGCrit/D7/C4bg.lean` (new in version 5) | 22 | `179b7d0976a029dbdd66e3bf6d2ad6fd4c21d6235444040475a8f3e826ac4cc5` |
| `lean/SGCrit/D7/C4ah.lean` (new in version 5) | 22 | `a3a94e5acdf5bc6b2e4db22970b7633a95660d62a94101d1f19864b4a767a885` |
| `lean/SGCrit/D7/C4be.lean` (new in version 5) | 22 | `64f80da81d0531caeb34d9145acbb93161c2fbd7d9b65be90e746307184fd091` |
| `lean/SGCrit/D7/C4bq.lean` (new in version 5) | 22 | `9ea8ec59fcd952013be0640a06308a390aa5bcf2d38b97b257f6e352ff6136e7` |
| `lean/SGCrit/D7/C4af.lean` (new in version 5) | 22 | `6e9a5b095473f2150645ef70dc8827b8ce92c1e894dad5d78789ba2d12c9a7bd` |
| `lean/SGCrit/D7/C4at.lean` (new in version 5) | 22 | `77df8136db655de6853c38a7a82b2b169897317d5d1352763404b2a36d112a99` |
| `lean/SGCrit/D7/C4bp.lean` (new in version 5) | 22 | `3fbfc92572c7aec86288845c4e5ea1f922ea4073b14c16a10184216cfff6261c` |
| `lean/SGCrit/D7/C4ae.lean` (new in version 5) | 22 | `f2b16bb3f5bea0935b6e3ae42fcf539d03f6698ec3c845b872e8febbd214126c` |
| `lean/SGCrit/D7/C4bm.lean` (new in version 5) | 22 | `1f96a31b0ed7dfe0d965341ccc45c84f424b435ba8e505dff506318482c1fabe` |
| `lean/SGCrit/D7/C4bl.lean` (new in version 5) | 22 | `c8ecee2084430600cc3c62993f2dd624736402a8ce1065583c263bfecb770484` |
| `lean/SGCrit/D7/C4bo.lean` (new in version 5) | 22 | `5e571c1229abb8b39598dc2d702b5c3bf597c0c4da5eb858583a4096737519ec` |
| `lean/SGCrit/D7/C4ak.lean` (new in version 5) | 22 | `9692703e49c7f7d3e406fc1d4db4d30fcf519a5ef680619eae7461244b07faf1` |
| `lean/SGCrit/D7/C4bn.lean` (new in version 5) | 22 | `5d0d16e9dfe15d21ff3db0558d97bf82cea82b9100f1da5e89061633b0307e55` |
| `lean/SGCrit/D7/C4aj.lean` (new in version 5) | 22 | `dbc46ce15ed982b96c15e3406479c5f43b48d85abc8152637324642597afb74e` |
| `lean/SGCrit/D7/C4bh.lean` (new in version 5) | 22 | `173edf177e32f5e9c1e7c8f09f07080cf98cd5ae6d5b11444501c7f7abef22f4` |
| `lean/SGCrit/D7/C4ap.lean` (new in version 5) | 22 | `cfbd1f76f7e3a144de0b32cb66a552916b648146f1a08e5f7a75d9bd7aa2db6c` |
| `lean/SGCrit/D7/C4al.lean` (new in version 5) | 21 | `2bdcf38e7d1a86eee85ee8da17089f87818209a3b50b6584a73987afb94d74f2` |
| `lean/SGCrit/D5Thm.lean` (new in version 5) | 75 | `b4fb732084c9310c2e55d2c2565989537951005f97e4229bb61c5eacc4405800` |
| `lean/SGCrit/D7/Cov4f.lean` (new in version 5) | 51 | `26c9a558b45566c942d1cd46dfe9bc214dc8b3143afdd9d77bc62c3f218c8192` |
| `lean/SGCrit/D7/Cov4d.lean` (new in version 5) | 51 | `2170b20ec515feef4d9135956d8dc13fa94519a33d78e19c6e511742c048db2b` |
| `lean/SGCrit/D7/Cov4e.lean` (new in version 5) | 51 | `71a97a16a11dd98858463d6fb914837195346877ccedc72ae3734e1df4df3551` |
| `lean/SGCrit/D7/Cov4h.lean` (new in version 5) | 51 | `955cc712c4c6b9db2ba8d8568c7e018e0f0f6622d60a6e99adb0c041bcbb0b60` |
| `lean/SGCrit/D7/Cov4c.lean` (new in version 5) | 51 | `7b3ce66412374f96dd8419d7c2ad6beaa747269265a39a48e07c72ed6f1d4e64` |
| `lean/SGCrit/D7/Cov6h.lean` (new in version 5) | 12 | `a47cca304b5d0b87dede67d59b2a959732e0ee0f7842a6d8ca4da35ff39672d0` |
| `lean/SGCrit/D7/Cov5c.lean` (new in version 5) | 14 | `96b718b6d8a9e95212f4029f7b34f9262eea2aeb5377980cdfc5802878c8a3f4` |
| `lean/SGCrit/D7/Cov6e.lean` (new in version 5) | 12 | `30e4b629b6f950ecfcd689e6089e2201d9782cd889e09268f3d0f551219718da` |
| `lean/SGCrit/D7/Cov6i.lean` (new in version 5) | 12 | `526a91f659943e56a04dd87bbe85d8d5de9983c91582a42e33fc7e438be7db25` |
| `lean/SGCrit/D7/Cov4g.lean` (new in version 5) | 51 | `addd56a4d97ab51ebb4f563c0a9162583383aec8dfd394d93e5bdcd49bbef539` |
| `lean/SGCrit/D7/Cov6g.lean` (new in version 5) | 12 | `04e7e734b2f8c4565b3322fafcbb9e5ab884d84aa5a6c936b5bdffb035ebf836` |
| `lean/SGCrit/D7/Cov4i.lean` (new in version 5) | 51 | `43df1a38bfb8e40880f41415e125de8b54d39a4ac5d7bf023ed6b93b60578b0a` |
| `lean/SGCrit/D7/Cov6j.lean` (new in version 5) | 12 | `f7b8673ba6ce68617992b9914c1a95279f0b01794701d806ea380f24b7d1100c` |
| `lean/SGCrit/D7/Cov6f.lean` (new in version 5) | 12 | `fb079185c112819379b0c2b9fc97a6eae3d62eea9de5e1923ad81badaf95d714` |
| `lean/SGCrit/D7/Cov6d.lean` (new in version 5) | 12 | `e901a81982cf8460847ed3fc61d2513917a464b089a7f88e3963220123c25a2b` |
| `lean/SGCrit/D7/Cov6m.lean` (new in version 5) | 12 | `df85d584b97dbd49fbc39c1fab85b335ba98649deb480dad651b72944b8d419f` |
| `lean/SGCrit/D7/Cov6n.lean` (new in version 5) | 12 | `2571f704a21d81495bd91067827dc24519b314fda635ac9f368bf5742dfc558a` |
| `lean/SGCrit/D7/Cov6c.lean` (new in version 5) | 12 | `4774d6743b077e9bd068e5785c7a87eec10fd98b2c73be4879e35452b13b7986` |
| `lean/SGCrit/D7/Cov5d.lean` (new in version 5) | 14 | `4cdf73d78635876c15a5a1fb1f94b07474dc90ee5bc08e6167cb3a617266032b` |
| `lean/SGCrit/D7/Cov5b.lean` (new in version 5) | 14 | `798762458f14a1632c6ff8e018f51aaab89bafd5841b8225d5e177413062f202` |
| `lean/SGCrit/D7/Cov6l.lean` (new in version 5) | 12 | `d8b4eeb4dd59eb5c45531c1bb958f45707836181f6842103608ecf44ad4c388f` |
| `lean/SGCrit/D7/Cov6o.lean` (new in version 5) | 12 | `df12f13f4d02e37f94fa4cf7498fa88a87c1506dcf29bdd352f3584f9e80146a` |
| `lean/SGCrit/D7/Cov6k.lean` (new in version 5) | 12 | `a8660ad09ddc2a8ab1dea249ebc88e2edd3ad919859a3c40a77ce5715436ef1b` |
| `lean/SGCrit/D7/Cov6p.lean` (new in version 5) | 12 | `0ceaff9eb9ecc609efd90ef05fbf57a2d1b6118bec73e4c49096906caa9f3579` |
| `lean/SGCrit/D7/Cov6q.lean` (new in version 5) | 12 | `41ffa7d972857d28f97400dd40bb514e61e444a3ad49d39e407c6f549edd67cc` |
| `lean/SGCrit/D7/Cov6b.lean` (new in version 5) | 12 | `2cf62f977cacdb0061a41b0af47689b567c235b20c623fab493818cef2bb5183` |
| `lean/SGCrit/D7/Cov5e.lean` (new in version 5) | 14 | `0391cafa7988012413aa306409030cfb6770fde0a54dcaff21ff6b4adc0956e3` |
| `lean/SGCrit/D7/Cov4b.lean` (new in version 5) | 51 | `0caeee49eddeee3a179e9be9688ba717ccae38f48d19859c313284594fe7028f` |
| `lean/SGCrit/D7/Cov4a.lean` (new in version 5) | 51 | `233692e9b0884e065f9e070defd7b15d8dcf4bf402ba12bf0491359322fd60ed` |
| `lean/SGCrit/Thm14.lean` (new in version 5) | 55 | `f4b000a5ba2f5049e187cda76cf45d57df13ddae219828fc08fc7da1b16143eb` |
| `lean/SGCrit/D7/Cov5a.lean` (new in version 5) | 14 | `470cd859d55164866cbb6f5fd3403807ff0554c0847a425d4574a5a075f9f0d0` |
| `lean/SGCrit/D7/Cov6a.lean` (new in version 5) | 12 | `34477346cd9d775732c06712901037474439b18841c6f06b22ec23515d01e651` |
| `lean/SGCrit/D7/Cov4.lean` (new in version 5) | 70 | `66a3d46c71572ee64307d297ff3a3de04796f1885ef454106e42200151c54391` |
| `lean/SGCrit/D6Thm.lean` (new in version 5) | 52 | `7ce5334284e784b286c732a18b5fe01db0fd846b8dec6ed57b1ec88681d7f172` |
| `lean/SGCrit/D7/Cov6.lean` (new in version 5) | 39 | `b8431c725da40be4d8f4bc61dbd267fe791b5f0d3bec993d9e41cfbae22493c2` |
| `lean/SGCrit/D7/Cov5.lean` (new in version 5) | 29 | `c935060b491fd040c1678dc066c6a1d6d11c1e4db13ea29bcfa15187ee7d3af2` |
| `lean/SGCrit/D7Thm.lean` (new in version 5) | 57 | `e52a7ec8856622d9ef9c14f551ae65d99a2cd2c791bfe6ecd53e1650ce227a9e` |
| `lean/SGCrit/Thm14All.lean` (new in version 5) | 23 | `3d41e518368768ff926a71e456d41b4f1f872f3628bceeffc47c81c6b48ce0c5` |
| `lean/SGCrit.lean` (changed in version 5) | 49 | `858e987d7b8371a1d4925a852d61267a37de028c70a30a461afe8289ef0e90a5` |
| `lean/AxiomsCheck/SGCritAxioms.lean` (changed in version 5) | 52 | `c8fbe36d56d68feef94eb91beb5f1e4fec797239bfd3137a4cbd7df4f549d792` |

## Build configuration

| File | SHA-256 |
|---|---|
| `lean/lakefile.toml` | `ff95dab9ba60dcfad1a263599a4efac3c0843c873a8d57f5156a9c959e383ce4` |
| `lean/lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
