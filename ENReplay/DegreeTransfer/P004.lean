module
public import EN.Certificate.ReplayDegreeMasks

@[expose] public section
namespace EN.Certificate.DegreeTransfer.P004
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def m1280 : CheckedMaskMove where
  level := 5
  source := 1573919
  destination := 510
  witness := ⟨#[0, 2, 5, 6, 3, 4, 1], #[0, 6, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1281 : CheckedMaskMove where
  level := 5
  source := 1590303
  destination := 1022
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1282 : CheckedMaskMove where
  level := 5
  source := 1704991
  destination := 1022
  witness := ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1283 : CheckedMaskMove where
  level := 5
  source := 1721375
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1284 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1285 : CheckedMaskMove where
  level := 5
  source := 16415
  destination := 125
  witness := ⟨#[0, 3, 1, 4, 5, 6, 2], #[0, 2, 6, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1286 : CheckedMaskMove where
  level := 5
  source := 147487
  destination := 254
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1287 : CheckedMaskMove where
  level := 5
  source := 540703
  destination := 254
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1288 : CheckedMaskMove where
  level := 5
  source := 671775
  destination := 510
  witness := ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1289 : CheckedMaskMove where
  level := 5
  source := 1064991
  destination := 254
  witness := ⟨#[0, 4, 2, 5, 6, 3, 1], #[0, 6, 2, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1290 : CheckedMaskMove where
  level := 5
  source := 1196063
  destination := 510
  witness := ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1291 : CheckedMaskMove where
  level := 5
  source := 1589279
  destination := 510
  witness := ⟨#[0, 5, 2, 6, 3, 4, 1], #[0, 6, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1292 : CheckedMaskMove where
  level := 5
  source := 1720351
  destination := 1022
  witness := ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1293 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1294 : CheckedMaskMove where
  level := 4
  source := 8207
  destination := 61
  witness := ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1295 : CheckedMaskMove where
  level := 4
  source := 24591
  destination := 126
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1296 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1297 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1298 : CheckedMaskMove where
  level := 5
  source := 131103
  destination := 125
  witness := ⟨#[0, 3, 4, 1, 5, 6, 2], #[0, 3, 6, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1299 : CheckedMaskMove where
  level := 5
  source := 655391
  destination := 254
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1300 : CheckedMaskMove where
  level := 5
  source := 1179679
  destination := 254
  witness := ⟨#[0, 4, 5, 2, 6, 3, 1], #[0, 6, 3, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1301 : CheckedMaskMove where
  level := 5
  source := 1703967
  destination := 510
  witness := ⟨#[0, 5, 6, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1302 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1303 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1304 : CheckedMaskMove where
  level := 5
  source := 125
  destination := 125
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1305 : CheckedMaskMove where
  level := 5
  source := 1149
  destination := 251
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1306 : CheckedMaskMove where
  level := 5
  source := 16509
  destination := 254
  witness := ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1307 : CheckedMaskMove where
  level := 5
  source := 17533
  destination := 2299
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1308 : CheckedMaskMove where
  level := 5
  source := 131197
  destination := 2359
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1309 : CheckedMaskMove where
  level := 5
  source := 132221
  destination := 2423
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1310 : CheckedMaskMove where
  level := 5
  source := 147581
  destination := 2429
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1311 : CheckedMaskMove where
  level := 5
  source := 148605
  destination := 2555
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1312 : CheckedMaskMove where
  level := 5
  source := 524413
  destination := 2359
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1313 : CheckedMaskMove where
  level := 5
  source := 525437
  destination := 2423
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1314 : CheckedMaskMove where
  level := 5
  source := 540797
  destination := 2429
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1315 : CheckedMaskMove where
  level := 5
  source := 541821
  destination := 2555
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1316 : CheckedMaskMove where
  level := 5
  source := 655485
  destination := 2875
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1317 : CheckedMaskMove where
  level := 5
  source := 656509
  destination := 2939
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1318 : CheckedMaskMove where
  level := 5
  source := 671869
  destination := 2941
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1319 : CheckedMaskMove where
  level := 5
  source := 672893
  destination := 3067
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1320 : CheckedMaskMove where
  level := 5
  source := 1048701
  destination := 2359
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1321 : CheckedMaskMove where
  level := 5
  source := 1049725
  destination := 2423
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1322 : CheckedMaskMove where
  level := 5
  source := 1065085
  destination := 2429
  witness := ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1323 : CheckedMaskMove where
  level := 5
  source := 1066109
  destination := 2555
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1324 : CheckedMaskMove where
  level := 5
  source := 1179773
  destination := 2875
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1325 : CheckedMaskMove where
  level := 5
  source := 1180797
  destination := 2939
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1326 : CheckedMaskMove where
  level := 5
  source := 1196157
  destination := 2941
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1327 : CheckedMaskMove where
  level := 5
  source := 1197181
  destination := 3067
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1328 : CheckedMaskMove where
  level := 5
  source := 1572989
  destination := 2875
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1329 : CheckedMaskMove where
  level := 5
  source := 1574013
  destination := 2939
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1330 : CheckedMaskMove where
  level := 5
  source := 1589373
  destination := 2941
  witness := ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1331 : CheckedMaskMove where
  level := 5
  source := 1590397
  destination := 3067
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1332 : CheckedMaskMove where
  level := 5
  source := 1704061
  destination := 3899
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1333 : CheckedMaskMove where
  level := 5
  source := 1705085
  destination := 3963
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1334 : CheckedMaskMove where
  level := 5
  source := 1720445
  destination := 3965
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1335 : CheckedMaskMove where
  level := 5
  source := 1721469
  destination := 3967
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1336 : CheckedMaskMove where
  level := 5
  source := 1117
  destination := 249
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1337 : CheckedMaskMove where
  level := 5
  source := 17501
  destination := 2297
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1338 : CheckedMaskMove where
  level := 5
  source := 132189
  destination := 2421
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1339 : CheckedMaskMove where
  level := 5
  source := 148573
  destination := 2554
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1340 : CheckedMaskMove where
  level := 5
  source := 525405
  destination := 2421
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1341 : CheckedMaskMove where
  level := 5
  source := 541789
  destination := 2554
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1342 : CheckedMaskMove where
  level := 5
  source := 656477
  destination := 2938
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1343 : CheckedMaskMove where
  level := 5
  source := 672861
  destination := 3066
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1344 : CheckedMaskMove where
  level := 5
  source := 1049693
  destination := 2421
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1345 : CheckedMaskMove where
  level := 5
  source := 1066077
  destination := 2554
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1346 : CheckedMaskMove where
  level := 5
  source := 1180765
  destination := 2938
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1347 : CheckedMaskMove where
  level := 5
  source := 1197149
  destination := 3066
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1348 : CheckedMaskMove where
  level := 5
  source := 1573981
  destination := 2938
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1349 : CheckedMaskMove where
  level := 5
  source := 1590365
  destination := 3066
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1350 : CheckedMaskMove where
  level := 5
  source := 1705053
  destination := 3962
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1351 : CheckedMaskMove where
  level := 5
  source := 1721437
  destination := 3966
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1352 : CheckedMaskMove where
  level := 5
  source := 16477
  destination := 250
  witness := ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1353 : CheckedMaskMove where
  level := 5
  source := 147549
  destination := 2428
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1354 : CheckedMaskMove where
  level := 5
  source := 540765
  destination := 2428
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1355 : CheckedMaskMove where
  level := 5
  source := 671837
  destination := 2940
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1356 : CheckedMaskMove where
  level := 5
  source := 1065053
  destination := 2428
  witness := ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1357 : CheckedMaskMove where
  level := 5
  source := 1196125
  destination := 2940
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1358 : CheckedMaskMove where
  level := 5
  source := 1589341
  destination := 2940
  witness := ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1359 : CheckedMaskMove where
  level := 5
  source := 1720413
  destination := 3964
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1360 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1361 : CheckedMaskMove where
  level := 5
  source := 131165
  destination := 2355
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1362 : CheckedMaskMove where
  level := 5
  source := 655453
  destination := 2874
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1363 : CheckedMaskMove where
  level := 5
  source := 1179741
  destination := 2874
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1364 : CheckedMaskMove where
  level := 5
  source := 1704029
  destination := 3898
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1365 : CheckedMaskMove where
  level := 5
  source := 147549
  destination := 2428
  witness := ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1366 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1367 : CheckedMaskMove where
  level := 5
  source := 524381
  destination := 2355
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1368 : CheckedMaskMove where
  level := 5
  source := 1572957
  destination := 2874
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1369 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1370 : CheckedMaskMove where
  level := 4
  source := 16415
  destination := 63
  witness := ⟨#[0, 3, 4, 5, 2, 1], #[0, 5, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1371 : CheckedMaskMove where
  level := 4
  source := 16399
  destination := 61
  witness := ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1372 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1373 : CheckedMaskMove where
  level := 5
  source := 540765
  destination := 2428
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1374 : CheckedMaskMove where
  level := 5
  source := 1065053
  destination := 2428
  witness := ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1375 : CheckedMaskMove where
  level := 5
  source := 131165
  destination := 2355
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1376 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1377 : CheckedMaskMove where
  level := 5
  source := 1048669
  destination := 2355
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1378 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1379 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1380 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1381 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1382 : CheckedMaskMove where
  level := 5
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1383 : CheckedMaskMove where
  level := 5
  source := 1151
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1384 : CheckedMaskMove where
  level := 5
  source := 16511
  destination := 255
  witness := ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1385 : CheckedMaskMove where
  level := 5
  source := 17535
  destination := 2303
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1386 : CheckedMaskMove where
  level := 5
  source := 131199
  destination := 2367
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1387 : CheckedMaskMove where
  level := 5
  source := 132223
  destination := 2431
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1388 : CheckedMaskMove where
  level := 5
  source := 147583
  destination := 2431
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1389 : CheckedMaskMove where
  level := 5
  source := 148607
  destination := 2559
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1390 : CheckedMaskMove where
  level := 5
  source := 524415
  destination := 2367
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1391 : CheckedMaskMove where
  level := 5
  source := 525439
  destination := 2431
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1392 : CheckedMaskMove where
  level := 5
  source := 540799
  destination := 2431
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1393 : CheckedMaskMove where
  level := 5
  source := 541823
  destination := 2559
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1394 : CheckedMaskMove where
  level := 5
  source := 655487
  destination := 2879
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1395 : CheckedMaskMove where
  level := 5
  source := 656511
  destination := 2943
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1396 : CheckedMaskMove where
  level := 5
  source := 671871
  destination := 2943
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1397 : CheckedMaskMove where
  level := 5
  source := 672895
  destination := 3071
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1398 : CheckedMaskMove where
  level := 5
  source := 1048703
  destination := 2367
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1399 : CheckedMaskMove where
  level := 5
  source := 1049727
  destination := 2431
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1400 : CheckedMaskMove where
  level := 5
  source := 1065087
  destination := 2431
  witness := ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1401 : CheckedMaskMove where
  level := 5
  source := 1066111
  destination := 2559
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1402 : CheckedMaskMove where
  level := 5
  source := 1179775
  destination := 2879
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1403 : CheckedMaskMove where
  level := 5
  source := 1180799
  destination := 2943
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1404 : CheckedMaskMove where
  level := 5
  source := 1196159
  destination := 2943
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1405 : CheckedMaskMove where
  level := 5
  source := 1197183
  destination := 3071
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1406 : CheckedMaskMove where
  level := 5
  source := 1572991
  destination := 2879
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1407 : CheckedMaskMove where
  level := 5
  source := 1574015
  destination := 2943
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1408 : CheckedMaskMove where
  level := 5
  source := 1589375
  destination := 2943
  witness := ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1409 : CheckedMaskMove where
  level := 5
  source := 1590399
  destination := 3071
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1410 : CheckedMaskMove where
  level := 5
  source := 1704063
  destination := 3903
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1411 : CheckedMaskMove where
  level := 5
  source := 1705087
  destination := 3967
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1412 : CheckedMaskMove where
  level := 5
  source := 1720447
  destination := 3967
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1413 : CheckedMaskMove where
  level := 5
  source := 1721471
  destination := 4095
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1414 : CheckedMaskMove where
  level := 5
  source := 1119
  destination := 251
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1415 : CheckedMaskMove where
  level := 5
  source := 17503
  destination := 2299
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1416 : CheckedMaskMove where
  level := 5
  source := 132191
  destination := 2429
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1417 : CheckedMaskMove where
  level := 5
  source := 148575
  destination := 2558
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1418 : CheckedMaskMove where
  level := 5
  source := 525407
  destination := 2429
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1419 : CheckedMaskMove where
  level := 5
  source := 541791
  destination := 2558
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1420 : CheckedMaskMove where
  level := 5
  source := 656479
  destination := 2942
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1421 : CheckedMaskMove where
  level := 5
  source := 672863
  destination := 3070
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1422 : CheckedMaskMove where
  level := 5
  source := 1049695
  destination := 2429
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1423 : CheckedMaskMove where
  level := 5
  source := 1066079
  destination := 2558
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1424 : CheckedMaskMove where
  level := 5
  source := 1180767
  destination := 2942
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1425 : CheckedMaskMove where
  level := 5
  source := 1197151
  destination := 3070
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1426 : CheckedMaskMove where
  level := 5
  source := 1573983
  destination := 2942
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1427 : CheckedMaskMove where
  level := 5
  source := 1590367
  destination := 3070
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1428 : CheckedMaskMove where
  level := 5
  source := 1705055
  destination := 3966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1429 : CheckedMaskMove where
  level := 5
  source := 1721439
  destination := 4094
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1430 : CheckedMaskMove where
  level := 5
  source := 16479
  destination := 251
  witness := ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1431 : CheckedMaskMove where
  level := 5
  source := 147551
  destination := 2429
  witness := ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1432 : CheckedMaskMove where
  level := 5
  source := 540767
  destination := 2429
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1433 : CheckedMaskMove where
  level := 5
  source := 671839
  destination := 2942
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1434 : CheckedMaskMove where
  level := 5
  source := 1065055
  destination := 2429
  witness := ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1435 : CheckedMaskMove where
  level := 5
  source := 1196127
  destination := 2942
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1436 : CheckedMaskMove where
  level := 5
  source := 1589343
  destination := 2942
  witness := ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1437 : CheckedMaskMove where
  level := 5
  source := 1720415
  destination := 3966
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1438 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1439 : CheckedMaskMove where
  level := 5
  source := 131167
  destination := 2359
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1440 : CheckedMaskMove where
  level := 5
  source := 655455
  destination := 2878
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1441 : CheckedMaskMove where
  level := 5
  source := 1179743
  destination := 2878
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1442 : CheckedMaskMove where
  level := 5
  source := 1704031
  destination := 3902
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1443 : CheckedMaskMove where
  level := 5
  source := 147583
  destination := 2431
  witness := ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1444 : CheckedMaskMove where
  level := 5
  source := 540799
  destination := 2431
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1445 : CheckedMaskMove where
  level := 5
  source := 1065087
  destination := 2431
  witness := ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1446 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1447 : CheckedMaskMove where
  level := 5
  source := 131199
  destination := 2367
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1448 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1449 : CheckedMaskMove where
  level := 5
  source := 524383
  destination := 2359
  witness := ⟨#[0, 2, 3, 5, 1, 6, 4], #[0, 4, 1, 2, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1450 : CheckedMaskMove where
  level := 5
  source := 1572959
  destination := 2878
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1451 : CheckedMaskMove where
  level := 5
  source := 524415
  destination := 2367
  witness := ⟨#[0, 2, 3, 5, 1, 6, 4], #[0, 4, 1, 2, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1452 : CheckedMaskMove where
  level := 5
  source := 1048703
  destination := 2367
  witness := ⟨#[0, 2, 3, 5, 6, 1, 4], #[0, 5, 1, 2, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1453 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1454 : CheckedMaskMove where
  level := 5
  source := 1048671
  destination := 2359
  witness := ⟨#[0, 2, 3, 5, 6, 1, 4], #[0, 5, 1, 2, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1455 : CheckedMaskMove where
  level := 4
  source := 26943
  destination := 1023
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1456 : CheckedMaskMove where
  level := 4
  source := 26927
  destination := 1022
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1457 : CheckedMaskMove where
  level := 4
  source := 121
  destination := 121
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1458 : CheckedMaskMove where
  level := 5
  source := 249
  destination := 249
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1459 : CheckedMaskMove where
  level := 5
  source := 1273
  destination := 499
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1460 : CheckedMaskMove where
  level := 5
  source := 16633
  destination := 2421
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1461 : CheckedMaskMove where
  level := 5
  source := 17657
  destination := 2547
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1462 : CheckedMaskMove where
  level := 5
  source := 131321
  destination := 2421
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1463 : CheckedMaskMove where
  level := 5
  source := 132345
  destination := 2547
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1464 : CheckedMaskMove where
  level := 5
  source := 147705
  destination := 6579
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1465 : CheckedMaskMove where
  level := 5
  source := 148729
  destination := 6643
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1466 : CheckedMaskMove where
  level := 5
  source := 524537
  destination := 2545
  witness := ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1467 : CheckedMaskMove where
  level := 5
  source := 525561
  destination := 2547
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1468 : CheckedMaskMove where
  level := 5
  source := 540921
  destination := 6827
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1469 : CheckedMaskMove where
  level := 5
  source := 541945
  destination := 6891
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1470 : CheckedMaskMove where
  level := 5
  source := 655609
  destination := 6827
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1471 : CheckedMaskMove where
  level := 5
  source := 656633
  destination := 6891
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1472 : CheckedMaskMove where
  level := 5
  source := 671993
  destination := 7091
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1473 : CheckedMaskMove where
  level := 5
  source := 673017
  destination := 7155
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1474 : CheckedMaskMove where
  level := 5
  source := 1048825
  destination := 2545
  witness := ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1475 : CheckedMaskMove where
  level := 5
  source := 1049849
  destination := 2547
  witness := ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1476 : CheckedMaskMove where
  level := 5
  source := 1065209
  destination := 6827
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1477 : CheckedMaskMove where
  level := 5
  source := 1066233
  destination := 6891
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1478 : CheckedMaskMove where
  level := 5
  source := 1179897
  destination := 6827
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1479 : CheckedMaskMove where
  level := 5
  source := 1180921
  destination := 6891
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1480 : CheckedMaskMove where
  level := 5
  source := 1196281
  destination := 7091
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1481 : CheckedMaskMove where
  level := 5
  source := 1197305
  destination := 7155
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1482 : CheckedMaskMove where
  level := 5
  source := 1573113
  destination := 6641
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1483 : CheckedMaskMove where
  level := 5
  source := 1574137
  destination := 6643
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1484 : CheckedMaskMove where
  level := 5
  source := 1589497
  destination := 7154
  witness := ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1485 : CheckedMaskMove where
  level := 5
  source := 1590521
  destination := 7155
  witness := ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1486 : CheckedMaskMove where
  level := 5
  source := 1704185
  destination := 7154
  witness := ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1487 : CheckedMaskMove where
  level := 5
  source := 1705209
  destination := 7155
  witness := ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1488 : CheckedMaskMove where
  level := 5
  source := 1720569
  destination := 7805
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1489 : CheckedMaskMove where
  level := 5
  source := 1721593
  destination := 7807
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1490 : CheckedMaskMove where
  level := 4
  source := 121
  destination := 121
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1491 : CheckedMaskMove where
  level := 5
  source := 16601
  destination := 2417
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1492 : CheckedMaskMove where
  level := 5
  source := 17625
  destination := 2545
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1493 : CheckedMaskMove where
  level := 5
  source := 147673
  destination := 6577
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1494 : CheckedMaskMove where
  level := 5
  source := 148697
  destination := 6641
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1495 : CheckedMaskMove where
  level := 5
  source := 540889
  destination := 6825
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1496 : CheckedMaskMove where
  level := 5
  source := 541913
  destination := 6827
  witness := ⟨#[1, 0, 4, 6, 3, 5, 2], #[1, 0, 6, 4, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1497 : CheckedMaskMove where
  level := 5
  source := 671961
  destination := 7090
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1498 : CheckedMaskMove where
  level := 5
  source := 672985
  destination := 7154
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1499 : CheckedMaskMove where
  level := 5
  source := 1065177
  destination := 6825
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1500 : CheckedMaskMove where
  level := 5
  source := 1066201
  destination := 6827
  witness := ⟨#[1, 0, 4, 6, 5, 3, 2], #[1, 0, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1501 : CheckedMaskMove where
  level := 5
  source := 1196249
  destination := 7090
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1502 : CheckedMaskMove where
  level := 5
  source := 1197273
  destination := 7154
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1503 : CheckedMaskMove where
  level := 5
  source := 1589465
  destination := 7090
  witness := ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1504 : CheckedMaskMove where
  level := 5
  source := 1590489
  destination := 7091
  witness := ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1505 : CheckedMaskMove where
  level := 5
  source := 1720537
  destination := 7804
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1506 : CheckedMaskMove where
  level := 5
  source := 1721561
  destination := 7805
  witness := ⟨#[2, 1, 5, 6, 3, 4, 0], #[6, 1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1507 : CheckedMaskMove where
  level := 4
  source := 121
  destination := 121
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1508 : CheckedMaskMove where
  level := 5
  source := 1241
  destination := 249
  witness := ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1509 : CheckedMaskMove where
  level := 5
  source := 132313
  destination := 2545
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1510 : CheckedMaskMove where
  level := 5
  source := 525529
  destination := 2421
  witness := ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1511 : CheckedMaskMove where
  level := 5
  source := 656601
  destination := 6827
  witness := ⟨#[1, 0, 6, 4, 3, 5, 2], #[1, 0, 6, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1512 : CheckedMaskMove where
  level := 5
  source := 1049817
  destination := 2421
  witness := ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1513 : CheckedMaskMove where
  level := 5
  source := 1180889
  destination := 6827
  witness := ⟨#[1, 0, 6, 4, 5, 3, 2], #[1, 0, 6, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1514 : CheckedMaskMove where
  level := 5
  source := 1574105
  destination := 6579
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1515 : CheckedMaskMove where
  level := 5
  source := 1705177
  destination := 7091
  witness := ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1516 : CheckedMaskMove where
  level := 4
  source := 121
  destination := 121
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1517 : CheckedMaskMove where
  level := 5
  source := 524505
  destination := 2417
  witness := ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1518 : CheckedMaskMove where
  level := 5
  source := 655577
  destination := 6825
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1519 : CheckedMaskMove where
  level := 5
  source := 1573081
  destination := 6577
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1520 : CheckedMaskMove where
  level := 5
  source := 1704153
  destination := 7090
  witness := ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1521 : CheckedMaskMove where
  level := 5
  source := 1048793
  destination := 2417
  witness := ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1522 : CheckedMaskMove where
  level := 5
  source := 1179865
  destination := 6825
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1523 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1524 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1525 : CheckedMaskMove where
  level := 4
  source := 16429
  destination := 659
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1526 : CheckedMaskMove where
  level := 4
  source := 121
  destination := 121
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1527 : CheckedMaskMove where
  level := 5
  source := 1066233
  destination := 6891
  witness := ⟨#[1, 0, 4, 6, 5, 3, 2], #[1, 0, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1528 : CheckedMaskMove where
  level := 5
  source := 1065177
  destination := 6825
  witness := ⟨#[1, 0, 4, 6, 5, 3, 2], #[1, 0, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1529 : CheckedMaskMove where
  level := 5
  source := 131289
  destination := 2417
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1530 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1531 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[1, 0, 5, 3, 2, 4], #[1, 0, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1532 : CheckedMaskMove where
  level := 5
  source := 250
  destination := 250
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1533 : CheckedMaskMove where
  level := 5
  source := 1274
  destination := 502
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1534 : CheckedMaskMove where
  level := 5
  source := 16634
  destination := 2422
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1535 : CheckedMaskMove where
  level := 5
  source := 17658
  destination := 2550
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1536 : CheckedMaskMove where
  level := 5
  source := 131322
  destination := 2428
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1537 : CheckedMaskMove where
  level := 5
  source := 132346
  destination := 2554
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1538 : CheckedMaskMove where
  level := 5
  source := 147706
  destination := 6581
  witness := ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1539 : CheckedMaskMove where
  level := 5
  source := 148730
  destination := 6645
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1540 : CheckedMaskMove where
  level := 5
  source := 524538
  destination := 2862
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1541 : CheckedMaskMove where
  level := 5
  source := 525562
  destination := 2926
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1542 : CheckedMaskMove where
  level := 5
  source := 540922
  destination := 6830
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1543 : CheckedMaskMove where
  level := 5
  source := 541946
  destination := 6894
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1544 : CheckedMaskMove where
  level := 5
  source := 655610
  destination := 6841
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1545 : CheckedMaskMove where
  level := 5
  source := 656634
  destination := 6905
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1546 : CheckedMaskMove where
  level := 5
  source := 671994
  destination := 7093
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1547 : CheckedMaskMove where
  level := 5
  source := 673018
  destination := 7157
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1548 : CheckedMaskMove where
  level := 5
  source := 1048826
  destination := 2862
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1549 : CheckedMaskMove where
  level := 5
  source := 1049850
  destination := 2926
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1550 : CheckedMaskMove where
  level := 5
  source := 1065210
  destination := 6830
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1551 : CheckedMaskMove where
  level := 5
  source := 1066234
  destination := 6894
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1552 : CheckedMaskMove where
  level := 5
  source := 1179898
  destination := 6841
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1553 : CheckedMaskMove where
  level := 5
  source := 1180922
  destination := 6905
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1554 : CheckedMaskMove where
  level := 5
  source := 1196282
  destination := 7093
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1555 : CheckedMaskMove where
  level := 5
  source := 1197306
  destination := 7157
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1556 : CheckedMaskMove where
  level := 5
  source := 1573114
  destination := 7152
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1557 : CheckedMaskMove where
  level := 5
  source := 1574138
  destination := 7154
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1558 : CheckedMaskMove where
  level := 5
  source := 1589498
  destination := 7861
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1559 : CheckedMaskMove where
  level := 5
  source := 1590522
  destination := 7863
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1560 : CheckedMaskMove where
  level := 5
  source := 1704186
  destination := 7865
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1561 : CheckedMaskMove where
  level := 5
  source := 1705210
  destination := 7867
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1562 : CheckedMaskMove where
  level := 5
  source := 1720570
  destination := 7869
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1563 : CheckedMaskMove where
  level := 5
  source := 1721594
  destination := 7871
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1564 : CheckedMaskMove where
  level := 5
  source := 1242
  destination := 498
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1565 : CheckedMaskMove where
  level := 5
  source := 17626
  destination := 2546
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1566 : CheckedMaskMove where
  level := 5
  source := 132314
  destination := 2552
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1567 : CheckedMaskMove where
  level := 5
  source := 148698
  destination := 6644
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1568 : CheckedMaskMove where
  level := 5
  source := 525530
  destination := 2924
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1569 : CheckedMaskMove where
  level := 5
  source := 541914
  destination := 6892
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1570 : CheckedMaskMove where
  level := 5
  source := 656602
  destination := 6904
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1571 : CheckedMaskMove where
  level := 5
  source := 672986
  destination := 7156
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1572 : CheckedMaskMove where
  level := 5
  source := 1049818
  destination := 2924
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1573 : CheckedMaskMove where
  level := 5
  source := 1066202
  destination := 6892
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1574 : CheckedMaskMove where
  level := 5
  source := 1180890
  destination := 6904
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1575 : CheckedMaskMove where
  level := 5
  source := 1197274
  destination := 7156
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1576 : CheckedMaskMove where
  level := 5
  source := 1574106
  destination := 7090
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1577 : CheckedMaskMove where
  level := 5
  source := 1590490
  destination := 7862
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1578 : CheckedMaskMove where
  level := 5
  source := 1705178
  destination := 7866
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1579 : CheckedMaskMove where
  level := 5
  source := 1721562
  destination := 7870
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1580 : CheckedMaskMove where
  level := 5
  source := 16602
  destination := 2417
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1581 : CheckedMaskMove where
  level := 5
  source := 147674
  destination := 6577
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1582 : CheckedMaskMove where
  level := 5
  source := 540890
  destination := 6828
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1583 : CheckedMaskMove where
  level := 5
  source := 671962
  destination := 7092
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1584 : CheckedMaskMove where
  level := 5
  source := 1065178
  destination := 6828
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1585 : CheckedMaskMove where
  level := 5
  source := 1196250
  destination := 7092
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1586 : CheckedMaskMove where
  level := 5
  source := 1589466
  destination := 7860
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1587 : CheckedMaskMove where
  level := 5
  source := 1720538
  destination := 7868
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1588 : CheckedMaskMove where
  level := 5
  source := 131290
  destination := 2420
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1589 : CheckedMaskMove where
  level := 5
  source := 655578
  destination := 6840
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1590 : CheckedMaskMove where
  level := 5
  source := 1179866
  destination := 6840
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1591 : CheckedMaskMove where
  level := 5
  source := 1704154
  destination := 7864
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1592 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1593 : CheckedMaskMove where
  level := 5
  source := 524506
  destination := 2858
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1594 : CheckedMaskMove where
  level := 5
  source := 1573082
  destination := 7088
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1595 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1596 : CheckedMaskMove where
  level := 5
  source := 656602
  destination := 6904
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1597 : CheckedMaskMove where
  level := 5
  source := 655578
  destination := 6840
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1598 : CheckedMaskMove where
  level := 5
  source := 1048794
  destination := 2858
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def m1599 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.DegreeTransfer.P004
