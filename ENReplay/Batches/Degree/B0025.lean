module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P004
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplaySevenTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P007
public import ENReplay.Keys.P012
public import ENReplay.Keys.P016

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01600

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00150 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (4713005) 67108864, degreeTerms% "00150 1;00153 -1;00780 -1;00919 -1;01304 -1;01552 -1;01324 -1;01572 -1;01721 -1;01802 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00153 P001.0600;00780 P001.0596;00919 P001.0585;01304 P001.0597;01552 P001.0587;01324 P001.0593;01572 P001.0589;01721 P001.0595;01802 P001.0591"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00150 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1621405) 67108864, degreeTerms% "00150 1;00151 -1;00834 -1;00965 -1;01324 -2;01572 -2;01721 -1;01802 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00151 P001.0448;00834 P001.0592;00965 P003.1206;01324 P001.0593;01572 P001.0589;01324 P001.0594;01572 P001.0590;01721 P001.0595;01802 P001.0591"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00738 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (620849) 33554432, degreeTerms% "00738 1;00746 -1;03792 -1;03862 -1;03844 -2;04164 -2;04157 -1;04402 -1;03860 -1;04188 -1;04162 -2;04408 -2;04401 -1;04480 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00746 P003.1205;03792 P004.1369;03844 P003.1208;03844 P003.1209;04157 P003.1210;03860 P003.1211;04162 P003.1212;04162 P003.1213;04401 P003.1214;03862 P004.1370;04164 P003.1216;04164 P003.1217;04402 P003.1218;04188 P003.1219;04408 P003.1220;04408 P003.1221;04480 P003.1222"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00738 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-554303) 67108864, degreeTerms% "00738 1;00739 -1;03821 -1;03862 -1;04082 -2;04164 -2;04326 -1;04402 -1;04106 -1;04188 -1;04332 -2;04408 -2;04454 -1;04480 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00739 P003.1205;03821 P004.1371;03862 P004.1370;04082 P003.1227;04164 P003.1216;04082 P003.1234;04164 P003.1217;04326 P003.1228;04402 P003.1218;04106 P004.1295;04188 P003.1219;04332 P003.1229;04408 P003.1220;04332 P003.1235;04408 P003.1221;04454 P003.1230;04480 P003.1222"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00738 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-250607) 67108864, degreeTerms% "00738 1;00742 -1;03801 -1;03844 -1;04082 -1;04164 -1;04075 -1;04157 -1;04326 -1;04402 -1;04080 -1;04162 -1;04332 -1;04408 -1;04325 -1;04401 -1;04454 -1;04480 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00742 P004.1293;03801 P003.1223;03844 P003.1208;04075 P003.1224;04157 P003.1210;04080 P003.1225;04162 P003.1212;04325 P003.1226;04401 P003.1214;04082 P003.1227;04164 P003.1216;04326 P003.1228;04402 P003.1218;04332 P003.1229;04408 P003.1220;04454 P003.1230;04480 P003.1222"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00738 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-250607) 67108864, degreeTerms% "00738 1;00742 -1;03801 -1;03844 -1;04082 -1;04164 -1;04075 -1;04157 -1;04326 -1;04402 -1;04080 -1;04162 -1;04332 -1;04408 -1;04325 -1;04401 -1;04454 -1;04480 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00742 P004.1293;03801 P003.1223;03844 P003.1208;04075 P003.1224;04157 P003.1210;04080 P003.1225;04162 P003.1212;04325 P003.1226;04401 P003.1214;04082 P003.1227;04164 P003.1216;04326 P003.1228;04402 P003.1218;04332 P003.1229;04408 P003.1220;04454 P003.1230;04480 P003.1222"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00738 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-190289) 33554432, degreeTerms% "00738 1;00740 -1;03818 -1;03860 -1;04106 -1;04188 -1;04080 -2;04162 -2;04332 -2;04408 -2;04325 -1;04401 -1;04454 -1;04480 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00740 P003.1205;03818 P004.1294;03860 P003.1211;04080 P003.1225;04162 P003.1212;04080 P003.1233;04162 P003.1213;04325 P003.1226;04401 P003.1214;04106 P004.1295;04188 P003.1219;04332 P003.1229;04408 P003.1220;04332 P003.1235;04408 P003.1221;04454 P003.1230;04480 P003.1222"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03817 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (93505490754946958708315791066522253) 6928187166872959493434445777785061376, degreeTerms% "03817 1;03822 -1;15945 -1;15985 -1;15997 -1;16159 -1;16193 -2;16318 -2;16361 -2;16595 -2;16803 -1;17094 -1;17149 -1;17368 -1;16197 -1;16323 -1;16366 -1;16601 -1;16804 -2;17095 -2;17150 -2;17369 -2;17475 -1;17537 -1;17563 -1;17620 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03822 P001.0501;15945 P004.1304;15985 P004.1305;15997 P004.1306;16159 P004.1307;16193 P004.1308;16318 P004.1309;16361 P004.1310;16595 P004.1311;16193 P004.1312;16318 P004.1313;16361 P004.1314;16595 P004.1315;16803 P004.1316;17094 P004.1317;17149 P004.1318;17368 P004.1319;16197 P004.1320;16323 P004.1321;16366 P004.1322;16601 P004.1323;16804 P004.1324;17095 P004.1325;17150 P004.1326;17369 P004.1327;16804 P004.1328;17095 P004.1329;17150 P004.1330;17369 P004.1331;17475 P004.1332;17537 P004.1333;17563 P004.1334;17620 P004.1335"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.Extensions.x4_61_0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03817 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1171310688386536190373829805) 316912650057057350374175801344, degreeTerms% "03817 1;03821 -1;15960 -1;15985 -1;16145 -1;16159 -1;16267 -2;16318 -2;16558 -2;16595 -2;17063 -1;17094 -1;17329 -1;17368 -1;16272 -1;16323 -1;16564 -1;16601 -1;17064 -2;17095 -2;17330 -2;17369 -2;17522 -1;17537 -1;17589 -1;17620 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03821 P001.0501;15960 P004.1336;15985 P004.1305;16145 P004.1337;16159 P004.1307;16267 P004.1338;16318 P004.1309;16558 P004.1339;16595 P004.1311;16267 P004.1340;16318 P004.1313;16558 P004.1341;16595 P004.1315;17063 P004.1342;17094 P004.1317;17329 P004.1343;17368 P004.1319;16272 P004.1344;16323 P004.1321;16564 P004.1345;16601 P004.1323;17064 P004.1346;17095 P004.1325;17330 P004.1347;17369 P004.1327;17064 P004.1348;17095 P004.1329;17330 P004.1349;17369 P004.1331;17522 P004.1350;17537 P004.1333;17589 P004.1351;17620 P004.1335"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.Extensions.x4_61_1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03817 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-222240120066981408667591384489185505) 6928187166872959493434445777785061376, degreeTerms% "03817 1;03820 -1;15969 -1;15997 -1;16145 -1;16159 -1;16335 -2;16361 -2;16558 -2;16595 -2;17118 -1;17149 -1;17329 -1;17368 -1;16340 -1;16366 -1;16564 -1;16601 -1;17119 -2;17150 -2;17330 -2;17369 -2;17548 -1;17563 -1;17589 -1;17620 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03820 P001.0501;15969 P004.1352;15997 P004.1306;16145 P004.1337;16159 P004.1307;16335 P004.1365;16361 P004.1310;16558 P004.1339;16595 P004.1311;16335 P004.1373;16361 P004.1314;16558 P004.1341;16595 P004.1315;17118 P004.1355;17149 P004.1318;17329 P004.1343;17368 P004.1319;16340 P004.1374;16366 P004.1322;16564 P004.1345;16601 P004.1323;17119 P004.1357;17150 P004.1326;17330 P004.1347;17369 P004.1327;17119 P004.1358;17150 P004.1330;17330 P004.1349;17369 P004.1331;17548 P004.1359;17563 P004.1334;17589 P004.1351;17620 P004.1335"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.Extensions.x4_61_2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03817 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-374915) 33554432, degreeTerms% "03817 1;03819 -1;16178 -1;16193 -1;16267 -1;16318 -1;16335 -1;16361 -1;16558 -1;16595 -1;16779 -1;16803 -1;17063 -1;17094 -1;17118 -1;17149 -1;17329 -1;17368 -1;16780 -1;16804 -1;17064 -1;17095 -1;17119 -1;17150 -1;17330 -1;17369 -1;17457 -1;17475 -1;17522 -1;17537 -1;17548 -1;17563 -1;17589 -1;17620 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03819 P004.1376;16178 P004.1375;16193 P004.1308;16267 P004.1338;16318 P004.1309;16335 P004.1365;16361 P004.1310;16558 P004.1339;16595 P004.1311;16779 P004.1362;16803 P004.1316;17063 P004.1342;17094 P004.1317;17118 P004.1355;17149 P004.1318;17329 P004.1343;17368 P004.1319;16780 P004.1363;16804 P004.1324;17064 P004.1346;17095 P004.1325;17119 P004.1357;17150 P004.1326;17330 P004.1347;17369 P004.1327;17457 P004.1364;17475 P004.1332;17522 P004.1350;17537 P004.1333;17548 P004.1359;17563 P004.1334;17589 P004.1351;17620 P004.1335"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03817 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-374915) 33554432, degreeTerms% "03817 1;03819 -1;16178 -1;16193 -1;16267 -1;16318 -1;16335 -1;16361 -1;16558 -1;16595 -1;16779 -1;16803 -1;17063 -1;17094 -1;17118 -1;17149 -1;17329 -1;17368 -1;16780 -1;16804 -1;17064 -1;17095 -1;17119 -1;17150 -1;17330 -1;17369 -1;17457 -1;17475 -1;17522 -1;17537 -1;17548 -1;17563 -1;17589 -1;17620 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03819 P004.1376;16178 P004.1375;16193 P004.1308;16267 P004.1338;16318 P004.1309;16335 P004.1365;16361 P004.1310;16558 P004.1339;16595 P004.1311;16779 P004.1362;16803 P004.1316;17063 P004.1342;17094 P004.1317;17118 P004.1355;17149 P004.1318;17329 P004.1343;17368 P004.1319;16780 P004.1363;16804 P004.1324;17064 P004.1346;17095 P004.1325;17119 P004.1357;17150 P004.1326;17330 P004.1347;17369 P004.1327;17457 P004.1364;17475 P004.1332;17522 P004.1350;17537 P004.1333;17548 P004.1359;17563 P004.1334;17589 P004.1351;17620 P004.1335"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03817 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-977787) 67108864, degreeTerms% "03817 1;03818 -1;16182 -1;16197 -1;16272 -1;16323 -1;16340 -1;16366 -1;16564 -1;16601 -1;16780 -2;16804 -2;17064 -2;17095 -2;17119 -2;17150 -2;17330 -2;17369 -2;17457 -1;17475 -1;17522 -1;17537 -1;17548 -1;17563 -1;17589 -1;17620 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03818 P001.0501;16182 P004.1377;16197 P004.1320;16272 P004.1344;16323 P004.1321;16340 P004.1374;16366 P004.1322;16564 P004.1345;16601 P004.1323;16780 P004.1363;16804 P004.1324;17064 P004.1346;17095 P004.1325;17119 P004.1357;17150 P004.1326;17330 P004.1347;17369 P004.1327;16780 P004.1368;16804 P004.1328;17064 P004.1348;17095 P004.1329;17119 P004.1358;17150 P004.1330;17330 P004.1349;17369 P004.1331;17457 P004.1364;17475 P004.1332;17522 P004.1350;17537 P004.1333;17548 P004.1359;17563 P004.1334;17589 P004.1351;17620 P004.1335"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.DegreeTransfer.Extensions.x4_61_5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00262 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (4309793) 67108864, degreeTerms% "00262 1;00265 -1;00859 -1;01270 -1;01408 -1;02201 -1;01931 -1;02195 -1;02771 -1;03083 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00265 P001.0464;00859 P001.0465;01270 P001.0453;01931 P001.0461;02195 P001.0455;01408 P001.0466;02201 P001.0457;02771 P001.0463;03083 P001.0459"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00262 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (2907681) 33554432, degreeTerms% "00262 1;00268 -1;00853 -1;01270 -1;01937 -1;02201 -1;01397 -1;02195 -1;02756 -1;03083 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00268 P001.0464;00853 P001.0452;01270 P001.0453;01397 P001.0454;02195 P001.0455;01937 P001.0456;02201 P001.0457;02756 P001.0458;03083 P001.0459"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00262 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (7164691) 67108864, degreeTerms% "00262 1;00263 -1;01066 -1;01408 -1;01937 -1;02201 -1;02544 -1;02771 -1;02756 -1;03083 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00263 P001.0464;01066 P001.0474;01937 P001.0456;01408 P001.0466;02201 P001.0457;02544 P001.0476;02756 P001.0458;02771 P001.0463;03083 P001.0459"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows01600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01616

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00262 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (3332223) 67108864, degreeTerms% "00262 1;00264 -1;01061 -1;01931 -1;01397 -1;02195 -1;02544 -1;02771 -1;02756 -1;03083 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00264 P001.0464;01061 P001.0475;01397 P001.0454;01931 P001.0461;02195 P001.0455;02544 P001.0476;02756 P001.0458;02771 P001.0463;03083 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00854 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-119971) 33554432, degreeTerms% "00854 1;00859 -1;03828 -1;04049 -1;04115 -1;04619 -1;04808 -1;05331 -1;05615 -1;06549 -1;04827 -1;05359 -1;05643 -1;06584 -1;07188 -1;07558 -1;07706 -1;08059 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00859 P001.0452;03828 P001.0501;04049 P001.0502;04115 P001.0503;04619 P001.0504;04808 P001.0486;05331 P001.0488;05615 P001.0490;06549 P001.0492;04827 P001.0505;05359 P001.0506;05643 P001.0507;06584 P001.0508;07188 P001.0494;07558 P001.0496;07706 P001.0498;08059 P001.0500"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00854 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5450481) 67108864, degreeTerms% "00854 1;00858 -1;03896 -1;04049 -1;04531 -1;04619 -1;05036 -1;05331 -1;06297 -1;06549 -1;05054 -1;05359 -1;06332 -1;06584 -1;07468 -1;07558 -1;07859 -1;08059 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00858 P001.0452;03896 P001.0519;04049 P001.0502;04531 P001.0510;04619 P001.0504;05036 P001.0487;05331 P001.0488;06297 P001.0491;06549 P001.0492;05054 P001.0521;05359 P001.0506;06332 P001.0512;06584 P001.0508;07468 P001.0495;07558 P001.0496;07859 P001.0499;08059 P001.0500"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00854 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1081443) 33554432, degreeTerms% "00854 1;00857 -1;03941 -1;04115 -1;04531 -1;04619 -1;05441 -1;05615 -1;06297 -1;06549 -1;05465 -1;05643 -1;06332 -1;06584 -1;07622 -1;07706 -1;07859 -1;08059 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00857 P001.0452;03941 P001.0513;04115 P001.0503;04531 P001.0510;04619 P001.0504;05441 P001.0489;05615 P001.0490;06297 P001.0491;06549 P001.0492;05465 P001.0514;05643 P001.0507;06332 P001.0512;06584 P001.0508;07622 P001.0497;07706 P001.0498;07859 P001.0499;08059 P001.0500"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00854 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-178525) 33554432, degreeTerms% "00854 1;00856 -1;04726 -1;04808 -1;05036 -1;05331 -1;05441 -1;05615 -1;06297 -1;06549 -1;07070 -1;07188 -1;07468 -1;07558 -1;07622 -1;07706 -1;07859 -1;08059 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00856 P001.0452;04726 P001.0485;04808 P001.0486;05036 P001.0487;05331 P001.0488;05441 P001.0489;05615 P001.0490;06297 P001.0491;06549 P001.0492;07070 P001.0493;07188 P001.0494;07468 P001.0495;07558 P001.0496;07622 P001.0497;07706 P001.0498;07859 P001.0499;08059 P001.0500"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00854 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1715413) 33554432, degreeTerms% "00854 1;00855 -1;04738 -1;04827 -1;05054 -1;05359 -1;05465 -1;05643 -1;06332 -1;06584 -1;07070 -1;07188 -1;07468 -1;07558 -1;07622 -1;07706 -1;07859 -1;08059 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00855 P001.0452;04738 P001.0515;04827 P001.0505;05054 P001.0521;05359 P001.0506;05465 P001.0514;05643 P001.0507;06332 P001.0512;06584 P001.0508;07070 P001.0493;07188 P001.0494;07468 P001.0495;07558 P001.0496;07622 P001.0497;07706 P001.0498;07859 P001.0499;08059 P001.0500"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03823 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-24516214182059781514113482111) 633825300114114700748351602688, degreeTerms% "03823 1;03828 -1;15946 -1;15987 -1;15998 -1;16161 -1;16194 -1;16320 -1;16364 -1;16599 -1;16198 -2;16325 -2;16369 -2;16605 -2;16807 -2;17099 -2;17154 -2;17374 -2;16810 -1;17103 -1;17158 -1;17379 -1;17478 -1;17540 -1;17566 -1;17621 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03828 P001.0501;15946 P004.1304;15987 P004.1305;15998 P004.1306;16161 P004.1307;16194 P004.1308;16320 P004.1309;16364 P004.1310;16599 P004.1311;16198 P004.1312;16325 P004.1313;16369 P004.1314;16605 P004.1315;16807 P004.1316;17099 P004.1317;17154 P004.1318;17374 P004.1319;16198 P004.1320;16325 P004.1321;16369 P004.1322;16605 P004.1323;16807 P004.1324;17099 P004.1325;17154 P004.1326;17374 P004.1327;16810 P004.1328;17103 P004.1329;17158 P004.1330;17379 P004.1331;17478 P004.1332;17540 P004.1333;17566 P004.1334;17621 P004.1335"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.DegreeTransfer.Extensions.x4_61_0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03823 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (2485889) 67108864, degreeTerms% "03823 1;03827 -1;15961 -1;15987 -1;16146 -1;16161 -1;16269 -1;16320 -1;16562 -1;16599 -1;16274 -2;16325 -2;16568 -2;16605 -2;17068 -2;17099 -2;17335 -2;17374 -2;17072 -1;17103 -1;17340 -1;17379 -1;17525 -1;17540 -1;17590 -1;17621 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03827 P001.0501;15961 P004.1336;15987 P004.1305;16146 P004.1337;16161 P004.1307;16269 P004.1338;16320 P004.1309;16562 P004.1339;16599 P004.1311;16274 P004.1340;16325 P004.1313;16568 P004.1341;16605 P004.1315;17068 P004.1342;17099 P004.1317;17335 P004.1343;17374 P004.1319;16274 P004.1344;16325 P004.1321;16568 P004.1345;16605 P004.1323;17068 P004.1346;17099 P004.1325;17335 P004.1347;17374 P004.1327;17072 P004.1348;17103 P004.1329;17340 P004.1349;17379 P004.1331;17525 P004.1350;17540 P004.1333;17590 P004.1351;17621 P004.1335"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.DegreeTransfer.Extensions.x4_61_1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03823 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (180312582142390221473058104145757) 5111167220120220946834707324076032, degreeTerms% "03823 1;03826 -1;15970 -1;15998 -1;16146 -1;16161 -1;16337 -1;16364 -1;16562 -1;16599 -1;16342 -2;16369 -2;16568 -2;16605 -2;17123 -2;17154 -2;17335 -2;17374 -2;17127 -1;17158 -1;17340 -1;17379 -1;17551 -1;17566 -1;17590 -1;17621 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03826 P001.0501;15970 P004.1352;15998 P004.1306;16146 P004.1337;16161 P004.1307;16337 P004.1365;16364 P004.1310;16562 P004.1339;16599 P004.1311;16342 P004.1373;16369 P004.1314;16568 P004.1341;16605 P004.1315;17123 P004.1355;17154 P004.1318;17335 P004.1343;17374 P004.1319;16342 P004.1374;16369 P004.1322;16568 P004.1345;16605 P004.1323;17123 P004.1357;17154 P004.1326;17335 P004.1347;17374 P004.1327;17127 P004.1358;17158 P004.1330;17340 P004.1349;17379 P004.1331;17551 P004.1359;17566 P004.1334;17590 P004.1351;17621 P004.1335"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.DegreeTransfer.Extensions.x4_61_2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03823 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (636784224427366794220236288585653) 15333501660360662840504121972228096, degreeTerms% "03823 1;03825 -1;16180 -1;16194 -1;16269 -1;16320 -1;16337 -1;16364 -1;16562 -1;16599 -1;16783 -2;16807 -2;17068 -2;17099 -2;17123 -2;17154 -2;17335 -2;17374 -2;17460 -1;17478 -1;17525 -1;17540 -1;17551 -1;17566 -1;17590 -1;17621 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03825 P001.0501;16180 P004.1375;16194 P004.1308;16269 P004.1338;16320 P004.1309;16337 P004.1365;16364 P004.1310;16562 P004.1339;16599 P004.1311;16783 P004.1362;16807 P004.1316;17068 P004.1342;17099 P004.1317;17123 P004.1355;17154 P004.1318;17335 P004.1343;17374 P004.1319;16783 P004.1363;16807 P004.1324;17068 P004.1346;17099 P004.1325;17123 P004.1357;17154 P004.1326;17335 P004.1347;17374 P004.1327;17460 P004.1364;17478 P004.1332;17525 P004.1350;17540 P004.1333;17551 P004.1359;17566 P004.1334;17590 P004.1351;17621 P004.1335"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03823 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (6129249) 67108864, degreeTerms% "03823 1;03824 -1;16183 -1;16198 -1;16274 -1;16325 -1;16342 -1;16369 -1;16568 -1;16605 -1;16783 -1;16807 -1;17068 -1;17099 -1;17123 -1;17154 -1;17335 -1;17374 -1;16786 -1;16810 -1;17072 -1;17103 -1;17127 -1;17158 -1;17340 -1;17379 -1;17460 -1;17478 -1;17525 -1;17540 -1;17551 -1;17566 -1;17590 -1;17621 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03824 P004.1366;16183 P004.1367;16198 P004.1312;16274 P004.1340;16325 P004.1313;16342 P004.1373;16369 P004.1314;16568 P004.1341;16605 P004.1315;16783 P004.1362;16807 P004.1316;17068 P004.1342;17099 P004.1317;17123 P004.1355;17154 P004.1318;17335 P004.1343;17374 P004.1319;16786 P004.1368;16810 P004.1328;17072 P004.1348;17103 P004.1329;17127 P004.1358;17158 P004.1330;17340 P004.1349;17379 P004.1331;17460 P004.1364;17478 P004.1332;17525 P004.1350;17540 P004.1333;17551 P004.1359;17566 P004.1334;17590 P004.1351;17621 P004.1335"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.DegreeTransfer.Extensions.x4_61_4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03823 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (6129249) 67108864, degreeTerms% "03823 1;03824 -1;16183 -1;16198 -1;16274 -1;16325 -1;16342 -1;16369 -1;16568 -1;16605 -1;16783 -1;16807 -1;17068 -1;17099 -1;17123 -1;17154 -1;17335 -1;17374 -1;16786 -1;16810 -1;17072 -1;17103 -1;17127 -1;17158 -1;17340 -1;17379 -1;17460 -1;17478 -1;17525 -1;17540 -1;17551 -1;17566 -1;17590 -1;17621 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03824 P004.1366;16183 P004.1367;16198 P004.1312;16274 P004.1340;16325 P004.1313;16342 P004.1373;16369 P004.1314;16568 P004.1341;16605 P004.1315;16783 P004.1362;16807 P004.1316;17068 P004.1342;17099 P004.1317;17123 P004.1355;17154 P004.1318;17335 P004.1343;17374 P004.1319;16786 P004.1368;16810 P004.1328;17072 P004.1348;17103 P004.1329;17127 P004.1358;17158 P004.1330;17340 P004.1349;17379 P004.1331;17460 P004.1364;17478 P004.1332;17525 P004.1350;17540 P004.1333;17551 P004.1359;17566 P004.1334;17590 P004.1351;17621 P004.1335"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.DegreeTransfer.Extensions.x4_61_4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-12503719) 67108864, degreeTerms% "00001 1;00002 -1;00027 -1;00074 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00002 P001.0469;00027 P001.0470;00074 P001.0443"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1160419) 8388608, degreeTerms% "00001 1;00006 -1;00017 -1;00074 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00006 P001.0469;00017 P001.0442;00074 P001.0443"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00015 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1709809) 67108864, degreeTerms% "00015 1;00016 -1;00234 -1;00407 -1;00473 -1;00578 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00016 P001.0442;00234 P001.0450;00407 P001.0472;00473 P001.0446;00578 P001.0447"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00015 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1474341) 67108864, degreeTerms% "00015 1;00030 -1;00116 -1;00407 -1;00272 -1;00578 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00030 P001.0442;00116 P001.0471;00272 P001.0445;00407 P001.0472;00578 P001.0447"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows01616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01632

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00015 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-403789) 67108864, degreeTerms% "00015 1;00020 -1;00164 -1;00473 -1;00272 -1;00578 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00020 P001.0442;00164 P001.0444;00272 P001.0445;00473 P001.0446;00578 P001.0447"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00231 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-334375) 33554432, degreeTerms% "00231 1;00234 -1;00875 -1;01252 -1;01429 -1;02259 -1;01911 -1;02158 -1;02783 -1;03064 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00234 P001.0464;00875 P001.0465;01252 P001.0453;01911 P001.0461;02158 P001.0516;01429 P001.0466;02259 P001.0457;02783 P001.0517;03064 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00231 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (10491) 8388608, degreeTerms% "00231 1;00244 -1;00816 -1;01252 -1;01974 -1;02259 -1;01377 -1;02158 -1;02722 -1;03064 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00244 P001.0464;00816 P001.0452;01252 P001.0453;01377 P001.0518;02158 P001.0516;01974 P001.0456;02259 P001.0457;02722 P001.0458;03064 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00231 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1336191) 67108864, degreeTerms% "00231 1;00232 -1;01011 -1;01429 -1;01974 -1;02259 -1;02515 -1;02783 -1;02722 -1;03064 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00232 P001.0464;01011 P001.0474;01974 P001.0456;01429 P001.0466;02259 P001.0457;02515 P001.0467;02722 P001.0458;02783 P001.0517;03064 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00231 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2115547) 67108864, degreeTerms% "00231 1;00233 -1;01082 -1;01911 -1;01377 -1;02158 -1;02515 -1;02783 -1;02722 -1;03064 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00233 P001.0464;01082 P001.0460;01377 P001.0518;01911 P001.0461;02158 P001.0516;02515 P001.0467;02722 P001.0458;02783 P001.0517;03064 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00871 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-506655) 16777216, degreeTerms% "00871 1;00875 -1;03833 -1;04067 -1;04121 -1;04636 -1;04839 -2;05394 -2;05685 -2;06654 -2;07214 -1;07563 -1;07710 -1;08065 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00875 P001.0452;03833 P001.0501;04067 P001.0502;04121 P001.0503;04636 P001.0504;04839 P001.0486;05394 P001.0488;05685 P001.0490;06654 P001.0492;04839 P001.0505;05394 P001.0506;05685 P001.0507;06654 P001.0508;07214 P001.0494;07563 P004.1378;07710 P004.1379;08065 P001.0500"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00871 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (220185) 16777216, degreeTerms% "00871 1;00874 -1;03886 -1;04067 -1;04543 -1;04636 -1;05049 -2;05394 -2;06402 -2;06654 -2;07473 -1;07563 -1;07865 -1;08065 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00874 P001.0452;03886 P001.0519;04067 P001.0502;04543 P001.0510;04636 P001.0504;05049 P001.0520;05394 P001.0488;06402 P001.0491;06654 P001.0492;05049 P001.0521;05394 P001.0506;06402 P001.0512;06654 P001.0508;07473 P004.1380;07563 P004.1378;07865 P001.0499;08065 P001.0500"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00871 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-452753) 33554432, degreeTerms% "00871 1;00873 -1;03954 -1;04121 -1;04543 -1;04636 -1;05484 -2;05685 -2;06402 -2;06654 -2;07626 -1;07710 -1;07865 -1;08065 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00873 P001.0452;03954 P001.0513;04121 P001.0503;04543 P001.0510;04636 P001.0504;05484 P001.0489;05685 P001.0490;06402 P001.0491;06654 P001.0492;05484 P001.0514;05685 P001.0507;06402 P001.0512;06654 P001.0508;07626 P004.1381;07710 P004.1379;07865 P001.0499;08065 P001.0500"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00871 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1348557) 67108864, degreeTerms% "00871 1;00872 -1;04745 -1;04839 -1;05049 -1;05394 -1;05484 -1;05685 -1;06402 -1;06654 -1;07096 -1;07214 -1;07473 -1;07563 -1;07626 -1;07710 -1;07865 -1;08065 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00872 P001.0484;04745 P001.0522;04839 P001.0486;05049 P001.0520;05394 P001.0488;05484 P001.0489;05685 P001.0490;06402 P001.0491;06654 P001.0492;07096 P001.0493;07214 P001.0494;07473 P004.1380;07563 P004.1378;07626 P004.1381;07710 P004.1379;07865 P001.0499;08065 P001.0500"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00871 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1348557) 67108864, degreeTerms% "00871 1;00872 -1;04745 -1;04839 -1;05049 -1;05394 -1;05484 -1;05685 -1;06402 -1;06654 -1;07096 -1;07214 -1;07473 -1;07563 -1;07626 -1;07710 -1;07865 -1;08065 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00872 P001.0484;04745 P001.0522;04839 P001.0486;05049 P001.0520;05394 P001.0488;05484 P001.0489;05685 P001.0490;06402 P001.0491;06654 P001.0492;07096 P001.0493;07214 P001.0494;07473 P004.1380;07563 P004.1378;07626 P004.1381;07710 P004.1379;07865 P001.0499;08065 P001.0500"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03829 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-412841600573688508784578620499) 10141204801825835211973625643008, degreeTerms% "03829 1;03833 -1;15947 -1;15990 -1;15999 -1;16164 -1;16200 -3;16330 -3;16375 -3;16615 -3;16814 -3;17110 -3;17165 -3;17390 -3;17482 -1;17541 -1;17567 -1;17622 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03833 P001.0501;15947 P004.1304;15990 P004.1305;15999 P004.1306;16164 P004.1307;16200 P004.1308;16330 P004.1309;16375 P004.1310;16615 P004.1311;16200 P004.1312;16330 P004.1313;16375 P004.1314;16615 P004.1315;16814 P004.1316;17110 P004.1317;17165 P004.1318;17390 P004.1319;16200 P004.1320;16330 P004.1321;16375 P004.1322;16615 P004.1323;16814 P004.1324;17110 P004.1325;17165 P004.1326;17390 P004.1327;16814 P004.1328;17110 P004.1329;17165 P004.1330;17390 P004.1331;17482 P004.1332;17541 P004.1333;17567 P004.1334;17622 P004.1335"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_61_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03829 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (472571040316135439973380099561884199) 24288266630011289939358529204009304064, degreeTerms% "03829 1;03832 -1;15962 -1;15990 -1;16148 -1;16164 -1;16279 -3;16330 -3;16578 -3;16615 -3;17079 -3;17110 -3;17351 -3;17390 -3;17526 -1;17541 -1;17591 -1;17622 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03832 P001.0501;15962 P004.1336;15990 P004.1305;16148 P004.1337;16164 P004.1307;16279 P004.1338;16330 P004.1309;16578 P004.1339;16615 P004.1311;16279 P004.1340;16330 P004.1313;16578 P004.1341;16615 P004.1315;17079 P004.1342;17110 P004.1317;17351 P004.1343;17390 P004.1319;16279 P004.1344;16330 P004.1321;16578 P004.1345;16615 P004.1323;17079 P004.1346;17110 P004.1325;17351 P004.1347;17390 P004.1327;17079 P004.1348;17110 P004.1329;17351 P004.1349;17390 P004.1331;17526 P004.1350;17541 P004.1333;17591 P004.1351;17622 P004.1335"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_61_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03829 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (6603983198876093388794422973) 2535301200456458802993406410752, degreeTerms% "03829 1;03831 -1;15972 -1;15999 -1;16148 -1;16164 -1;16345 -3;16375 -3;16578 -3;16615 -3;17134 -3;17165 -3;17351 -3;17390 -3;17552 -1;17567 -1;17591 -1;17622 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03831 P001.0501;15972 P004.1352;15999 P004.1306;16148 P004.1337;16164 P004.1307;16345 P004.1365;16375 P004.1310;16578 P004.1339;16615 P004.1311;16345 P004.1373;16375 P004.1314;16578 P004.1341;16615 P004.1315;17134 P004.1355;17165 P004.1318;17351 P004.1343;17390 P004.1319;16345 P004.1374;16375 P004.1322;16578 P004.1345;16615 P004.1323;17134 P004.1357;17165 P004.1326;17351 P004.1347;17390 P004.1327;17134 P004.1358;17165 P004.1330;17351 P004.1349;17390 P004.1331;17552 P004.1359;17567 P004.1334;17591 P004.1351;17622 P004.1335"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_61_2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03829 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-635071384493989435930320331139052263) 24288266630011289939358529204009304064, degreeTerms% "03829 1;03830 -1;16184 -1;16200 -1;16279 -1;16330 -1;16345 -1;16375 -1;16578 -1;16615 -1;16790 -2;16814 -2;17079 -2;17110 -2;17134 -2;17165 -2;17351 -2;17390 -2;17464 -1;17482 -1;17526 -1;17541 -1;17552 -1;17567 -1;17591 -1;17622 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03830 P004.1360;16184 P004.1361;16200 P004.1308;16279 P004.1338;16330 P004.1309;16345 P004.1365;16375 P004.1310;16578 P004.1339;16615 P004.1311;16790 P004.1362;16814 P004.1316;17079 P004.1342;17110 P004.1317;17134 P004.1355;17165 P004.1318;17351 P004.1343;17390 P004.1319;16790 P004.1363;16814 P004.1324;17079 P004.1346;17110 P004.1325;17134 P004.1357;17165 P004.1326;17351 P004.1347;17390 P004.1327;17464 P004.1364;17482 P004.1332;17526 P004.1350;17541 P004.1333;17552 P004.1359;17567 P004.1334;17591 P004.1351;17622 P004.1335"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03829 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1754709) 67108864, degreeTerms% "03829 1;03830 -1;16184 -1;16200 -1;16279 -1;16330 -1;16345 -1;16375 -1;16578 -1;16615 -1;16790 -2;16814 -2;17079 -2;17110 -2;17134 -2;17165 -2;17351 -2;17390 -2;17464 -1;17482 -1;17526 -1;17541 -1;17552 -1;17567 -1;17591 -1;17622 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03830 P004.1360;16184 P004.1361;16200 P004.1308;16279 P004.1338;16330 P004.1309;16345 P004.1365;16375 P004.1310;16578 P004.1339;16615 P004.1311;16790 P004.1362;16814 P004.1316;17079 P004.1342;17110 P004.1317;17134 P004.1355;17165 P004.1318;17351 P004.1343;17390 P004.1319;16790 P004.1363;16814 P004.1324;17079 P004.1346;17110 P004.1325;17134 P004.1357;17165 P004.1326;17351 P004.1347;17390 P004.1327;17464 P004.1364;17482 P004.1332;17526 P004.1350;17541 P004.1333;17552 P004.1359;17567 P004.1334;17591 P004.1351;17622 P004.1335"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03829 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1754709) 67108864, degreeTerms% "03829 1;03830 -1;16184 -1;16200 -1;16279 -1;16330 -1;16345 -1;16375 -1;16578 -1;16615 -1;16790 -2;16814 -2;17079 -2;17110 -2;17134 -2;17165 -2;17351 -2;17390 -2;17464 -1;17482 -1;17526 -1;17541 -1;17552 -1;17567 -1;17591 -1;17622 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03830 P004.1360;16184 P004.1361;16200 P004.1308;16279 P004.1338;16330 P004.1309;16345 P004.1365;16375 P004.1310;16578 P004.1339;16615 P004.1311;16790 P004.1362;16814 P004.1316;17079 P004.1342;17110 P004.1317;17134 P004.1355;17165 P004.1318;17351 P004.1343;17390 P004.1319;16790 P004.1363;16814 P004.1324;17079 P004.1346;17110 P004.1325;17134 P004.1357;17165 P004.1326;17351 P004.1347;17390 P004.1327;17464 P004.1364;17482 P004.1332;17526 P004.1350;17541 P004.1333;17552 P004.1359;17567 P004.1334;17591 P004.1351;17622 P004.1335"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows01632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01648

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 3, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00081 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3522645) 67108864, degreeTerms% "00081 1;00083 -1;00303 -1;00536 -1;00609 -1;00689 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00083 P001.0443;00303 P001.0477;00536 P001.0478;00609 P001.0479;00689 P001.0480"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 3, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00081 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2796171) 67108864, degreeTerms% "00081 1;00089 -1;00288 -1;00536 -1;00584 -1;00689 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00089 P001.0443;00288 P001.0481;00536 P001.0478;00584 P001.0482;00689 P001.0480"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 3, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00081 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-946091) 67108864, degreeTerms% "00081 1;00082 -1;00455 -1;00609 -1;00584 -1;00689 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00082 P001.0443;00455 P001.0483;00584 P001.0482;00609 P001.0479;00689 P001.0480"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00299 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1629447) 33554432, degreeTerms% "00299 1;00303 -1;00891 -1;01461 -1;01540 -1;02291 -1;02435 -1;02805 -1;02944 -1;03355 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00303 P001.0481;00891 P001.0523;01461 P001.0524;01540 P001.0525;02291 P001.0526;02435 P001.0527;02805 P001.0528;02944 P001.0529;03355 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00299 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1647613) 33554432, degreeTerms% "00299 1;00302 -1;01118 -1;01461 -1;02048 -1;02291 -1;02563 -1;02805 -1;03109 -1;03355 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00302 P001.0481;01118 P001.0531;01461 P001.0524;02048 P001.0532;02291 P001.0526;02563 P001.0533;02805 P001.0528;03109 P001.0534;03355 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00299 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-135603) 33554432, degreeTerms% "00299 1;00301 -1;01182 -1;01540 -1;02048 -1;02291 -1;02737 -1;02944 -1;03109 -1;03355 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00301 P001.0481;01182 P001.0535;01540 P001.0525;02048 P001.0532;02291 P001.0526;02737 P001.0536;02944 P001.0529;03109 P001.0534;03355 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00299 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1951517) 67108864, degreeTerms% "00299 1;00300 -1;01968 -1;02435 -1;02563 -1;02805 -1;02737 -1;02944 -1;03109 -1;03355 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00300 P001.0481;01968 P001.0537;02435 P001.0527;02563 P001.0533;02805 P001.0528;02737 P001.0536;02944 P001.0529;03109 P001.0534;03355 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00887 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (231379) 33554432, degreeTerms% "00887 1;00891 -1;03838 -1;04131 -1;04155 -1;04646 -1;04857 -2;05692 -2;05746 -2;06861 -2;07330 -1;07916 -1;07954 -1;08162 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00891 P001.0523;03838 P001.0538;04131 P001.0539;04155 P001.0540;04646 P001.0541;04857 P001.0542;05692 P001.0543;05746 P001.0544;06861 P001.0545;04857 P001.0546;05692 P001.0547;05746 P001.0548;06861 P001.0549;07330 P001.0550;07916 P001.0551;07954 P001.0552;08162 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00887 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-304487) 67108864, degreeTerms% "00887 1;00890 -1;03972 -1;04131 -1;04565 -1;04646 -1;05496 -2;05692 -2;06661 -2;06861 -2;07716 -1;07916 -1;08072 -1;08162 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00890 P001.0523;03972 P001.0554;04131 P001.0539;04565 P001.0555;04646 P001.0541;05496 P001.0556;05692 P001.0543;06661 P001.0557;06861 P001.0545;05496 P001.0558;05692 P001.0547;06661 P001.0559;06861 P001.0549;07716 P001.0560;07916 P001.0551;08072 P001.0561;08162 P001.0553"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00887 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (278867) 33554432, degreeTerms% "00887 1;00889 -1;04003 -1;04155 -1;04565 -1;04646 -1;05587 -2;05746 -2;06661 -2;06861 -2;07754 -1;07954 -1;08072 -1;08162 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00889 P001.0523;04003 P001.0562;04155 P001.0540;04565 P001.0555;04646 P001.0541;05587 P001.0563;05746 P001.0544;06661 P001.0557;06861 P001.0545;05587 P001.0564;05746 P001.0548;06661 P001.0559;06861 P001.0549;07754 P001.0565;07954 P001.0552;08072 P001.0561;08162 P001.0553"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00887 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-24971) 4194304, degreeTerms% "00887 1;00888 -1;04788 -1;04857 -1;05496 -1;05692 -1;05587 -1;05746 -1;06661 -1;06861 -1;07220 -1;07330 -1;07716 -1;07916 -1;07754 -1;07954 -1;08072 -1;08162 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00888 P001.0566;04788 P001.0567;04857 P001.0542;05496 P001.0556;05692 P001.0543;05587 P001.0563;05746 P001.0544;06661 P001.0557;06861 P001.0545;07220 P001.0568;07330 P001.0550;07716 P001.0560;07916 P001.0551;07754 P001.0565;07954 P001.0552;08072 P001.0561;08162 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00887 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-24971) 4194304, degreeTerms% "00887 1;00888 -1;04788 -1;04857 -1;05496 -1;05692 -1;05587 -1;05746 -1;06661 -1;06861 -1;07220 -1;07330 -1;07716 -1;07916 -1;07754 -1;07954 -1;08072 -1;08162 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00888 P001.0566;04788 P001.0567;04857 P001.0542;05496 P001.0556;05692 P001.0543;05587 P001.0563;05746 P001.0544;06661 P001.0557;06861 P001.0545;07220 P001.0568;07330 P001.0550;07716 P001.0560;07916 P001.0551;07754 P001.0565;07954 P001.0552;08072 P001.0561;08162 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03834 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1267645) 33554432, degreeTerms% "03834 1;03838 -1;15948 -1;16001 -1;16005 -1;16166 -1;16203 -3;16376 -3;16384 -3;16648 -3;16840 -3;17205 -3;17212 -3;17425 -3;17502 -1;17599 -1;17605 -1;17640 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03838 P001.0538;15948 P004.1382;16001 P004.1383;16005 P004.1384;16166 P004.1385;16203 P004.1386;16376 P004.1387;16384 P004.1388;16648 P004.1389;16203 P004.1390;16376 P004.1391;16384 P004.1392;16648 P004.1393;16840 P004.1394;17205 P004.1395;17212 P004.1396;17425 P004.1397;16203 P004.1398;16376 P004.1399;16384 P004.1400;16648 P004.1401;16840 P004.1402;17205 P004.1403;17212 P004.1404;17425 P004.1405;16840 P004.1406;17205 P004.1407;17212 P004.1408;17425 P004.1409;17502 P004.1410;17599 P004.1411;17605 P004.1412;17640 P004.1413"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03834 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (263969) 33554432, degreeTerms% "03834 1;03837 -1;15975 -1;16001 -1;16152 -1;16166 -1;16347 -3;16376 -3;16616 -3;16648 -3;17166 -3;17205 -3;17391 -3;17425 -3;17568 -1;17599 -1;17623 -1;17640 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03837 P001.0538;15975 P004.1414;16001 P004.1383;16152 P004.1415;16166 P004.1385;16347 P004.1416;16376 P004.1387;16616 P004.1417;16648 P004.1389;16347 P004.1418;16376 P004.1391;16616 P004.1419;16648 P004.1393;17166 P004.1420;17205 P004.1395;17391 P004.1421;17425 P004.1397;16347 P004.1422;16376 P004.1399;16616 P004.1423;16648 P004.1401;17166 P004.1424;17205 P004.1403;17391 P004.1425;17425 P004.1405;17166 P004.1426;17205 P004.1407;17391 P004.1427;17425 P004.1409;17568 P004.1428;17599 P004.1411;17623 P004.1429;17640 P004.1413"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03834 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1113187) 67108864, degreeTerms% "03834 1;03836 -1;15980 -1;16005 -1;16152 -1;16166 -1;16360 -3;16384 -3;16616 -3;16648 -3;17173 -3;17212 -3;17391 -3;17425 -3;17574 -1;17605 -1;17623 -1;17640 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03836 P001.0538;15980 P004.1430;16005 P004.1384;16152 P004.1415;16166 P004.1385;16360 P004.1431;16384 P004.1388;16616 P004.1417;16648 P004.1389;16360 P004.1432;16384 P004.1392;16616 P004.1419;16648 P004.1393;17173 P004.1433;17212 P004.1396;17391 P004.1421;17425 P004.1397;16360 P004.1434;16384 P004.1400;16616 P004.1423;16648 P004.1401;17173 P004.1435;17212 P004.1404;17391 P004.1425;17425 P004.1405;17173 P004.1436;17212 P004.1408;17391 P004.1427;17425 P004.1409;17574 P004.1437;17605 P004.1412;17623 P004.1429;17640 P004.1413"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.Extensions.x4_63_2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03834 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (19167) 67108864, degreeTerms% "03834 1;03835 -1;16191 -1;16203 -1;16347 -1;16376 -1;16360 -1;16384 -1;16616 -1;16648 -1;16815 -2;16840 -2;17166 -2;17205 -2;17173 -2;17212 -2;17391 -2;17425 -2;17483 -1;17502 -1;17568 -1;17599 -1;17574 -1;17605 -1;17623 -1;17640 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03835 P004.1438;16191 P004.1439;16203 P004.1386;16347 P004.1416;16376 P004.1387;16360 P004.1431;16384 P004.1388;16616 P004.1417;16648 P004.1389;16815 P004.1440;16840 P004.1394;17166 P004.1420;17205 P004.1395;17173 P004.1433;17212 P004.1396;17391 P004.1421;17425 P004.1397;16815 P004.1441;16840 P004.1402;17166 P004.1424;17205 P004.1403;17173 P004.1435;17212 P004.1404;17391 P004.1425;17425 P004.1405;17483 P004.1442;17502 P004.1410;17568 P004.1428;17599 P004.1411;17574 P004.1437;17605 P004.1412;17623 P004.1429;17640 P004.1413"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows01648
end
