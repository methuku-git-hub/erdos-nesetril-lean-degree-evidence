module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R000
public import ENReplay.DegreeTransfer.R004
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import ENReplay.Keys.P001
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761
public import ENReplay.Keys.P026
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P054

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06044 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-527209) 16777216, degreeTerms% "06044 1;06047 -1;18003 -1;18629 -1;19398 -1;19543 -1;22668 -1;22906 -1;23211 -1;23272 -1;24689 -1;25862 -1;26534 -1;26765 -1;30412 -1;30452 -1;30886 -1;30935 -1;27411 -1;28270 -1;27532 -1;28337 -1;31305 -1;31345 -1;31645 -1;31694 -1;32154 -1;32206 -1;32261 -1;32327 -1;32366 -1;32414 -1;32462 -1;32520 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06047 R004.1301;18003 R004.1370;18629 R004.1375;19398 R004.1336;19543 R004.1307;22668 R004.1352;22906 R004.1308;23211 R004.1337;23272 R004.1309;24689 R004.1360;25862 R004.1377;26534 R004.1340;26765 R004.1315;30412 R004.1354;30452 R004.1316;30886 R004.1341;30935 R004.1317;27411 R004.1364;28270 R004.1369;27532 R004.1344;28337 R004.1323;31305 R004.1366;31345 R004.1324;31645 R004.1365;31694 R004.1325;32154 R004.1380;32206 R004.1330;32261 R004.1348;32327 R004.1331;32366 R004.1358;32414 R004.1332;32462 R004.1349;32520 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06044 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1216291) 67108864, degreeTerms% "06044 1;06046 -1;21641 -1;22077 -1;24168 -1;24284 -1;24676 -1;25854 -1;26519 -1;26750 -1;24689 -1;25862 -1;26534 -1;26765 -1;30412 -1;30452 -1;30886 -1;30935 -1;23499 -1;32053 -1;32080 -1;32124 -1;32152 -1;32203 -1;32258 -1;32324 -1;32154 -1;32206 -1;32261 -1;32327 -1;32366 -1;32414 -1;32462 -1;32520 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06046 R004.1301;21641 R004.1359;22077 R004.1310;24168 R004.1338;24284 R004.1311;24676 R004.1353;25854 R004.1312;26519 R004.1339;26750 R004.1313;24689 R004.1360;25862 R004.1377;26534 R004.1340;26765 R004.1315;30412 R004.1354;30452 R004.1316;30886 R004.1341;30935 R004.1317;23499 R004.1361;32053 R004.1326;32080 R004.1378;32124 R004.1327;32152 R004.1357;32203 R004.1328;32258 R004.1347;32324 R004.1329;32154 R004.1380;32206 R004.1330;32261 R004.1348;32327 R004.1331;32366 R004.1358;32414 R004.1332;32462 R004.1349;32520 R004.1333"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06044 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-103529) 8388608, degreeTerms% "06044 1;06045 -1;22048 -1;25130 -1;24548 -1;25162 -1;27400 -1;28263 -1;27517 -1;28320 -1;27411 -1;28270 -1;27532 -1;28337 -1;31305 -1;31345 -1;31645 -1;31694 -1;23499 -1;32053 -1;32080 -1;32124 -1;32152 -1;32203 -1;32258 -1;32324 -1;32154 -1;32206 -1;32261 -1;32327 -1;32366 -1;32414 -1;32462 -1;32520 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06045 R004.1301;22048 R004.1363;25130 R004.1367;24548 R004.1342;25162 R004.1319;27400 R004.1372;28263 R004.1368;27517 R004.1343;28320 R004.1321;27411 R004.1364;28270 R004.1369;27532 R004.1344;28337 R004.1323;31305 R004.1366;31345 R004.1324;31645 R004.1365;31694 R004.1325;23499 R004.1361;32053 R004.1326;32080 R004.1378;32124 R004.1327;32152 R004.1357;32203 R004.1328;32258 R004.1347;32324 R004.1329;32154 R004.1380;32206 R004.1330;32261 R004.1348;32327 R004.1331;32366 R004.1358;32414 R004.1332;32462 R004.1349;32520 R004.1333"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00399 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2160269) 67108864, degreeTerms% "00399 1;00412 -1;00944 -1;01621 -2;02362 -1;02427 -1;02927 -2;03465 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00412 P001.0481;00944 P001.0523;01621 P001.0524;01621 P001.0525;02362 P001.0526;02427 P001.0577;02927 P001.0528;02927 P001.0570;03465 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00399 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-593889) 16777216, degreeTerms% "00399 1;00403 -1;01239 -1;01621 -1;02150 -1;02362 -1;02623 -1;02927 -1;03219 -1;03465 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00403 P001.0571;01239 P001.0572;01621 P001.0524;02150 P001.0532;02362 P001.0526;02623 P001.0573;02927 P001.0528;03219 P001.0534;03465 P001.0530"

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-593889) 16777216, degreeTerms% "00399 1;00403 -1;01239 -1;01621 -1;02150 -1;02362 -1;02623 -1;02927 -1;03219 -1;03465 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00399 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-83707) 4194304, degreeTerms% "00399 1;00400 -1;01843 -1;02427 -1;02623 -2;02927 -2;03219 -1;03465 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00400 P001.0481;01843 P001.0537;02427 P001.0577;02623 P001.0573;02927 P001.0528;02623 P001.0536;02927 P001.0570;03219 P001.0534;03465 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01833 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-946657) 67108864, degreeTerms% "01833 1;01834 -1;06056 -1;07250 -1;09538 -2;09908 -2;12800 -1;13109 -1;12320 -1;12374 -1;12546 -2;12673 -2;12961 -1;13320 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01834 P002.0921;06056 P002.0951;12320 R004.1382;07250 P002.0942;12374 P002.0931;09538 P002.0949;12546 P002.0953;09908 P002.0943;12673 P002.0933;09538 P002.0952;12546 P002.0954;09908 P002.0944;12673 P002.0935;12800 P002.0950;12961 P002.0936;13109 P002.0945;13320 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01833 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1654853) 67108864, degreeTerms% "01833 1;01840 -1;04753 -1;07250 -1;07131 -2;09908 -2;11944 -1;13109 -1;06070 -1;12374 -1;08657 -2;12673 -2;12020 -1;13320 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01840 P002.0921;04753 P002.0938;06070 P002.0923;07131 P002.0939;08657 P002.0925;07131 P002.0940;08657 P002.0927;11944 P002.0941;12020 P002.0929;07250 P002.0942;12374 P002.0931;09908 P002.0943;12673 P002.0933;09908 P002.0944;12673 P002.0935;13109 P002.0945;13320 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01833 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-208917) 33554432, degreeTerms% "01833 1;01836 -1;05173 -1;09538 -1;07131 -1;09908 -1;08539 -1;12800 -1;11944 -1;13109 -1;06208 -1;12546 -1;08657 -1;12673 -1;09089 -1;12961 -1;12020 -1;13320 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01836 P002.0946;05173 P002.0947;06208 P002.0924;07131 P002.0939;08657 P002.0925;08539 P002.0948;09089 P002.0928;11944 P002.0941;12020 P002.0929;09538 P002.0949;12546 P002.0953;09908 P002.0943;12673 P002.0933;12800 P002.0950;12961 P002.0936;13109 P002.0945;13320 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-208917) 33554432, degreeTerms% "01833 1;01836 -1;05173 -1;09538 -1;07131 -1;09908 -1;08539 -1;12800 -1;11944 -1;13109 -1;06208 -1;12546 -1;08657 -1;12673 -1;09089 -1;12961 -1;12020 -1;13320 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01833 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1085071) 67108864, degreeTerms% "01833 1;01844 -1;04493 -1;12320 -1;06070 -1;12374 -1;06208 -2;12546 -2;08657 -2;12673 -2;09089 -1;12961 -1;12020 -1;13320 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01844 P002.0921;04493 R000.0223;06070 P002.0923;06208 P002.0924;08657 P002.0925;06208 P002.0926;08657 P002.0927;09089 P002.0928;12020 P002.0929;12320 R004.1382;12374 P002.0931;12546 P002.0953;12673 P002.0933;12546 P002.0954;12673 P002.0935;12961 P002.0936;13320 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06051 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1626631) 67108864, degreeTerms% "06051 1;06056 -1;16524 -1;17292 -1;18631 -2;19544 -2;22909 -1;23273 -1;22068 -1;24286 -1;25856 -2;26758 -2;30453 -1;30936 -1;25132 -1;25171 -1;28272 -2;28339 -2;31346 -1;31695 -1;32054 -1;32125 -1;32207 -2;32328 -2;32415 -1;32521 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06056 R004.1301;16524 R004.1302;17292 R004.1303;18631 R004.1374;19544 R004.1305;18631 R004.1375;19544 R004.1307;22909 R004.1308;23273 R004.1309;22068 R004.1310;24286 R004.1311;25856 R004.1376;26758 R004.1313;25856 R004.1377;26758 R004.1315;30453 R004.1316;30936 R004.1317;25132 R004.1367;25171 R004.1319;28272 R004.1368;28339 R004.1321;28272 R004.1369;28339 R004.1323;31346 R004.1324;31695 R004.1325;32054 R004.1326;32125 R004.1327;32207 R004.1328;32328 R004.1329;32207 R004.1330;32328 R004.1331;32415 R004.1332;32521 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06051 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-132595) 16777216, degreeTerms% "06051 1;06055 -1;16729 -1;17292 -1;19400 -2;19544 -2;23213 -1;23273 -1;24159 -1;24286 -1;26527 -2;26758 -2;30887 -1;30936 -1;24549 -1;25171 -1;27534 -2;28339 -2;31646 -1;31695 -1;32057 -1;32125 -1;32262 -2;32328 -2;32463 -1;32521 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06055 R004.1301;16729 R004.1334;17292 R004.1303;19400 R004.1335;19544 R004.1305;19400 R004.1336;19544 R004.1307;23213 R004.1337;23273 R004.1309;24159 R004.1338;24286 R004.1311;26527 R004.1339;26758 R004.1313;26527 R004.1340;26758 R004.1315;30887 R004.1341;30936 R004.1317;24549 R004.1371;25171 R004.1319;27534 R004.1343;28339 R004.1321;27534 R004.1344;28339 R004.1323;31646 R004.1365;31695 R004.1325;32057 R004.1346;32125 R004.1327;32262 R004.1347;32328 R004.1329;32262 R004.1348;32328 R004.1331;32463 R004.1349;32521 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06051 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-96491) 4194304, degreeTerms% "06051 1;06054 -1;18016 -1;18631 -1;19400 -1;19544 -1;22671 -1;22909 -1;23213 -1;23273 -1;24701 -1;25856 -1;26527 -1;26758 -1;30413 -1;30453 -1;30887 -1;30936 -1;27403 -1;28272 -1;27534 -1;28339 -1;31306 -1;31346 -1;31646 -1;31695 -1;32128 -1;32207 -1;32262 -1;32328 -1;32367 -1;32415 -1;32463 -1;32521 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06054 R004.1350;18016 R004.1351;18631 R004.1374;19400 R004.1335;19544 R004.1305;22671 R004.1352;22909 R004.1308;23213 R004.1337;23273 R004.1309;24701 R004.1353;25856 R004.1376;26527 R004.1339;26758 R004.1313;30413 R004.1354;30453 R004.1316;30887 R004.1341;30936 R004.1317;27403 R004.1355;28272 R004.1368;27534 R004.1343;28339 R004.1321;31306 R004.1366;31346 R004.1324;31646 R004.1365;31695 R004.1325;32128 R004.1357;32207 R004.1328;32262 R004.1347;32328 R004.1329;32367 R004.1358;32415 R004.1332;32463 R004.1349;32521 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-96491) 4194304, degreeTerms% "06051 1;06054 -1;18016 -1;18631 -1;19400 -1;19544 -1;22671 -1;22909 -1;23213 -1;23273 -1;24701 -1;25856 -1;26527 -1;26758 -1;30413 -1;30453 -1;30887 -1;30936 -1;27403 -1;28272 -1;27534 -1;28339 -1;31306 -1;31346 -1;31646 -1;31695 -1;32128 -1;32207 -1;32262 -1;32328 -1;32367 -1;32415 -1;32463 -1;32521 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows06784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06051 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1912447) 33554432, degreeTerms% "06051 1;06053 -1;21627 -1;22068 -1;24159 -1;24286 -1;24701 -2;25856 -2;26527 -2;26758 -2;30413 -1;30453 -1;30887 -1;30936 -1;23482 -1;32054 -1;32057 -1;32125 -1;32128 -2;32207 -2;32262 -2;32328 -2;32367 -1;32415 -1;32463 -1;32521 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06053 R004.1301;21627 R004.1359;22068 R004.1310;24159 R004.1338;24286 R004.1311;24701 R004.1353;25856 R004.1376;26527 R004.1339;26758 R004.1313;24701 R004.1360;25856 R004.1377;26527 R004.1340;26758 R004.1315;30413 R004.1354;30453 R004.1316;30887 R004.1341;30936 R004.1317;23482 R004.1361;32054 R004.1326;32057 R004.1346;32125 R004.1327;32128 R004.1357;32207 R004.1328;32262 R004.1347;32328 R004.1329;32128 R004.1362;32207 R004.1330;32262 R004.1348;32328 R004.1331;32367 R004.1358;32415 R004.1332;32463 R004.1349;32521 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06051 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-43237) 524288, degreeTerms% "06051 1;06052 -1;22039 -1;25132 -1;24549 -1;25171 -1;27403 -2;28272 -2;27534 -2;28339 -2;31306 -1;31346 -1;31646 -1;31695 -1;23482 -1;32054 -1;32057 -1;32125 -1;32128 -2;32207 -2;32262 -2;32328 -2;32367 -1;32415 -1;32463 -1;32521 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06052 R004.1301;22039 R004.1363;25132 R004.1367;24549 R004.1371;25171 R004.1319;27403 R004.1355;28272 R004.1368;27534 R004.1343;28339 R004.1321;27403 R004.1364;28272 R004.1369;27534 R004.1344;28339 R004.1323;31306 R004.1366;31346 R004.1324;31646 R004.1365;31695 R004.1325;23482 R004.1361;32054 R004.1326;32057 R004.1346;32125 R004.1327;32128 R004.1357;32207 R004.1328;32262 R004.1347;32328 R004.1329;32128 R004.1362;32207 R004.1330;32262 R004.1348;32328 R004.1331;32367 R004.1358;32415 R004.1332;32463 R004.1349;32521 R004.1333"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00423 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2799209) 16777216, degreeTerms% "00423 1;00436 -1;00972 -1;01637 -2;02373 -1;02484 -1;02982 -2;03493 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00436 P001.0481;00972 P001.0523;01637 P001.0524;01637 P001.0525;02373 P001.0526;02484 P001.0577;02982 P001.0528;02982 P001.0570;03493 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00423 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (4332101) 67108864, degreeTerms% "00423 1;00427 -1;01220 -1;01637 -1;02166 -1;02373 -1;02678 -1;02982 -1;03247 -1;03493 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00427 P001.0571;01220 P001.0531;01637 P001.0524;02166 P001.0532;02373 P001.0526;02678 P001.0573;02982 P001.0528;03247 P001.0534;03493 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (4332101) 67108864, degreeTerms% "00423 1;00427 -1;01220 -1;01637 -1;02166 -1;02373 -1;02678 -1;02982 -1;03247 -1;03493 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00423 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2911557) 8388608, degreeTerms% "00423 1;00424 -1;01896 -1;02484 -1;02678 -2;02982 -2;03247 -1;03493 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00424 P001.0481;01896 P001.0537;02484 P001.0577;02678 P001.0573;02982 P001.0528;02678 P001.0536;02982 P001.0570;03247 P001.0534;03493 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01886 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1039965) 33554432, degreeTerms% "01886 1;01887 -1;06062 -1;07273 -1;09557 -2;09929 -2;12816 -1;13125 -1;12324 -1;12385 -1;12561 -2;12691 -2;12980 -1;13339 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01887 P002.0921;06062 P002.0951;12324 R004.1381;07273 P002.0942;12385 P002.0931;09557 P002.0949;12561 P002.0932;09929 P002.0943;12691 P002.0933;09557 P002.0952;12561 P002.0934;09929 P002.0944;12691 P002.0935;12816 P002.0950;12980 P002.0936;13125 P002.0945;13339 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01886 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-458423) 33554432, degreeTerms% "01886 1;01893 -1;04778 -1;07273 -1;07145 -2;09929 -2;11960 -1;13125 -1;06101 -1;12385 -1;08706 -2;12691 -2;12057 -1;13339 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01893 P002.0921;04778 P002.0938;06101 P002.0923;07145 P002.0939;08706 P002.0925;07145 P002.0940;08706 P002.0927;11960 P002.0941;12057 P002.0929;07273 P002.0942;12385 P002.0931;09929 P002.0943;12691 P002.0933;09929 P002.0944;12691 P002.0935;13125 P002.0945;13339 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01886 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-785215) 67108864, degreeTerms% "01886 1;01889 -1;05124 -1;09557 -1;07145 -1;09929 -1;08551 -1;12816 -1;11960 -1;13125 -1;06236 -1;12561 -1;08706 -1;12691 -1;09106 -1;12980 -1;12057 -1;13339 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01889 P002.0946;05124 P002.0947;06236 P002.0924;07145 P002.0939;08706 P002.0925;08551 P002.0948;09106 P002.0928;11960 P002.0941;12057 P002.0929;09557 P002.0949;12561 P002.0932;09929 P002.0943;12691 P002.0933;12816 P002.0950;12980 P002.0936;13125 P002.0945;13339 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-785215) 67108864, degreeTerms% "01886 1;01889 -1;05124 -1;09557 -1;07145 -1;09929 -1;08551 -1;12816 -1;11960 -1;13125 -1;06236 -1;12561 -1;08706 -1;12691 -1;09106 -1;12980 -1;12057 -1;13339 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01886 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-216727) 67108864, degreeTerms% "01886 1;01897 -1;04510 -1;12324 -1;06101 -1;12385 -1;06236 -2;12561 -2;08706 -2;12691 -2;09106 -1;12980 -1;12057 -1;13339 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01897 P002.0921;04510 R000.0223;06101 P002.0923;06236 P002.0924;08706 P002.0925;06236 P002.0926;08706 P002.0927;09106 P002.0928;12057 P002.0929;12324 R004.1381;12385 P002.0931;12561 P002.0932;12691 P002.0933;12561 P002.0934;12691 P002.0935;12980 P002.0936;13339 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06057 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-135449) 33554432, degreeTerms% "06057 1;06062 -1;16525 -1;17294 -1;18630 -2;19546 -2;22910 -1;23275 -1;22071 -1;24288 -1;25859 -2;26761 -2;30454 -1;30937 -1;25134 -1;25175 -1;28275 -2;28344 -2;31347 -1;31696 -1;32055 -1;32126 -1;32208 -2;32329 -2;32416 -1;32522 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06062 R004.1301;16525 R004.1302;17294 R004.1303;18630 R004.1304;19546 R004.1305;18630 R004.1306;19546 R004.1307;22910 R004.1308;23275 R004.1309;22071 R004.1310;24288 R004.1311;25859 R004.1376;26761 R004.1313;25859 R004.1377;26761 R004.1315;30454 R004.1316;30937 R004.1317;25134 R004.1367;25175 R004.1319;28275 R004.1368;28344 R004.1321;28275 R004.1369;28344 R004.1323;31347 R004.1324;31696 R004.1325;32055 R004.1326;32126 R004.1327;32208 R004.1328;32329 R004.1329;32208 R004.1330;32329 R004.1331;32416 R004.1332;32522 R004.1333"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06057 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1102741) 67108864, degreeTerms% "06057 1;06061 -1;16733 -1;17294 -1;19401 -2;19546 -2;23214 -1;23275 -1;24163 -1;24288 -1;26530 -2;26761 -2;30889 -1;30937 -1;24554 -1;25175 -1;27538 -2;28344 -2;31648 -1;31696 -1;32064 -1;32126 -1;32263 -2;32329 -2;32464 -1;32522 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06061 R004.1301;16733 R004.1334;17294 R004.1303;19401 R004.1335;19546 R004.1305;19401 R004.1336;19546 R004.1307;23214 R004.1337;23275 R004.1309;24163 R004.1338;24288 R004.1311;26530 R004.1339;26761 R004.1313;26530 R004.1340;26761 R004.1315;30889 R004.1341;30937 R004.1317;24554 R004.1371;25175 R004.1319;27538 R004.1343;28344 R004.1321;27538 R004.1344;28344 R004.1323;31648 R004.1365;31696 R004.1325;32064 R004.1346;32126 R004.1327;32263 R004.1347;32329 R004.1329;32263 R004.1348;32329 R004.1331;32464 R004.1349;32522 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06057 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (19565) 33554432, degreeTerms% "06057 1;06060 -1;18002 -1;18630 -1;19401 -1;19546 -1;22672 -1;22910 -1;23214 -1;23275 -1;24686 -1;25859 -1;26530 -1;26761 -1;30415 -1;30454 -1;30889 -1;30937 -1;27406 -1;28275 -1;27538 -1;28344 -1;31308 -1;31347 -1;31648 -1;31696 -1;32134 -1;32208 -1;32263 -1;32329 -1;32368 -1;32416 -1;32464 -1;32522 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06060 R004.1350;18002 R004.1351;18630 R004.1304;19401 R004.1335;19546 R004.1305;22672 R004.1352;22910 R004.1308;23214 R004.1337;23275 R004.1309;24686 R004.1353;25859 R004.1376;26530 R004.1339;26761 R004.1313;30415 R004.1354;30454 R004.1316;30889 R004.1341;30937 R004.1317;27406 R004.1355;28275 R004.1368;27538 R004.1343;28344 R004.1321;31308 R004.1366;31347 R004.1324;31648 R004.1365;31696 R004.1325;32134 R004.1357;32208 R004.1328;32263 R004.1347;32329 R004.1329;32368 R004.1358;32416 R004.1332;32464 R004.1349;32522 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (19565) 33554432, degreeTerms% "06057 1;06060 -1;18002 -1;18630 -1;19401 -1;19546 -1;22672 -1;22910 -1;23214 -1;23275 -1;24686 -1;25859 -1;26530 -1;26761 -1;30415 -1;30454 -1;30889 -1;30937 -1;27406 -1;28275 -1;27538 -1;28344 -1;31308 -1;31347 -1;31648 -1;31696 -1;32134 -1;32208 -1;32263 -1;32329 -1;32368 -1;32416 -1;32464 -1;32522 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06057 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (502997) 67108864, degreeTerms% "06057 1;06059 -1;21631 -1;22071 -1;24163 -1;24288 -1;24686 -2;25859 -2;26530 -2;26761 -2;30415 -1;30454 -1;30889 -1;30937 -1;23486 -1;32055 -1;32064 -1;32126 -1;32134 -2;32208 -2;32263 -2;32329 -2;32368 -1;32416 -1;32464 -1;32522 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06059 R004.1301;21631 R004.1359;22071 R004.1310;24163 R004.1338;24288 R004.1311;24686 R004.1353;25859 R004.1376;26530 R004.1339;26761 R004.1313;24686 R004.1360;25859 R004.1377;26530 R004.1340;26761 R004.1315;30415 R004.1354;30454 R004.1316;30889 R004.1341;30937 R004.1317;23486 R004.1361;32055 R004.1326;32064 R004.1346;32126 R004.1327;32134 R004.1357;32208 R004.1328;32263 R004.1347;32329 R004.1329;32134 R004.1362;32208 R004.1330;32263 R004.1348;32329 R004.1331;32368 R004.1358;32416 R004.1332;32464 R004.1349;32522 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows06800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06816

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06057 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1618173) 67108864, degreeTerms% "06057 1;06058 -1;22042 -1;25134 -1;24554 -1;25175 -1;27406 -2;28275 -2;27538 -2;28344 -2;31308 -1;31347 -1;31648 -1;31696 -1;23486 -1;32055 -1;32064 -1;32126 -1;32134 -2;32208 -2;32263 -2;32329 -2;32368 -1;32416 -1;32464 -1;32522 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06058 R004.1301;22042 R004.1363;25134 R004.1367;24554 R004.1371;25175 R004.1319;27406 R004.1355;28275 R004.1368;27538 R004.1343;28344 R004.1321;27406 R004.1364;28275 R004.1369;27538 R004.1344;28344 R004.1323;31308 R004.1366;31347 R004.1324;31648 R004.1365;31696 R004.1325;23486 R004.1361;32055 R004.1326;32064 R004.1346;32126 R004.1327;32134 R004.1357;32208 R004.1328;32263 R004.1347;32329 R004.1329;32134 R004.1362;32208 R004.1330;32263 R004.1348;32329 R004.1331;32368 R004.1358;32416 R004.1332;32464 R004.1349;32522 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00070 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-827149) 8388608, degreeTerms% "00070 1;00071 -1;00459 -1;00585 -2;00678 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00071 P001.0443;00459 P001.0483;00585 P001.0482;00585 P001.0479;00678 P001.0602"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00070 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-136007) 33554432, degreeTerms% "00070 1;00075 -1;00273 -1;00585 -1;00525 -1;00678 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00075 P001.0603;00273 P001.0481;00525 P001.0604;00585 P001.0482;00678 P001.0602"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-136007) 33554432, degreeTerms% "00070 1;00075 -1;00273 -1;00585 -1;00525 -1;00678 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00447 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-135169) 8388608, degreeTerms% "00447 1;00460 -1;00986 -1;01658 -2;02389 -1;02496 -1;03058 -2;03509 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00460 P001.0481;00986 P001.0566;01658 P001.0524;01658 P001.0525;02389 P001.0526;02496 P003.0965;03058 P001.0528;03058 P001.0570;03509 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00447 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (457529) 33554432, degreeTerms% "00447 1;00451 -1;01165 -1;01658 -1;02203 -1;02389 -1;02723 -1;03058 -1;03263 -1;03509 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00451 P001.0571;01165 P001.0531;01658 P001.0524;02203 P001.0532;02389 P001.0526;02723 P001.0533;03058 P001.0528;03263 P001.0534;03509 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (457529) 33554432, degreeTerms% "00447 1;00451 -1;01165 -1;01658 -1;02203 -1;02389 -1;02723 -1;03058 -1;03263 -1;03509 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00447 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2205109) 33554432, degreeTerms% "00447 1;00448 -1;02023 -1;02496 -1;02723 -2;03058 -2;03263 -1;03509 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00448 P001.0481;02023 P001.0537;02496 P003.0965;02723 P001.0533;03058 P001.0528;02723 P001.0581;03058 P001.0570;03263 P001.0534;03509 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02013 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-56857) 8388608, degreeTerms% "02013 1;02014 -1;06068 -1;07295 -1;09578 -2;10013 -2;12827 -1;13136 -1;12329 -1;12409 -1;12568 -2;12737 -2;13025 -1;13384 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02014 P002.0921;06068 P002.0951;12329 R004.1381;07295 P002.0942;12409 P002.0931;09578 P003.0960;12568 P003.0963;10013 P002.0943;12737 P002.0933;09578 P003.0962;12568 P003.0964;10013 P002.0944;12737 P002.0935;12827 P003.0961;13025 P002.0936;13136 P002.0959;13384 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02013 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (126767) 33554432, degreeTerms% "02013 1;02020 -1;04848 -1;07295 -1;07192 -2;10013 -2;12008 -1;13136 -1;06202 -1;12409 -1;08902 -2;12737 -2;12133 -1;13384 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02020 P002.0921;04848 P002.0938;06202 P002.0923;07192 P002.0939;08902 P002.0925;07192 P002.0940;08902 P002.0927;12008 P002.0941;12133 P002.0929;07295 P002.0942;12409 P002.0931;10013 P002.0943;12737 P002.0933;10013 P002.0944;12737 P002.0935;13136 P002.0959;13384 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02013 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-16863) 4194304, degreeTerms% "02013 1;02016 -1;05110 -1;09578 -1;07192 -1;10013 -1;08597 -1;12827 -1;12008 -1;13136 -1;06362 -1;12568 -1;08902 -1;12737 -1;09143 -1;13025 -1;12133 -1;13384 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02016 P002.0946;05110 P002.0947;06362 P002.0924;07192 P002.0939;08902 P002.0925;08597 P002.0948;09143 P002.0928;12008 P002.0941;12133 P002.0929;09578 P003.0960;12568 P003.0963;10013 P002.0943;12737 P002.0933;12827 P003.0961;13025 P002.0936;13136 P002.0959;13384 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-16863) 4194304, degreeTerms% "02013 1;02016 -1;05110 -1;09578 -1;07192 -1;10013 -1;08597 -1;12827 -1;12008 -1;13136 -1;06362 -1;12568 -1;08902 -1;12737 -1;09143 -1;13025 -1;12133 -1;13384 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02013 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-312853) 16777216, degreeTerms% "02013 1;02024 -1;04556 -1;12329 -1;06202 -1;12409 -1;06362 -2;12568 -2;08902 -2;12737 -2;09143 -1;13025 -1;12133 -1;13384 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02024 P002.0921;04556 R000.0223;06202 P002.0923;06362 P002.0924;08902 P002.0925;06362 P002.0926;08902 P002.0927;09143 P002.0928;12133 P002.0929;12329 R004.1381;12409 P002.0931;12568 P003.0963;12737 P002.0933;12568 P003.0964;12737 P002.0935;13025 P002.0936;13384 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06063 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-656525) 67108864, degreeTerms% "06063 1;06068 -1;16526 -1;17295 -1;18627 -2;19549 -2;22912 -1;23279 -1;22078 -1;24290 -1;25861 -2;26770 -2;30455 -1;30938 -1;25136 -1;25189 -1;28279 -2;28364 -2;31348 -1;31697 -1;32056 -1;32127 -1;32209 -2;32330 -2;32417 -1;32523 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06068 R004.1301;16526 R004.1302;17295 R004.1303;18627 R004.1304;19549 R004.1305;18627 R004.1306;19549 R004.1307;22912 R004.1308;23279 R004.1309;22078 R004.1310;24290 R004.1311;25861 R004.1312;26770 R004.1313;25861 R004.1314;26770 R004.1315;30455 R004.1316;30938 R004.1317;25136 R004.1367;25189 R004.1319;28279 R004.1368;28364 R004.1321;28279 R004.1369;28364 R004.1323;31348 R004.1324;31697 R004.1325;32056 R004.1326;32127 R004.1327;32209 R004.1328;32330 R004.1329;32209 R004.1330;32330 R004.1331;32417 R004.1332;32523 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06063 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (53085) 33554432, degreeTerms% "06063 1;06067 -1;16743 -1;17295 -1;19402 -2;19549 -2;23215 -1;23279 -1;24174 -1;24290 -1;26539 -2;26770 -2;30890 -1;30938 -1;24561 -1;25189 -1;27552 -2;28364 -2;31649 -1;31697 -1;32081 -1;32127 -1;32264 -2;32330 -2;32465 -1;32523 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06067 R004.1301;16743 R004.1334;17295 R004.1303;19402 R004.1335;19549 R004.1305;19402 R004.1336;19549 R004.1307;23215 R004.1337;23279 R004.1309;24174 R004.1338;24290 R004.1311;26539 R004.1339;26770 R004.1313;26539 R004.1340;26770 R004.1315;30890 R004.1341;30938 R004.1317;24561 R004.1342;25189 R004.1319;27552 R004.1343;28364 R004.1321;27552 R004.1344;28364 R004.1323;31649 R004.1365;31697 R004.1325;32081 R004.1378;32127 R004.1327;32264 R004.1347;32330 R004.1329;32264 R004.1348;32330 R004.1331;32465 R004.1349;32523 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06063 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-322661) 67108864, degreeTerms% "06063 1;06066 -1;17998 -1;18627 -1;19402 -1;19549 -1;22674 -1;22912 -1;23215 -1;23279 -1;24683 -1;25861 -1;26539 -1;26770 -1;30416 -1;30455 -1;30890 -1;30938 -1;27410 -1;28279 -1;27552 -1;28364 -1;31309 -1;31348 -1;31649 -1;31697 -1;32153 -1;32209 -1;32264 -1;32330 -1;32369 -1;32417 -1;32465 -1;32523 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06066 R004.1350;17998 R004.1351;18627 R004.1304;19402 R004.1335;19549 R004.1305;22674 R004.1352;22912 R004.1308;23215 R004.1337;23279 R004.1309;24683 R004.1353;25861 R004.1312;26539 R004.1339;26770 R004.1313;30416 R004.1354;30455 R004.1316;30890 R004.1341;30938 R004.1317;27410 R004.1372;28279 R004.1368;27552 R004.1343;28364 R004.1321;31309 R004.1366;31348 R004.1324;31649 R004.1365;31697 R004.1325;32153 R004.1357;32209 R004.1328;32264 R004.1347;32330 R004.1329;32369 R004.1358;32417 R004.1332;32465 R004.1349;32523 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows06816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06832

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06063 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-322661) 67108864, degreeTerms% "06063 1;06066 -1;17998 -1;18627 -1;19402 -1;19549 -1;22674 -1;22912 -1;23215 -1;23279 -1;24683 -1;25861 -1;26539 -1;26770 -1;30416 -1;30455 -1;30890 -1;30938 -1;27410 -1;28279 -1;27552 -1;28364 -1;31309 -1;31348 -1;31649 -1;31697 -1;32153 -1;32209 -1;32264 -1;32330 -1;32369 -1;32417 -1;32465 -1;32523 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06066 R004.1350;17998 R004.1351;18627 R004.1304;19402 R004.1335;19549 R004.1305;22674 R004.1352;22912 R004.1308;23215 R004.1337;23279 R004.1309;24683 R004.1353;25861 R004.1312;26539 R004.1339;26770 R004.1313;30416 R004.1354;30455 R004.1316;30890 R004.1341;30938 R004.1317;27410 R004.1372;28279 R004.1368;27552 R004.1343;28364 R004.1321;31309 R004.1366;31348 R004.1324;31649 R004.1365;31697 R004.1325;32153 R004.1357;32209 R004.1328;32264 R004.1347;32330 R004.1329;32369 R004.1358;32417 R004.1332;32465 R004.1349;32523 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06063 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-632541) 33554432, degreeTerms% "06063 1;06065 -1;21642 -1;22078 -1;24174 -1;24290 -1;24683 -2;25861 -2;26539 -2;26770 -2;30416 -1;30455 -1;30890 -1;30938 -1;23500 -1;32056 -1;32081 -1;32127 -1;32153 -2;32209 -2;32264 -2;32330 -2;32369 -1;32417 -1;32465 -1;32523 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06065 R004.1301;21642 R004.1359;22078 R004.1310;24174 R004.1338;24290 R004.1311;24683 R004.1353;25861 R004.1312;26539 R004.1339;26770 R004.1313;24683 R004.1360;25861 R004.1314;26539 R004.1340;26770 R004.1315;30416 R004.1354;30455 R004.1316;30890 R004.1341;30938 R004.1317;23500 R004.1361;32056 R004.1326;32081 R004.1378;32127 R004.1327;32153 R004.1357;32209 R004.1328;32264 R004.1347;32330 R004.1329;32153 R004.1362;32209 R004.1330;32264 R004.1348;32330 R004.1331;32369 R004.1358;32417 R004.1332;32465 R004.1349;32523 R004.1333"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06063 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-20737) 67108864, degreeTerms% "06063 1;06064 -1;22049 -1;25136 -1;24561 -1;25189 -1;27410 -2;28279 -2;27552 -2;28364 -2;31309 -1;31348 -1;31649 -1;31697 -1;23500 -1;32056 -1;32081 -1;32127 -1;32153 -2;32209 -2;32264 -2;32330 -2;32369 -1;32417 -1;32465 -1;32523 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06064 R004.1301;22049 R004.1363;25136 R004.1367;24561 R004.1342;25189 R004.1319;27410 R004.1372;28279 R004.1368;27552 R004.1343;28364 R004.1321;27410 R004.1373;28279 R004.1369;27552 R004.1344;28364 R004.1323;31309 R004.1366;31348 R004.1324;31649 R004.1365;31697 R004.1325;23500 R004.1361;32056 R004.1326;32081 R004.1378;32127 R004.1327;32153 R004.1357;32209 R004.1328;32264 R004.1347;32330 R004.1329;32153 R004.1362;32209 R004.1330;32264 R004.1348;32330 R004.1331;32369 R004.1358;32417 R004.1332;32465 R004.1349;32523 R004.1333"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02427 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-849389) 33554432, degreeTerms% "02427 1;02430 -1;06074 -1;07300 -1;09617 -2;10056 -2;12834 -1;13143 -1;12376 -1;12474 -1;12877 -2;13236 -2;14494 -1;14555 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02430 P003.1073;06074 P003.1090;07300 P003.1075;09617 P003.1091;10056 P003.1077;09617 P003.1092;10056 P003.1079;12834 P003.1093;13143 P003.1081;12376 P003.1094;12474 P003.1083;12877 P003.1095;13236 P003.1085;12877 P003.1096;13236 P003.1087;14494 P003.1097;14555 P003.1089"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02427 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-33223) 33554432, degreeTerms% "02427 1;02434 -1;04856 -1;07300 -1;07328 -2;10056 -2;12448 -1;13143 -1;07358 -1;12474 -1;10140 -2;13236 -2;13289 -1;14555 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02434 P003.1073;04856 P003.1074;07300 P003.1075;07328 P003.1076;10056 P003.1077;07328 P003.1078;10056 P003.1079;12448 P003.1080;13143 P003.1081;07358 P003.1082;12474 P003.1083;10140 P003.1084;13236 P003.1085;10140 P003.1086;13236 P003.1087;13289 P003.1088;14555 P003.1089"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02427 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-22405) 33554432, degreeTerms% "02427 1;02429 -1;06166 -1;09617 -1;07328 -1;10056 -1;12339 -1;12834 -1;12448 -1;13143 -1;09668 -1;12877 -1;10140 -1;13236 -1;12930 -1;14494 -1;13289 -1;14555 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02429 P003.1098;06166 P003.1099;07328 P003.1076;09617 P003.1091;10056 P003.1077;12339 P003.1100;12448 P003.1080;12834 P003.1093;13143 P003.1081;09668 P003.1101;10140 P003.1084;12877 P003.1095;13236 P003.1085;12930 P003.1102;13289 P003.1088;14494 P003.1097;14555 P003.1089"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-22405) 33554432, degreeTerms% "02427 1;02429 -1;06166 -1;09617 -1;07328 -1;10056 -1;12339 -1;12834 -1;12448 -1;13143 -1;09668 -1;12877 -1;10140 -1;13236 -1;12930 -1;14494 -1;13289 -1;14555 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02427 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-118093) 16777216, degreeTerms% "02427 1;02428 -1;06191 -1;12376 -1;07358 -1;12474 -1;09668 -2;12877 -2;10140 -2;13236 -2;12930 -1;14494 -1;13289 -1;14555 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02428 P003.1073;06191 P003.1103;07358 P003.1082;12376 P003.1094;12474 P003.1083;09668 P003.1101;10140 P003.1084;12877 P003.1095;13236 P003.1085;09668 P003.1104;10140 P003.1086;12877 P003.1096;13236 P003.1087;12930 P003.1102;13289 P003.1088;14494 P003.1097;14555 P003.1089"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06069 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-536213) 16777216, degreeTerms% "06069 1;06074 -1;16527 -1;17296 -1;18633 -2;19550 -2;22916 -1;23280 -1;22116 -1;24293 -1;25865 -2;26773 -2;30456 -1;30939 -1;25138 -1;25192 -1;28281 -2;28367 -2;31349 -1;31698 -1;32091 -1;32559 -1;32680 -2;32824 -2;32936 -1;33063 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06074 R004.1383;16527 R004.1384;17296 R004.1385;18633 R004.1386;19550 R004.1387;18633 R004.1388;19550 R004.1389;22916 R004.1390;23280 R004.1391;22116 R004.1392;24293 R004.1393;25865 R004.1394;26773 R004.1395;25865 R004.1396;26773 R004.1397;30456 R004.1398;30939 R004.1399;25138 R004.1400;25192 R004.1401;28281 R004.1402;28367 R004.1403;28281 R004.1404;28367 R004.1405;31349 R004.1406;31698 R004.1407;32091 R004.1408;32559 R004.1409;32680 R004.1410;32824 R004.1411;32680 R004.1412;32824 R004.1413;32936 R004.1414;33063 R004.1415"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06069 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (509281) 67108864, degreeTerms% "06069 1;06073 -1;16744 -1;17296 -1;19404 -2;19550 -2;23217 -1;23280 -1;24175 -1;24293 -1;26542 -2;26773 -2;30891 -1;30939 -1;24562 -1;25192 -1;27555 -2;28367 -2;31650 -1;31698 -1;32524 -1;32559 -1;32746 -2;32824 -2;32994 -1;33063 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06073 R004.1383;16744 R004.1416;17296 R004.1385;19404 R004.1417;19550 R004.1387;19404 R004.1418;19550 R004.1389;23217 R004.1419;23280 R004.1391;24175 R004.1420;24293 R004.1393;26542 R004.1421;26773 R004.1395;26542 R004.1422;26773 R004.1397;30891 R004.1423;30939 R004.1399;24562 R004.1424;25192 R004.1401;27555 R004.1425;28367 R004.1403;27555 R004.1426;28367 R004.1405;31650 R004.1427;31698 R004.1407;32524 R004.1428;32559 R004.1409;32746 R004.1429;32824 R004.1411;32746 R004.1430;32824 R004.1413;32994 R004.1431;33063 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06069 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (12787) 67108864, degreeTerms% "06069 1;06072 -1;18386 -1;18633 -1;19404 -1;19550 -1;22678 -1;22916 -1;23217 -1;23280 -1;25738 -1;25865 -1;26542 -1;26773 -1;30417 -1;30456 -1;30891 -1;30939 -1;27419 -1;28281 -1;27555 -1;28367 -1;31310 -1;31349 -1;31650 -1;31698 -1;32614 -1;32680 -1;32746 -1;32824 -1;32878 -1;32936 -1;32994 -1;33063 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06072 R004.1432;18386 R004.1433;18633 R004.1386;19404 R004.1417;19550 R004.1387;22678 R004.1434;22916 R004.1390;23217 R004.1419;23280 R004.1391;25738 R004.1435;25865 R004.1394;26542 R004.1421;26773 R004.1395;30417 R004.1436;30456 R004.1398;30891 R004.1423;30939 R004.1399;27419 R004.1437;28281 R004.1402;27555 R004.1425;28367 R004.1403;31310 R004.1438;31349 R004.1406;31650 R004.1427;31698 R004.1407;32614 R004.1439;32680 R004.1410;32746 R004.1429;32824 R004.1411;32878 R004.1440;32936 R004.1414;32994 R004.1431;33063 R004.1415"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (12787) 67108864, degreeTerms% "06069 1;06072 -1;18386 -1;18633 -1;19404 -1;19550 -1;22678 -1;22916 -1;23217 -1;23280 -1;25738 -1;25865 -1;26542 -1;26773 -1;30417 -1;30456 -1;30891 -1;30939 -1;27419 -1;28281 -1;27555 -1;28367 -1;31310 -1;31349 -1;31650 -1;31698 -1;32614 -1;32680 -1;32746 -1;32824 -1;32878 -1;32936 -1;32994 -1;33063 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06069 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-237893) 16777216, degreeTerms% "06069 1;06071 -1;21771 -1;22116 -1;24175 -1;24293 -1;25738 -2;25865 -2;26542 -2;26773 -2;30417 -1;30456 -1;30891 -1;30939 -1;32057 -1;32091 -1;32524 -1;32559 -1;32614 -2;32680 -2;32746 -2;32824 -2;32878 -1;32936 -1;32994 -1;33063 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06071 R004.1383;21771 R004.1441;22116 R004.1392;24175 R004.1420;24293 R004.1393;25738 R004.1435;25865 R004.1394;26542 R004.1421;26773 R004.1395;25738 R004.1442;25865 R004.1396;26542 R004.1422;26773 R004.1397;30417 R004.1436;30456 R004.1398;30891 R004.1423;30939 R004.1399;32057 R004.1443;32091 R004.1408;32524 R004.1428;32559 R004.1409;32614 R004.1439;32680 R004.1410;32746 R004.1429;32824 R004.1411;32614 R004.1444;32680 R004.1412;32746 R004.1430;32824 R004.1413;32878 R004.1440;32936 R004.1414;32994 R004.1431;33063 R004.1415"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06069 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (7143) 33554432, degreeTerms% "06069 1;06070 -1;24159 -1;25138 -1;24562 -1;25192 -1;27419 -2;28281 -2;27555 -2;28367 -2;31310 -1;31349 -1;31650 -1;31698 -1;32057 -1;32091 -1;32524 -1;32559 -1;32614 -2;32680 -2;32746 -2;32824 -2;32878 -1;32936 -1;32994 -1;33063 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06070 R004.1383;24159 R004.1445;25138 R004.1400;24562 R004.1424;25192 R004.1401;27419 R004.1437;28281 R004.1402;27555 R004.1425;28367 R004.1403;27419 R004.1446;28281 R004.1404;27555 R004.1426;28367 R004.1405;31310 R004.1438;31349 R004.1406;31650 R004.1427;31698 R004.1407;32057 R004.1443;32091 R004.1408;32524 R004.1428;32559 R004.1409;32614 R004.1439;32680 R004.1410;32746 R004.1429;32824 R004.1411;32614 R004.1444;32680 R004.1412;32746 R004.1430;32824 R004.1413;32878 R004.1440;32936 R004.1414;32994 R004.1431;33063 R004.1415"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02468 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-42353) 8388608, degreeTerms% "02468 1;02471 -1;06080 -1;07318 -1;09650 -2;10096 -2;12859 -1;13174 -1;12393 -1;12490 -1;12925 -2;13284 -2;14523 -1;14584 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02471 P003.1073;06080 P003.1090;07318 P003.1075;09650 P003.1091;10096 P003.1077;09650 P003.1092;10096 P003.1079;12859 P003.1093;13174 P003.1081;12393 P003.1094;12490 P003.1083;12925 P003.1095;13284 P003.1085;12925 P003.1096;13284 P003.1087;14523 P003.1097;14584 P003.1089"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02468 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1040393) 67108864, degreeTerms% "02468 1;02475 -1;04878 -1;07318 -1;07353 -2;10096 -2;12463 -1;13174 -1;07369 -1;12490 -1;10173 -2;13284 -2;13301 -1;14584 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02475 P003.1073;04878 P003.1074;07318 P003.1075;07353 P003.1076;10096 P003.1077;07353 P003.1078;10096 P003.1079;12463 P003.1080;13174 P003.1081;07369 P003.1082;12490 P003.1083;10173 P003.1084;13284 P003.1085;10173 P003.1086;13284 P003.1087;13301 P003.1088;14584 P003.1089"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06832
end
