module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R004
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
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
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06656

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05974 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1144443) 33554432, degreeTerms% "05974 1;05978 -1;16739 -1;17279 -1;19381 -2;19515 -2;23200 -1;23250 -1;24147 -1;24270 -1;26498 -2;26729 -2;30866 -1;30901 -1;24556 -1;25183 -1;27541 -2;28353 -2;31628 -1;31660 -1;32072 -1;32113 -1;32245 -2;32311 -2;32451 -1;32509 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05978 R004.1301;16739 R004.1334;17279 R004.1303;19381 R004.1335;19515 R004.1305;19381 R004.1336;19515 R004.1307;23200 R004.1337;23250 R004.1309;24147 R004.1338;24270 R004.1311;26498 R004.1339;26729 R004.1313;26498 R004.1340;26729 R004.1315;30866 R004.1341;30901 R004.1317;24556 R004.1342;25183 R004.1319;27541 R004.1343;28353 R004.1321;27541 R004.1344;28353 R004.1323;31628 R004.1365;31660 R004.1325;32072 R004.1346;32113 R004.1327;32245 R004.1347;32311 R004.1329;32245 R004.1348;32311 R004.1331;32451 R004.1349;32509 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05974 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-175197) 67108864, degreeTerms% "05974 1;05977 -1;18010 -1;18614 -1;19381 -1;19515 -1;22655 -1;22893 -1;23200 -1;23250 -1;24699 -1;25840 -1;26498 -1;26729 -1;30398 -1;30426 -1;30866 -1;30901 -1;27416 -1;28266 -1;27541 -1;28353 -1;31293 -1;31319 -1;31628 -1;31660 -1;32144 -1;32190 -1;32245 -1;32311 -1;32355 -1;32403 -1;32451 -1;32509 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05977 R004.1350;18010 R004.1351;18614 R004.1304;19381 R004.1335;19515 R004.1305;22655 R004.1352;22893 R004.1308;23200 R004.1337;23250 R004.1309;24699 R004.1353;25840 R004.1312;26498 R004.1339;26729 R004.1313;30398 R004.1354;30426 R004.1316;30866 R004.1341;30901 R004.1317;27416 R004.1355;28266 R004.1320;27541 R004.1343;28353 R004.1321;31293 R004.1366;31319 R004.1324;31628 R004.1365;31660 R004.1325;32144 R004.1357;32190 R004.1328;32245 R004.1347;32311 R004.1329;32355 R004.1358;32403 R004.1332;32451 R004.1349;32509 R004.1333"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-175197) 67108864, degreeTerms% "05974 1;05977 -1;18010 -1;18614 -1;19381 -1;19515 -1;22655 -1;22893 -1;23200 -1;23250 -1;24699 -1;25840 -1;26498 -1;26729 -1;30398 -1;30426 -1;30866 -1;30901 -1;27416 -1;28266 -1;27541 -1;28353 -1;31293 -1;31319 -1;31628 -1;31660 -1;32144 -1;32190 -1;32245 -1;32311 -1;32355 -1;32403 -1;32451 -1;32509 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05974 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (252261) 16777216, degreeTerms% "05974 1;05976 -1;21624 -1;22052 -1;24147 -1;24270 -1;24699 -2;25840 -2;26498 -2;26729 -2;30398 -1;30426 -1;30866 -1;30901 -1;23489 -1;32039 -1;32072 -1;32113 -1;32144 -2;32190 -2;32245 -2;32311 -2;32355 -1;32403 -1;32451 -1;32509 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05976 R004.1301;21624 R004.1359;22052 R004.1310;24147 R004.1338;24270 R004.1311;24699 R004.1353;25840 R004.1312;26498 R004.1339;26729 R004.1313;24699 R004.1360;25840 R004.1314;26498 R004.1340;26729 R004.1315;30398 R004.1354;30426 R004.1316;30866 R004.1341;30901 R004.1317;23489 R004.1361;32039 R004.1326;32072 R004.1346;32113 R004.1327;32144 R004.1357;32190 R004.1328;32245 R004.1347;32311 R004.1329;32144 R004.1362;32190 R004.1330;32245 R004.1348;32311 R004.1331;32355 R004.1358;32403 R004.1332;32451 R004.1349;32509 R004.1333"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05974 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4323065) 67108864, degreeTerms% "05974 1;05975 -1;22031 -1;25127 -1;24556 -1;25183 -1;27416 -2;28266 -2;27541 -2;28353 -2;31293 -1;31319 -1;31628 -1;31660 -1;23489 -1;32039 -1;32072 -1;32113 -1;32144 -2;32190 -2;32245 -2;32311 -2;32355 -1;32403 -1;32451 -1;32509 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05975 R004.1301;22031 R004.1363;25127 R004.1318;24556 R004.1342;25183 R004.1319;27416 R004.1355;28266 R004.1320;27541 R004.1343;28353 R004.1321;27416 R004.1364;28266 R004.1322;27541 R004.1344;28353 R004.1323;31293 R004.1366;31319 R004.1324;31628 R004.1365;31660 R004.1325;23489 R004.1361;32039 R004.1326;32072 R004.1346;32113 R004.1327;32144 R004.1357;32190 R004.1328;32245 R004.1347;32311 R004.1329;32144 R004.1362;32190 R004.1330;32245 R004.1348;32311 R004.1331;32355 R004.1358;32403 R004.1332;32451 R004.1349;32509 R004.1333"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01918 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2207265) 16777216, degreeTerms% "01918 1;01919 -1;05986 -1;07238 -1;09531 -1;09852 -1;09597 -1;09978 -1;12778 -1;13087 -1;12311 -1;12367 -1;12540 -1;12641 -1;12583 -1;12730 -1;12992 -1;13351 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01919 P002.0921;05986 P002.0951;12311 P002.0955;07238 P002.0942;12367 P002.0931;09531 P003.0960;12540 P003.0963;09852 P002.0943;12641 P002.0933;09597 P002.0952;12583 P002.0954;09978 P002.0944;12730 P002.0935;12778 P002.0950;12992 P002.0936;13087 P002.0945;13351 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01918 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1207409) 16777216, degreeTerms% "01918 1;01928 -1;04804 -1;07238 -1;07125 -1;09852 -1;07185 -1;09978 -1;11971 -1;13087 -1;06144 -1;12367 -1;08769 -1;12641 -1;08783 -1;12730 -1;12073 -1;13351 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01928 P002.0921;04804 P002.0938;06144 P002.0923;07125 P002.0939;08769 P002.0925;07185 P002.0940;08783 P002.0927;11971 P002.0941;12073 P002.0929;07238 P002.0942;12367 P002.0931;09852 P002.0943;12641 P002.0933;09978 P002.0944;12730 P002.0935;13087 P002.0945;13351 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01918 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2790515) 67108864, degreeTerms% "01918 1;01924 -1;05096 -1;09531 -1;07125 -1;09852 -1;08583 -1;12778 -1;11971 -1;13087 -1;06306 -1;12540 -1;08769 -1;12641 -1;09136 -1;12992 -1;12073 -1;13351 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01924 P002.0921;05096 P002.0947;06306 P002.0924;07125 P002.0939;08769 P002.0925;08583 P002.0948;09136 P002.0928;11971 P002.0941;12073 P002.0929;09531 P003.0960;12540 P003.0963;09852 P002.0943;12641 P002.0933;12778 P002.0950;12992 P002.0936;13087 P002.0945;13351 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01918 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3997651) 67108864, degreeTerms% "01918 1;01921 -1;05201 -1;09597 -1;07185 -1;09978 -1;08583 -1;12778 -1;11971 -1;13087 -1;06327 -1;12583 -1;08783 -1;12730 -1;09136 -1;12992 -1;12073 -1;13351 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01921 P002.0921;05201 P002.0956;06327 P002.0926;07185 P002.0940;08783 P002.0927;08583 P002.0948;09136 P002.0928;11971 P002.0941;12073 P002.0929;09597 P002.0952;12583 P002.0954;09978 P002.0944;12730 P002.0935;12778 P002.0950;12992 P002.0936;13087 P002.0945;13351 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01918 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-7078917) 67108864, degreeTerms% "01918 1;01933 -1;04527 -1;12311 -1;06144 -1;12367 -1;06306 -1;12540 -1;08769 -1;12641 -1;06327 -1;12583 -1;08783 -1;12730 -1;09136 -1;12992 -1;12073 -1;13351 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01933 P002.0921;04527 P002.0922;06144 P002.0923;06306 P002.0924;08769 P002.0925;06327 P002.0926;08783 P002.0927;09136 P002.0928;12073 P002.0929;12311 P002.0955;12367 P002.0931;12540 P003.0963;12641 P002.0933;12583 P002.0954;12730 P002.0935;12992 P002.0936;13351 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05980 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-884611) 67108864, degreeTerms% "05980 1;05986 -1;16512 -1;17280 -1;18615 -1;19516 -1;18618 -1;19518 -1;22894 -1;23252 -1;22055 -1;24271 -1;25841 -1;26730 -1;25845 -1;26733 -1;30429 -1;30905 -1;25129 -1;25161 -1;28261 -1;28318 -1;28268 -1;28335 -1;31322 -1;31664 -1;32042 -1;32114 -1;32191 -1;32312 -1;32192 -1;32313 -1;32404 -1;32510 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05986 R004.1301;16512 R004.1302;17280 R004.1303;18615 R004.1304;19516 R004.1305;18618 R004.1306;19518 R004.1307;22894 R004.1308;23252 R004.1309;22055 R004.1310;24271 R004.1311;25841 R004.1312;26730 R004.1313;25845 R004.1314;26733 R004.1315;30429 R004.1316;30905 R004.1317;25129 R004.1367;25161 R004.1319;28261 R004.1368;28318 R004.1321;28268 R004.1369;28335 R004.1323;31322 R004.1324;31664 R004.1325;32042 R004.1326;32114 R004.1327;32191 R004.1328;32312 R004.1329;32192 R004.1330;32313 R004.1331;32404 R004.1332;32510 R004.1333"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05980 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-91777) 4194304, degreeTerms% "05980 1;05985 -1;16726 -1;17280 -1;19382 -1;19516 -1;19383 -1;19518 -1;23201 -1;23252 -1;24149 -1;24271 -1;26499 -1;26730 -1;26502 -1;26733 -1;30868 -1;30905 -1;24547 -1;25161 -1;27515 -1;28318 -1;27530 -1;28335 -1;31632 -1;31664 -1;32073 -1;32114 -1;32246 -1;32312 -1;32247 -1;32313 -1;32452 -1;32510 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05985 R004.1301;16726 R004.1334;17280 R004.1303;19382 R004.1335;19516 R004.1305;19383 R004.1336;19518 R004.1307;23201 R004.1337;23252 R004.1309;24149 R004.1338;24271 R004.1311;26499 R004.1339;26730 R004.1313;26502 R004.1340;26733 R004.1315;30868 R004.1341;30905 R004.1317;24547 R004.1342;25161 R004.1319;27515 R004.1343;28318 R004.1321;27530 R004.1344;28335 R004.1323;31632 R004.1345;31664 R004.1325;32073 R004.1346;32114 R004.1327;32246 R004.1347;32312 R004.1329;32247 R004.1348;32313 R004.1331;32452 R004.1349;32510 R004.1333"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05980 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-168163) 8388608, degreeTerms% "05980 1;05984 -1;17994 -1;18615 -1;19382 -1;19516 -1;22656 -1;22894 -1;23201 -1;23252 -1;24678 -1;25841 -1;26499 -1;26730 -1;30399 -1;30429 -1;30868 -1;30905 -1;27402 -1;28261 -1;27515 -1;28318 -1;31296 -1;31322 -1;31632 -1;31664 -1;32145 -1;32191 -1;32246 -1;32312 -1;32356 -1;32404 -1;32452 -1;32510 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05984 R004.1301;17994 R004.1351;18615 R004.1304;19382 R004.1335;19516 R004.1305;22656 R004.1352;22894 R004.1308;23201 R004.1337;23252 R004.1309;24678 R004.1353;25841 R004.1312;26499 R004.1339;26730 R004.1313;30399 R004.1354;30429 R004.1316;30868 R004.1341;30905 R004.1317;27402 R004.1355;28261 R004.1368;27515 R004.1343;28318 R004.1321;31296 R004.1356;31322 R004.1324;31632 R004.1345;31664 R004.1325;32145 R004.1357;32191 R004.1328;32246 R004.1347;32312 R004.1329;32356 R004.1358;32404 R004.1332;32452 R004.1349;32510 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05980 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1531189) 33554432, degreeTerms% "05980 1;05983 -1;18012 -1;18618 -1;19383 -1;19518 -1;22656 -1;22894 -1;23201 -1;23252 -1;24700 -1;25845 -1;26502 -1;26733 -1;30399 -1;30429 -1;30868 -1;30905 -1;27413 -1;28268 -1;27530 -1;28335 -1;31296 -1;31322 -1;31632 -1;31664 -1;32147 -1;32192 -1;32247 -1;32313 -1;32356 -1;32404 -1;32452 -1;32510 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05983 R004.1301;18012 R004.1370;18618 R004.1306;19383 R004.1336;19518 R004.1307;22656 R004.1352;22894 R004.1308;23201 R004.1337;23252 R004.1309;24700 R004.1360;25845 R004.1314;26502 R004.1340;26733 R004.1315;30399 R004.1354;30429 R004.1316;30868 R004.1341;30905 R004.1317;27413 R004.1364;28268 R004.1369;27530 R004.1344;28335 R004.1323;31296 R004.1356;31322 R004.1324;31632 R004.1345;31664 R004.1325;32147 R004.1362;32192 R004.1330;32247 R004.1348;32313 R004.1331;32356 R004.1358;32404 R004.1332;32452 R004.1349;32510 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05980 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1470885) 67108864, degreeTerms% "05980 1;05982 -1;21625 -1;22055 -1;24149 -1;24271 -1;24678 -1;25841 -1;26499 -1;26730 -1;24700 -1;25845 -1;26502 -1;26733 -1;30399 -1;30429 -1;30868 -1;30905 -1;23491 -1;32042 -1;32073 -1;32114 -1;32145 -1;32191 -1;32246 -1;32312 -1;32147 -1;32192 -1;32247 -1;32313 -1;32356 -1;32404 -1;32452 -1;32510 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05982 R004.1301;21625 R004.1359;22055 R004.1310;24149 R004.1338;24271 R004.1311;24678 R004.1353;25841 R004.1312;26499 R004.1339;26730 R004.1313;24700 R004.1360;25845 R004.1314;26502 R004.1340;26733 R004.1315;30399 R004.1354;30429 R004.1316;30868 R004.1341;30905 R004.1317;23491 R004.1361;32042 R004.1326;32073 R004.1346;32114 R004.1327;32145 R004.1357;32191 R004.1328;32246 R004.1347;32312 R004.1329;32147 R004.1362;32192 R004.1330;32247 R004.1348;32313 R004.1331;32356 R004.1358;32404 R004.1332;32452 R004.1349;32510 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05980 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-828065) 33554432, degreeTerms% "05980 1;05981 -1;22044 -1;25129 -1;24547 -1;25161 -1;27402 -1;28261 -1;27515 -1;28318 -1;27413 -1;28268 -1;27530 -1;28335 -1;31296 -1;31322 -1;31632 -1;31664 -1;23491 -1;32042 -1;32073 -1;32114 -1;32145 -1;32191 -1;32246 -1;32312 -1;32147 -1;32192 -1;32247 -1;32313 -1;32356 -1;32404 -1;32452 -1;32510 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05981 R004.1301;22044 R004.1363;25129 R004.1367;24547 R004.1342;25161 R004.1319;27402 R004.1355;28261 R004.1368;27515 R004.1343;28318 R004.1321;27413 R004.1364;28268 R004.1369;27530 R004.1344;28335 R004.1323;31296 R004.1356;31322 R004.1324;31632 R004.1345;31664 R004.1325;23491 R004.1361;32042 R004.1326;32073 R004.1346;32114 R004.1327;32145 R004.1357;32191 R004.1328;32246 R004.1347;32312 R004.1329;32147 R004.1362;32192 R004.1330;32247 R004.1348;32313 R004.1331;32356 R004.1358;32404 R004.1332;32452 R004.1349;32510 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows06656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06672

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01849 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-51879) 1048576, degreeTerms% "01849 1;01850 -1;05992 -1;07261 -1;09571 -2;09943 -2;12810 -1;13119 -1;12296 -1;12397 -1;12550 -2;12705 -2;12967 -1;13326 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01850 P002.0921;05992 P002.0951;12296 P002.0930;07261 P002.0942;12397 P002.0931;09571 P002.0949;12550 P002.0953;09943 P002.0943;12705 P002.0933;09571 P002.0952;12550 P002.0954;09943 P002.0944;12705 P002.0935;12810 P002.0950;12967 P002.0936;13119 P002.0945;13326 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01849 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3563663) 67108864, degreeTerms% "01849 1;01856 -1;04772 -1;07261 -1;07151 -2;09943 -2;11949 -1;13119 -1;06082 -1;12397 -1;08671 -2;12705 -2;12031 -1;13326 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01856 P002.0921;04772 P002.0938;06082 P002.0923;07151 P002.0939;08671 P002.0925;07151 P002.0940;08671 P002.0927;11949 P002.0941;12031 P002.0929;07261 P002.0942;12397 P002.0931;09943 P002.0943;12705 P002.0933;09943 P002.0944;12705 P002.0935;13119 P002.0945;13326 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01849 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (443473) 67108864, degreeTerms% "01849 1;01852 -1;05180 -1;09571 -1;07151 -1;09943 -1;08545 -1;12810 -1;11949 -1;13119 -1;06222 -1;12550 -1;08671 -1;12705 -1;09100 -1;12967 -1;12031 -1;13326 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01852 P002.0946;05180 P002.0947;06222 P002.0924;07151 P002.0939;08671 P002.0925;08545 P002.0948;09100 P002.0928;11949 P002.0941;12031 P002.0929;09571 P002.0949;12550 P002.0953;09943 P002.0943;12705 P002.0933;12810 P002.0950;12967 P002.0936;13119 P002.0945;13326 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (443473) 67108864, degreeTerms% "01849 1;01852 -1;05180 -1;09571 -1;07151 -1;09943 -1;08545 -1;12810 -1;11949 -1;13119 -1;06222 -1;12550 -1;08671 -1;12705 -1;09100 -1;12967 -1;12031 -1;13326 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01849 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-195873) 67108864, degreeTerms% "01849 1;01860 -1;04499 -1;12296 -1;06082 -1;12397 -1;06222 -2;12550 -2;08671 -2;12705 -2;09100 -1;12967 -1;12031 -1;13326 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01860 P002.0921;04499 P002.0922;06082 P002.0923;06222 P002.0924;08671 P002.0925;06222 P002.0926;08671 P002.0927;09100 P002.0928;12031 P002.0929;12296 P002.0930;12397 P002.0931;12550 P002.0953;12705 P002.0933;12550 P002.0954;12705 P002.0935;12967 P002.0936;13326 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05987 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (640105) 67108864, degreeTerms% "05987 1;05992 -1;16513 -1;17281 -1;18619 -2;19519 -2;22895 -1;23253 -1;22053 -1;24272 -1;25844 -2;26732 -2;30430 -1;30906 -1;25133 -1;25174 -1;28273 -2;28342 -2;31323 -1;31665 -1;32043 -1;32115 -1;32193 -2;32314 -2;32405 -1;32511 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05992 R004.1301;16513 R004.1302;17281 R004.1303;18619 R004.1304;19519 R004.1305;18619 R004.1306;19519 R004.1307;22895 R004.1308;23253 R004.1309;22053 R004.1310;24272 R004.1311;25844 R004.1312;26732 R004.1313;25844 R004.1314;26732 R004.1315;30430 R004.1316;30906 R004.1317;25133 R004.1318;25174 R004.1319;28273 R004.1320;28342 R004.1321;28273 R004.1322;28342 R004.1323;31323 R004.1324;31665 R004.1325;32043 R004.1326;32115 R004.1327;32193 R004.1328;32314 R004.1329;32193 R004.1330;32314 R004.1331;32405 R004.1332;32511 R004.1333"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05987 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1088001) 33554432, degreeTerms% "05987 1;05991 -1;16731 -1;17281 -1;19384 -2;19519 -2;23202 -1;23253 -1;24148 -1;24272 -1;26501 -2;26732 -2;30869 -1;30906 -1;24553 -1;25174 -1;27536 -2;28342 -2;31633 -1;31665 -1;32059 -1;32115 -1;32248 -2;32314 -2;32453 -1;32511 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05991 R004.1301;16731 R004.1334;17281 R004.1303;19384 R004.1335;19519 R004.1305;19384 R004.1336;19519 R004.1307;23202 R004.1337;23253 R004.1309;24148 R004.1338;24272 R004.1311;26501 R004.1339;26732 R004.1313;26501 R004.1340;26732 R004.1315;30869 R004.1341;30906 R004.1317;24553 R004.1371;25174 R004.1319;27536 R004.1343;28342 R004.1321;27536 R004.1344;28342 R004.1323;31633 R004.1345;31665 R004.1325;32059 R004.1346;32115 R004.1327;32248 R004.1347;32314 R004.1329;32248 R004.1348;32314 R004.1331;32453 R004.1349;32511 R004.1333"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05987 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-190737) 67108864, degreeTerms% "05987 1;05990 -1;18011 -1;18619 -1;19384 -1;19519 -1;22657 -1;22895 -1;23202 -1;23253 -1;24697 -1;25844 -1;26501 -1;26732 -1;30400 -1;30430 -1;30869 -1;30906 -1;27408 -1;28273 -1;27536 -1;28342 -1;31297 -1;31323 -1;31633 -1;31665 -1;32130 -1;32193 -1;32248 -1;32314 -1;32357 -1;32405 -1;32453 -1;32511 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05990 R004.1350;18011 R004.1351;18619 R004.1304;19384 R004.1335;19519 R004.1305;22657 R004.1352;22895 R004.1308;23202 R004.1337;23253 R004.1309;24697 R004.1353;25844 R004.1312;26501 R004.1339;26732 R004.1313;30400 R004.1354;30430 R004.1316;30869 R004.1341;30906 R004.1317;27408 R004.1355;28273 R004.1320;27536 R004.1343;28342 R004.1321;31297 R004.1356;31323 R004.1324;31633 R004.1345;31665 R004.1325;32130 R004.1357;32193 R004.1328;32248 R004.1347;32314 R004.1329;32357 R004.1358;32405 R004.1332;32453 R004.1349;32511 R004.1333"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-190737) 67108864, degreeTerms% "05987 1;05990 -1;18011 -1;18619 -1;19384 -1;19519 -1;22657 -1;22895 -1;23202 -1;23253 -1;24697 -1;25844 -1;26501 -1;26732 -1;30400 -1;30430 -1;30869 -1;30906 -1;27408 -1;28273 -1;27536 -1;28342 -1;31297 -1;31323 -1;31633 -1;31665 -1;32130 -1;32193 -1;32248 -1;32314 -1;32357 -1;32405 -1;32453 -1;32511 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05987 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (404461) 67108864, degreeTerms% "05987 1;05989 -1;21622 -1;22053 -1;24148 -1;24272 -1;24697 -2;25844 -2;26501 -2;26732 -2;30400 -1;30430 -1;30869 -1;30906 -1;23483 -1;32043 -1;32059 -1;32115 -1;32130 -2;32193 -2;32248 -2;32314 -2;32357 -1;32405 -1;32453 -1;32511 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05989 R004.1301;21622 R004.1359;22053 R004.1310;24148 R004.1338;24272 R004.1311;24697 R004.1353;25844 R004.1312;26501 R004.1339;26732 R004.1313;24697 R004.1360;25844 R004.1314;26501 R004.1340;26732 R004.1315;30400 R004.1354;30430 R004.1316;30869 R004.1341;30906 R004.1317;23483 R004.1361;32043 R004.1326;32059 R004.1346;32115 R004.1327;32130 R004.1357;32193 R004.1328;32248 R004.1347;32314 R004.1329;32130 R004.1362;32193 R004.1330;32248 R004.1348;32314 R004.1331;32357 R004.1358;32405 R004.1332;32453 R004.1349;32511 R004.1333"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05987 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1629127) 67108864, degreeTerms% "05987 1;05988 -1;22040 -1;25133 -1;24553 -1;25174 -1;27408 -2;28273 -2;27536 -2;28342 -2;31297 -1;31323 -1;31633 -1;31665 -1;23483 -1;32043 -1;32059 -1;32115 -1;32130 -2;32193 -2;32248 -2;32314 -2;32357 -1;32405 -1;32453 -1;32511 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05988 R004.1301;22040 R004.1363;25133 R004.1318;24553 R004.1371;25174 R004.1319;27408 R004.1355;28273 R004.1320;27536 R004.1343;28342 R004.1321;27408 R004.1364;28273 R004.1322;27536 R004.1344;28342 R004.1323;31297 R004.1356;31323 R004.1324;31633 R004.1345;31665 R004.1325;23483 R004.1361;32043 R004.1326;32059 R004.1346;32115 R004.1327;32130 R004.1357;32193 R004.1328;32248 R004.1347;32314 R004.1329;32130 R004.1362;32193 R004.1330;32248 R004.1348;32314 R004.1331;32357 R004.1358;32405 R004.1332;32453 R004.1349;32511 R004.1333"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01939 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-8499365) 67108864, degreeTerms% "01939 1;01940 -1;05998 -1;07290 -1;09590 -2;10027 -2;12823 -1;13132 -1;12317 -1;12419 -1;12579 -2;12743 -2;12999 -1;13358 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01940 P002.0921;05998 P002.0951;12317 P002.0930;07290 P002.0942;12419 P002.0931;09590 P003.0960;12579 P002.0953;10027 P002.0943;12743 P002.0957;09590 P003.0962;12579 P002.0954;10027 P002.0944;12743 P002.0958;12823 P003.0961;12999 P002.0936;13132 P002.0959;13358 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01939 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1247377) 33554432, degreeTerms% "01939 1;01946 -1;04842 -1;07290 -1;07205 -2;10027 -2;11977 -1;13132 -1;06157 -1;12419 -1;08797 -2;12743 -2;12080 -1;13358 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01946 P002.0921;04842 P002.0938;06157 P002.0923;07205 P002.0939;08797 P002.0925;07205 P002.0940;08797 P002.0927;11977 P002.0941;12080 P002.0929;07290 P002.0942;12419 P002.0931;10027 P002.0943;12743 P002.0957;10027 P002.0944;12743 P002.0958;13132 P002.0959;13358 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01939 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1042597) 33554432, degreeTerms% "01939 1;01942 -1;05131 -1;09590 -1;07205 -1;10027 -1;08577 -1;12823 -1;11977 -1;13132 -1;06313 -1;12579 -1;08797 -1;12743 -1;09131 -1;12999 -1;12080 -1;13358 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01942 P002.0946;05131 P002.0947;06313 P002.0924;07205 P002.0939;08797 P002.0925;08577 P002.0948;09131 P002.0928;11977 P002.0941;12080 P002.0929;09590 P003.0960;12579 P002.0953;10027 P002.0943;12743 P002.0957;12823 P003.0961;12999 P002.0936;13132 P002.0959;13358 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1042597) 33554432, degreeTerms% "01939 1;01942 -1;05131 -1;09590 -1;07205 -1;10027 -1;08577 -1;12823 -1;11977 -1;13132 -1;06313 -1;12579 -1;08797 -1;12743 -1;09131 -1;12999 -1;12080 -1;13358 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01939 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3248585) 67108864, degreeTerms% "01939 1;01950 -1;04534 -1;12317 -1;06157 -1;12419 -1;06313 -2;12579 -2;08797 -2;12743 -2;09131 -1;12999 -1;12080 -1;13358 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01950 P002.0921;04534 P002.0922;06157 P002.0923;06313 P002.0924;08797 P002.0925;06313 P002.0926;08797 P002.0927;09131 P002.0928;12080 P002.0929;12317 P002.0930;12419 P002.0931;12579 P002.0953;12743 P002.0957;12579 P002.0954;12743 P002.0958;12999 P002.0936;13358 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06688

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05993 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (236543) 33554432, degreeTerms% "05993 1;05998 -1;16514 -1;17283 -1;18616 -2;19521 -2;22896 -1;23255 -1;22056 -1;24274 -1;25843 -2;26735 -2;30431 -1;30907 -1;25135 -1;25187 -1;28276 -2;28359 -2;31324 -1;31666 -1;32044 -1;32116 -1;32194 -2;32315 -2;32406 -1;32512 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05998 R004.1301;16514 R004.1302;17283 R004.1303;18616 R004.1304;19521 R004.1305;18616 R004.1306;19521 R004.1307;22896 R004.1308;23255 R004.1309;22056 R004.1310;24274 R004.1311;25843 R004.1312;26735 R004.1313;25843 R004.1314;26735 R004.1315;30431 R004.1316;30907 R004.1317;25135 R004.1318;25187 R004.1319;28276 R004.1320;28359 R004.1321;28276 R004.1322;28359 R004.1323;31324 R004.1324;31666 R004.1325;32044 R004.1326;32116 R004.1327;32194 R004.1328;32315 R004.1329;32194 R004.1330;32315 R004.1331;32406 R004.1332;32512 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05993 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (871155) 67108864, degreeTerms% "05993 1;05997 -1;16740 -1;17283 -1;19385 -2;19521 -2;23203 -1;23255 -1;24152 -1;24274 -1;26504 -2;26735 -2;30870 -1;30907 -1;24560 -1;25187 -1;27547 -2;28359 -2;31634 -1;31666 -1;32074 -1;32116 -1;32249 -2;32315 -2;32454 -1;32512 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05997 R004.1301;16740 R004.1334;17283 R004.1303;19385 R004.1335;19521 R004.1305;19385 R004.1336;19521 R004.1307;23203 R004.1337;23255 R004.1309;24152 R004.1338;24274 R004.1311;26504 R004.1339;26735 R004.1313;26504 R004.1340;26735 R004.1315;30870 R004.1341;30907 R004.1317;24560 R004.1342;25187 R004.1319;27547 R004.1343;28359 R004.1321;27547 R004.1344;28359 R004.1323;31634 R004.1345;31666 R004.1325;32074 R004.1346;32116 R004.1327;32249 R004.1347;32315 R004.1329;32249 R004.1348;32315 R004.1331;32454 R004.1349;32512 R004.1333"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05993 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-99451) 16777216, degreeTerms% "05993 1;05996 -1;18000 -1;18616 -1;19385 -1;19521 -1;22658 -1;22896 -1;23203 -1;23255 -1;24685 -1;25843 -1;26504 -1;26735 -1;30401 -1;30431 -1;30870 -1;30907 -1;27414 -1;28276 -1;27547 -1;28359 -1;31298 -1;31324 -1;31634 -1;31666 -1;32146 -1;32194 -1;32249 -1;32315 -1;32358 -1;32406 -1;32454 -1;32512 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05996 R004.1350;18000 R004.1351;18616 R004.1304;19385 R004.1335;19521 R004.1305;22658 R004.1352;22896 R004.1308;23203 R004.1337;23255 R004.1309;24685 R004.1353;25843 R004.1312;26504 R004.1339;26735 R004.1313;30401 R004.1354;30431 R004.1316;30870 R004.1341;30907 R004.1317;27414 R004.1372;28276 R004.1320;27547 R004.1343;28359 R004.1321;31298 R004.1356;31324 R004.1324;31634 R004.1345;31666 R004.1325;32146 R004.1357;32194 R004.1328;32249 R004.1347;32315 R004.1329;32358 R004.1358;32406 R004.1332;32454 R004.1349;32512 R004.1333"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-99451) 16777216, degreeTerms% "05993 1;05996 -1;18000 -1;18616 -1;19385 -1;19521 -1;22658 -1;22896 -1;23203 -1;23255 -1;24685 -1;25843 -1;26504 -1;26735 -1;30401 -1;30431 -1;30870 -1;30907 -1;27414 -1;28276 -1;27547 -1;28359 -1;31298 -1;31324 -1;31634 -1;31666 -1;32146 -1;32194 -1;32249 -1;32315 -1;32358 -1;32406 -1;32454 -1;32512 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05993 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-439565) 33554432, degreeTerms% "05993 1;05995 -1;21626 -1;22056 -1;24152 -1;24274 -1;24685 -2;25843 -2;26504 -2;26735 -2;30401 -1;30431 -1;30870 -1;30907 -1;23492 -1;32044 -1;32074 -1;32116 -1;32146 -2;32194 -2;32249 -2;32315 -2;32358 -1;32406 -1;32454 -1;32512 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05995 R004.1301;21626 R004.1359;22056 R004.1310;24152 R004.1338;24274 R004.1311;24685 R004.1353;25843 R004.1312;26504 R004.1339;26735 R004.1313;24685 R004.1360;25843 R004.1314;26504 R004.1340;26735 R004.1315;30401 R004.1354;30431 R004.1316;30870 R004.1341;30907 R004.1317;23492 R004.1361;32044 R004.1326;32074 R004.1346;32116 R004.1327;32146 R004.1357;32194 R004.1328;32249 R004.1347;32315 R004.1329;32146 R004.1362;32194 R004.1330;32249 R004.1348;32315 R004.1331;32358 R004.1358;32406 R004.1332;32454 R004.1349;32512 R004.1333"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05993 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-138943) 16777216, degreeTerms% "05993 1;05994 -1;22045 -1;25135 -1;24560 -1;25187 -1;27414 -2;28276 -2;27547 -2;28359 -2;31298 -1;31324 -1;31634 -1;31666 -1;23492 -1;32044 -1;32074 -1;32116 -1;32146 -2;32194 -2;32249 -2;32315 -2;32358 -1;32406 -1;32454 -1;32512 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05994 R004.1301;22045 R004.1363;25135 R004.1318;24560 R004.1342;25187 R004.1319;27414 R004.1372;28276 R004.1320;27547 R004.1343;28359 R004.1321;27414 R004.1373;28276 R004.1322;27547 R004.1344;28359 R004.1323;31298 R004.1356;31324 R004.1324;31634 R004.1345;31666 R004.1325;23492 R004.1361;32044 R004.1326;32074 R004.1346;32116 R004.1327;32146 R004.1357;32194 R004.1328;32249 R004.1347;32315 R004.1329;32146 R004.1362;32194 R004.1330;32249 R004.1348;32315 R004.1331;32358 R004.1358;32406 R004.1332;32454 R004.1349;32512 R004.1333"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05999 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (249961) 8388608, degreeTerms% "05999 1;06004 -1;16515 -1;17284 -1;18620 -2;19522 -2;22898 -1;23256 -1;22063 -1;24276 -1;25847 -2;26737 -2;30432 -1;30908 -1;25125 -1;25182 -1;28265 -2;28352 -2;31325 -1;31667 -1;32045 -1;32117 -1;32195 -2;32316 -2;32407 -1;32513 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06004 R004.1301;16515 R004.1302;17284 R004.1303;18620 R004.1374;19522 R004.1305;18620 R004.1375;19522 R004.1307;22898 R004.1308;23256 R004.1309;22063 R004.1310;24276 R004.1311;25847 R004.1376;26737 R004.1313;25847 R004.1377;26737 R004.1315;30432 R004.1316;30908 R004.1317;25125 R004.1318;25182 R004.1319;28265 R004.1320;28352 R004.1321;28265 R004.1322;28352 R004.1323;31325 R004.1324;31667 R004.1325;32045 R004.1326;32117 R004.1327;32195 R004.1328;32316 R004.1329;32195 R004.1330;32316 R004.1331;32407 R004.1332;32513 R004.1333"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05999 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-392507) 4194304, degreeTerms% "05999 1;06003 -1;16741 -1;17284 -1;19386 -2;19522 -2;23204 -1;23256 -1;24153 -1;24276 -1;26506 -2;26737 -2;30871 -1;30908 -1;24555 -1;25182 -1;27540 -2;28352 -2;31627 -1;31667 -1;32075 -1;32117 -1;32250 -2;32316 -2;32455 -1;32513 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06003 R004.1301;16741 R004.1334;17284 R004.1303;19386 R004.1335;19522 R004.1305;19386 R004.1336;19522 R004.1307;23204 R004.1337;23256 R004.1309;24153 R004.1338;24276 R004.1311;26506 R004.1339;26737 R004.1313;26506 R004.1340;26737 R004.1315;30871 R004.1341;30908 R004.1317;24555 R004.1342;25182 R004.1319;27540 R004.1343;28352 R004.1321;27540 R004.1344;28352 R004.1323;31627 R004.1365;31667 R004.1325;32075 R004.1378;32117 R004.1327;32250 R004.1347;32316 R004.1329;32250 R004.1348;32316 R004.1331;32455 R004.1349;32513 R004.1333"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05999 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-19997) 33554432, degreeTerms% "05999 1;06002 -1;18013 -1;18620 -1;19386 -1;19522 -1;22660 -1;22898 -1;23204 -1;23256 -1;24708 -1;25847 -1;26506 -1;26737 -1;30402 -1;30432 -1;30871 -1;30908 -1;27415 -1;28265 -1;27540 -1;28352 -1;31292 -1;31325 -1;31627 -1;31667 -1;32148 -1;32195 -1;32250 -1;32316 -1;32359 -1;32407 -1;32455 -1;32513 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06002 R004.1350;18013 R004.1351;18620 R004.1374;19386 R004.1335;19522 R004.1305;22660 R004.1352;22898 R004.1308;23204 R004.1337;23256 R004.1309;24708 R004.1353;25847 R004.1376;26506 R004.1339;26737 R004.1313;30402 R004.1354;30432 R004.1316;30871 R004.1341;30908 R004.1317;27415 R004.1355;28265 R004.1320;27540 R004.1343;28352 R004.1321;31292 R004.1366;31325 R004.1324;31627 R004.1365;31667 R004.1325;32148 R004.1379;32195 R004.1328;32250 R004.1347;32316 R004.1329;32359 R004.1358;32407 R004.1332;32455 R004.1349;32513 R004.1333"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-19997) 33554432, degreeTerms% "05999 1;06002 -1;18013 -1;18620 -1;19386 -1;19522 -1;22660 -1;22898 -1;23204 -1;23256 -1;24708 -1;25847 -1;26506 -1;26737 -1;30402 -1;30432 -1;30871 -1;30908 -1;27415 -1;28265 -1;27540 -1;28352 -1;31292 -1;31325 -1;31627 -1;31667 -1;32148 -1;32195 -1;32250 -1;32316 -1;32359 -1;32407 -1;32455 -1;32513 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05999 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2589273) 67108864, degreeTerms% "05999 1;06001 -1;21636 -1;22063 -1;24153 -1;24276 -1;24708 -2;25847 -2;26506 -2;26737 -2;30402 -1;30432 -1;30871 -1;30908 -1;23493 -1;32045 -1;32075 -1;32117 -1;32148 -2;32195 -2;32250 -2;32316 -2;32359 -1;32407 -1;32455 -1;32513 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06001 R004.1301;21636 R004.1359;22063 R004.1310;24153 R004.1338;24276 R004.1311;24708 R004.1353;25847 R004.1376;26506 R004.1339;26737 R004.1313;24708 R004.1360;25847 R004.1377;26506 R004.1340;26737 R004.1315;30402 R004.1354;30432 R004.1316;30871 R004.1341;30908 R004.1317;23493 R004.1361;32045 R004.1326;32075 R004.1378;32117 R004.1327;32148 R004.1379;32195 R004.1328;32250 R004.1347;32316 R004.1329;32148 R004.1380;32195 R004.1330;32250 R004.1348;32316 R004.1331;32359 R004.1358;32407 R004.1332;32455 R004.1349;32513 R004.1333"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05999 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2344799) 33554432, degreeTerms% "05999 1;06000 -1;22028 -1;25125 -1;24555 -1;25182 -1;27415 -2;28265 -2;27540 -2;28352 -2;31292 -1;31325 -1;31627 -1;31667 -1;23493 -1;32045 -1;32075 -1;32117 -1;32148 -2;32195 -2;32250 -2;32316 -2;32359 -1;32407 -1;32455 -1;32513 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06000 R004.1301;22028 R004.1363;25125 R004.1318;24555 R004.1342;25182 R004.1319;27415 R004.1355;28265 R004.1320;27540 R004.1343;28352 R004.1321;27415 R004.1364;28265 R004.1322;27540 R004.1344;28352 R004.1323;31292 R004.1366;31325 R004.1324;31627 R004.1365;31667 R004.1325;23493 R004.1361;32045 R004.1326;32075 R004.1378;32117 R004.1327;32148 R004.1379;32195 R004.1328;32250 R004.1347;32316 R004.1329;32148 R004.1380;32195 R004.1330;32250 R004.1348;32316 R004.1331;32359 R004.1358;32407 R004.1332;32455 R004.1349;32513 R004.1333"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06005 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (127061) 1048576, degreeTerms% "06005 1;06011 -1;16517 -1;17285 -1;18621 -1;19523 -1;18622 -1;19525 -1;22899 -1;23258 -1;22066 -1;24277 -1;25848 -1;26738 -1;25850 -1;26741 -1;30435 -1;30912 -1;25128 -1;25160 -1;28260 -1;28317 -1;28267 -1;28334 -1;31328 -1;31671 -1;32047 -1;32118 -1;32196 -1;32317 -1;32197 -1;32318 -1;32408 -1;32514 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06011 R004.1301;16517 R004.1302;17285 R004.1303;18621 R004.1374;19523 R004.1305;18622 R004.1375;19525 R004.1307;22899 R004.1308;23258 R004.1309;22066 R004.1310;24277 R004.1311;25848 R004.1376;26738 R004.1313;25850 R004.1377;26741 R004.1315;30435 R004.1316;30912 R004.1317;25128 R004.1318;25160 R004.1319;28260 R004.1368;28317 R004.1321;28267 R004.1322;28334 R004.1323;31328 R004.1324;31671 R004.1325;32047 R004.1326;32118 R004.1327;32196 R004.1328;32317 R004.1329;32197 R004.1330;32318 R004.1331;32408 R004.1332;32514 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06005 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (2652255) 16777216, degreeTerms% "06005 1;06010 -1;16727 -1;17285 -1;19387 -1;19523 -1;19388 -1;19525 -1;23205 -1;23258 -1;24155 -1;24277 -1;26507 -1;26738 -1;26510 -1;26741 -1;30873 -1;30912 -1;24546 -1;25160 -1;27514 -1;28317 -1;27529 -1;28334 -1;31630 -1;31671 -1;32076 -1;32118 -1;32251 -1;32317 -1;32252 -1;32318 -1;32456 -1;32514 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06010 R004.1301;16727 R004.1334;17285 R004.1303;19387 R004.1335;19523 R004.1305;19388 R004.1336;19525 R004.1307;23205 R004.1337;23258 R004.1309;24155 R004.1338;24277 R004.1311;26507 R004.1339;26738 R004.1313;26510 R004.1340;26741 R004.1315;30873 R004.1341;30912 R004.1317;24546 R004.1342;25160 R004.1319;27514 R004.1343;28317 R004.1321;27529 R004.1344;28334 R004.1323;31630 R004.1365;31671 R004.1325;32076 R004.1378;32118 R004.1327;32251 R004.1347;32317 R004.1329;32252 R004.1348;32318 R004.1331;32456 R004.1349;32514 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06005 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2439807) 67108864, degreeTerms% "06005 1;06009 -1;17995 -1;18621 -1;19387 -1;19523 -1;22661 -1;22899 -1;23205 -1;23258 -1;24681 -1;25848 -1;26507 -1;26738 -1;30403 -1;30435 -1;30873 -1;30912 -1;27401 -1;28260 -1;27514 -1;28317 -1;31294 -1;31328 -1;31630 -1;31671 -1;32149 -1;32196 -1;32251 -1;32317 -1;32360 -1;32408 -1;32456 -1;32514 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06009 R004.1301;17995 R004.1351;18621 R004.1374;19387 R004.1335;19523 R004.1305;22661 R004.1352;22899 R004.1308;23205 R004.1337;23258 R004.1309;24681 R004.1353;25848 R004.1376;26507 R004.1339;26738 R004.1313;30403 R004.1354;30435 R004.1316;30873 R004.1341;30912 R004.1317;27401 R004.1355;28260 R004.1368;27514 R004.1343;28317 R004.1321;31294 R004.1366;31328 R004.1324;31630 R004.1365;31671 R004.1325;32149 R004.1379;32196 R004.1328;32251 R004.1347;32317 R004.1329;32360 R004.1358;32408 R004.1332;32456 R004.1349;32514 R004.1333"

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

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06005 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (201517) 33554432, degreeTerms% "06005 1;06008 -1;18015 -1;18622 -1;19388 -1;19525 -1;22661 -1;22899 -1;23205 -1;23258 -1;24709 -1;25850 -1;26510 -1;26741 -1;30403 -1;30435 -1;30873 -1;30912 -1;27412 -1;28267 -1;27529 -1;28334 -1;31294 -1;31328 -1;31630 -1;31671 -1;32150 -1;32197 -1;32252 -1;32318 -1;32360 -1;32408 -1;32456 -1;32514 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06008 R004.1301;18015 R004.1370;18622 R004.1375;19388 R004.1336;19525 R004.1307;22661 R004.1352;22899 R004.1308;23205 R004.1337;23258 R004.1309;24709 R004.1360;25850 R004.1377;26510 R004.1340;26741 R004.1315;30403 R004.1354;30435 R004.1316;30873 R004.1341;30912 R004.1317;27412 R004.1364;28267 R004.1322;27529 R004.1344;28334 R004.1323;31294 R004.1366;31328 R004.1324;31630 R004.1365;31671 R004.1325;32150 R004.1380;32197 R004.1330;32252 R004.1348;32318 R004.1331;32360 R004.1358;32408 R004.1332;32456 R004.1349;32514 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows06688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06704

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06005 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-457899) 33554432, degreeTerms% "06005 1;06007 -1;21637 -1;22066 -1;24155 -1;24277 -1;24681 -1;25848 -1;26507 -1;26738 -1;24709 -1;25850 -1;26510 -1;26741 -1;30403 -1;30435 -1;30873 -1;30912 -1;23495 -1;32047 -1;32076 -1;32118 -1;32149 -1;32196 -1;32251 -1;32317 -1;32150 -1;32197 -1;32252 -1;32318 -1;32360 -1;32408 -1;32456 -1;32514 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06007 R004.1301;21637 R004.1359;22066 R004.1310;24155 R004.1338;24277 R004.1311;24681 R004.1353;25848 R004.1376;26507 R004.1339;26738 R004.1313;24709 R004.1360;25850 R004.1377;26510 R004.1340;26741 R004.1315;30403 R004.1354;30435 R004.1316;30873 R004.1341;30912 R004.1317;23495 R004.1361;32047 R004.1326;32076 R004.1378;32118 R004.1327;32149 R004.1379;32196 R004.1328;32251 R004.1347;32317 R004.1329;32150 R004.1380;32197 R004.1330;32252 R004.1348;32318 R004.1331;32360 R004.1358;32408 R004.1332;32456 R004.1349;32514 R004.1333"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06005 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (5335135) 67108864, degreeTerms% "06005 1;06006 -1;22032 -1;25128 -1;24546 -1;25160 -1;27401 -1;28260 -1;27514 -1;28317 -1;27412 -1;28267 -1;27529 -1;28334 -1;31294 -1;31328 -1;31630 -1;31671 -1;23495 -1;32047 -1;32076 -1;32118 -1;32149 -1;32196 -1;32251 -1;32317 -1;32150 -1;32197 -1;32252 -1;32318 -1;32360 -1;32408 -1;32456 -1;32514 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06006 R004.1301;22032 R004.1363;25128 R004.1318;24546 R004.1342;25160 R004.1319;27401 R004.1355;28260 R004.1368;27514 R004.1343;28317 R004.1321;27412 R004.1364;28267 R004.1322;27529 R004.1344;28334 R004.1323;31294 R004.1366;31328 R004.1324;31630 R004.1365;31671 R004.1325;23495 R004.1361;32047 R004.1326;32076 R004.1378;32118 R004.1327;32149 R004.1379;32196 R004.1328;32251 R004.1347;32317 R004.1329;32150 R004.1380;32197 R004.1330;32252 R004.1348;32318 R004.1331;32360 R004.1358;32408 R004.1332;32456 R004.1349;32514 R004.1333"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06012 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (3216303) 33554432, degreeTerms% "06012 1;06017 -1;16518 -1;17286 -1;18623 -2;19526 -2;22900 -1;23259 -1;22064 -1;24278 -1;25849 -2;26740 -2;30436 -1;30913 -1;25129 -1;25173 -1;28268 -2;28341 -2;31329 -1;31672 -1;32048 -1;32119 -1;32198 -2;32319 -2;32409 -1;32515 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06017 R004.1301;16518 R004.1302;17286 R004.1303;18623 R004.1374;19526 R004.1305;18623 R004.1375;19526 R004.1307;22900 R004.1308;23259 R004.1309;22064 R004.1310;24278 R004.1311;25849 R004.1376;26740 R004.1313;25849 R004.1377;26740 R004.1315;30436 R004.1316;30913 R004.1317;25129 R004.1318;25173 R004.1319;28268 R004.1320;28341 R004.1321;28268 R004.1322;28341 R004.1323;31329 R004.1324;31672 R004.1325;32048 R004.1326;32119 R004.1327;32198 R004.1328;32319 R004.1329;32198 R004.1330;32319 R004.1331;32409 R004.1332;32515 R004.1333"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06012 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2741669) 67108864, degreeTerms% "06012 1;06016 -1;16732 -1;17286 -1;19389 -2;19526 -2;23206 -1;23259 -1;24154 -1;24278 -1;26509 -2;26740 -2;30874 -1;30913 -1;24551 -1;25173 -1;27535 -2;28341 -2;31631 -1;31672 -1;32061 -1;32119 -1;32253 -2;32319 -2;32457 -1;32515 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06016 R004.1301;16732 R004.1334;17286 R004.1303;19389 R004.1335;19526 R004.1305;19389 R004.1336;19526 R004.1307;23206 R004.1337;23259 R004.1309;24154 R004.1338;24278 R004.1311;26509 R004.1339;26740 R004.1313;26509 R004.1340;26740 R004.1315;30874 R004.1341;30913 R004.1317;24551 R004.1371;25173 R004.1319;27535 R004.1343;28341 R004.1321;27535 R004.1344;28341 R004.1323;31631 R004.1365;31672 R004.1325;32061 R004.1346;32119 R004.1327;32253 R004.1347;32319 R004.1329;32253 R004.1348;32319 R004.1331;32457 R004.1349;32515 R004.1333"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06012 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (537339) 67108864, degreeTerms% "06012 1;06015 -1;18014 -1;18623 -1;19389 -1;19526 -1;22662 -1;22900 -1;23206 -1;23259 -1;24703 -1;25849 -1;26509 -1;26740 -1;30404 -1;30436 -1;30874 -1;30913 -1;27407 -1;28268 -1;27535 -1;28341 -1;31295 -1;31329 -1;31631 -1;31672 -1;32132 -1;32198 -1;32253 -1;32319 -1;32361 -1;32409 -1;32457 -1;32515 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06015 R004.1350;18014 R004.1351;18623 R004.1374;19389 R004.1335;19526 R004.1305;22662 R004.1352;22900 R004.1308;23206 R004.1337;23259 R004.1309;24703 R004.1353;25849 R004.1376;26509 R004.1339;26740 R004.1313;30404 R004.1354;30436 R004.1316;30874 R004.1341;30913 R004.1317;27407 R004.1355;28268 R004.1320;27535 R004.1343;28341 R004.1321;31295 R004.1366;31329 R004.1324;31631 R004.1365;31672 R004.1325;32132 R004.1357;32198 R004.1328;32253 R004.1347;32319 R004.1329;32361 R004.1358;32409 R004.1332;32457 R004.1349;32515 R004.1333"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (537339) 67108864, degreeTerms% "06012 1;06015 -1;18014 -1;18623 -1;19389 -1;19526 -1;22662 -1;22900 -1;23206 -1;23259 -1;24703 -1;25849 -1;26509 -1;26740 -1;30404 -1;30436 -1;30874 -1;30913 -1;27407 -1;28268 -1;27535 -1;28341 -1;31295 -1;31329 -1;31631 -1;31672 -1;32132 -1;32198 -1;32253 -1;32319 -1;32361 -1;32409 -1;32457 -1;32515 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06012 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-274361) 33554432, degreeTerms% "06012 1;06014 -1;21629 -1;22064 -1;24154 -1;24278 -1;24703 -2;25849 -2;26509 -2;26740 -2;30404 -1;30436 -1;30874 -1;30913 -1;23484 -1;32048 -1;32061 -1;32119 -1;32132 -2;32198 -2;32253 -2;32319 -2;32361 -1;32409 -1;32457 -1;32515 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06014 R004.1301;21629 R004.1359;22064 R004.1310;24154 R004.1338;24278 R004.1311;24703 R004.1353;25849 R004.1376;26509 R004.1339;26740 R004.1313;24703 R004.1360;25849 R004.1377;26509 R004.1340;26740 R004.1315;30404 R004.1354;30436 R004.1316;30874 R004.1341;30913 R004.1317;23484 R004.1361;32048 R004.1326;32061 R004.1346;32119 R004.1327;32132 R004.1357;32198 R004.1328;32253 R004.1347;32319 R004.1329;32132 R004.1362;32198 R004.1330;32253 R004.1348;32319 R004.1331;32361 R004.1358;32409 R004.1332;32457 R004.1349;32515 R004.1333"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06012 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-825749) 8388608, degreeTerms% "06012 1;06013 -1;22030 -1;25129 -1;24551 -1;25173 -1;27407 -2;28268 -2;27535 -2;28341 -2;31295 -1;31329 -1;31631 -1;31672 -1;23484 -1;32048 -1;32061 -1;32119 -1;32132 -2;32198 -2;32253 -2;32319 -2;32361 -1;32409 -1;32457 -1;32515 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06013 R004.1301;22030 R004.1363;25129 R004.1318;24551 R004.1371;25173 R004.1319;27407 R004.1355;28268 R004.1320;27535 R004.1343;28341 R004.1321;27407 R004.1364;28268 R004.1322;27535 R004.1344;28341 R004.1323;31295 R004.1366;31329 R004.1324;31631 R004.1365;31672 R004.1325;23484 R004.1361;32048 R004.1326;32061 R004.1346;32119 R004.1327;32132 R004.1357;32198 R004.1328;32253 R004.1347;32319 R004.1329;32132 R004.1362;32198 R004.1330;32253 R004.1348;32319 R004.1331;32361 R004.1358;32409 R004.1332;32457 R004.1349;32515 R004.1333"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06018 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-577499) 16777216, degreeTerms% "06018 1;06023 -1;16519 -1;17287 -1;18622 -2;19528 -2;22901 -1;23261 -1;22067 -1;24279 -1;25850 -2;26743 -2;30437 -1;30914 -1;25131 -1;25184 -1;28271 -2;28355 -2;31330 -1;31673 -1;32049 -1;32120 -1;32199 -2;32320 -2;32410 -1;32516 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06023 R004.1301;16519 R004.1302;17287 R004.1303;18622 R004.1304;19528 R004.1305;18622 R004.1306;19528 R004.1307;22901 R004.1308;23261 R004.1309;22067 R004.1310;24279 R004.1311;25850 R004.1312;26743 R004.1313;25850 R004.1314;26743 R004.1315;30437 R004.1316;30914 R004.1317;25131 R004.1318;25184 R004.1319;28271 R004.1320;28355 R004.1321;28271 R004.1322;28355 R004.1323;31330 R004.1324;31673 R004.1325;32049 R004.1326;32120 R004.1327;32199 R004.1328;32320 R004.1329;32199 R004.1330;32320 R004.1331;32410 R004.1332;32516 R004.1333"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06018 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (393971) 33554432, degreeTerms% "06018 1;06022 -1;16742 -1;17287 -1;19390 -2;19528 -2;23207 -1;23261 -1;24158 -1;24279 -1;26512 -2;26743 -2;30875 -1;30914 -1;24557 -1;25184 -1;27543 -2;28355 -2;31634 -1;31673 -1;32077 -1;32120 -1;32254 -2;32320 -2;32458 -1;32516 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06022 R004.1301;16742 R004.1334;17287 R004.1303;19390 R004.1335;19528 R004.1305;19390 R004.1336;19528 R004.1307;23207 R004.1337;23261 R004.1309;24158 R004.1338;24279 R004.1311;26512 R004.1339;26743 R004.1313;26512 R004.1340;26743 R004.1315;30875 R004.1341;30914 R004.1317;24557 R004.1342;25184 R004.1319;27543 R004.1343;28355 R004.1321;27543 R004.1344;28355 R004.1323;31634 R004.1365;31673 R004.1325;32077 R004.1378;32120 R004.1327;32254 R004.1347;32320 R004.1329;32254 R004.1348;32320 R004.1331;32458 R004.1349;32516 R004.1333"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06018 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-820341) 33554432, degreeTerms% "06018 1;06021 -1;18001 -1;18622 -1;19390 -1;19528 -1;22663 -1;22901 -1;23207 -1;23261 -1;24688 -1;25850 -1;26512 -1;26743 -1;30405 -1;30437 -1;30875 -1;30914 -1;27412 -1;28271 -1;27543 -1;28355 -1;31298 -1;31330 -1;31634 -1;31673 -1;32150 -1;32199 -1;32254 -1;32320 -1;32362 -1;32410 -1;32458 -1;32516 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06021 R004.1350;18001 R004.1351;18622 R004.1304;19390 R004.1335;19528 R004.1305;22663 R004.1352;22901 R004.1308;23207 R004.1337;23261 R004.1309;24688 R004.1353;25850 R004.1312;26512 R004.1339;26743 R004.1313;30405 R004.1354;30437 R004.1316;30875 R004.1341;30914 R004.1317;27412 R004.1372;28271 R004.1320;27543 R004.1343;28355 R004.1321;31298 R004.1366;31330 R004.1324;31634 R004.1365;31673 R004.1325;32150 R004.1357;32199 R004.1328;32254 R004.1347;32320 R004.1329;32362 R004.1358;32410 R004.1332;32458 R004.1349;32516 R004.1333"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-820341) 33554432, degreeTerms% "06018 1;06021 -1;18001 -1;18622 -1;19390 -1;19528 -1;22663 -1;22901 -1;23207 -1;23261 -1;24688 -1;25850 -1;26512 -1;26743 -1;30405 -1;30437 -1;30875 -1;30914 -1;27412 -1;28271 -1;27543 -1;28355 -1;31298 -1;31330 -1;31634 -1;31673 -1;32150 -1;32199 -1;32254 -1;32320 -1;32362 -1;32410 -1;32458 -1;32516 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06018 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-7179) 8388608, degreeTerms% "06018 1;06020 -1;21638 -1;22067 -1;24158 -1;24279 -1;24688 -2;25850 -2;26512 -2;26743 -2;30405 -1;30437 -1;30875 -1;30914 -1;23496 -1;32049 -1;32077 -1;32120 -1;32150 -2;32199 -2;32254 -2;32320 -2;32362 -1;32410 -1;32458 -1;32516 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06020 R004.1301;21638 R004.1359;22067 R004.1310;24158 R004.1338;24279 R004.1311;24688 R004.1353;25850 R004.1312;26512 R004.1339;26743 R004.1313;24688 R004.1360;25850 R004.1314;26512 R004.1340;26743 R004.1315;30405 R004.1354;30437 R004.1316;30875 R004.1341;30914 R004.1317;23496 R004.1361;32049 R004.1326;32077 R004.1378;32120 R004.1327;32150 R004.1357;32199 R004.1328;32254 R004.1347;32320 R004.1329;32150 R004.1362;32199 R004.1330;32254 R004.1348;32320 R004.1331;32362 R004.1358;32410 R004.1332;32458 R004.1349;32516 R004.1333"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06018 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-62205) 16777216, degreeTerms% "06018 1;06019 -1;22033 -1;25131 -1;24557 -1;25184 -1;27412 -2;28271 -2;27543 -2;28355 -2;31298 -1;31330 -1;31634 -1;31673 -1;23496 -1;32049 -1;32077 -1;32120 -1;32150 -2;32199 -2;32254 -2;32320 -2;32362 -1;32410 -1;32458 -1;32516 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06019 R004.1301;22033 R004.1363;25131 R004.1318;24557 R004.1342;25184 R004.1319;27412 R004.1372;28271 R004.1320;27543 R004.1343;28355 R004.1321;27412 R004.1373;28271 R004.1322;27543 R004.1344;28355 R004.1323;31298 R004.1366;31330 R004.1324;31634 R004.1365;31673 R004.1325;23496 R004.1361;32049 R004.1326;32077 R004.1378;32120 R004.1327;32150 R004.1357;32199 R004.1328;32254 R004.1347;32320 R004.1329;32150 R004.1362;32199 R004.1330;32254 R004.1348;32320 R004.1331;32362 R004.1358;32410 R004.1332;32458 R004.1349;32516 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-8362567) 67108864, degreeTerms% "00074 1;00078 -1;00289 -1;00530 -1;00595 -1;00683 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00078 P001.0443;00289 P001.0477;00530 P001.0478;00595 P001.0479;00683 P001.0480"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-4861317) 67108864, degreeTerms% "00074 1;00084 -1;00279 -1;00530 -1;00579 -1;00683 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00084 P001.0443;00279 P001.0481;00530 P001.0478;00579 P001.0482;00683 P001.0480"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows06704
end
