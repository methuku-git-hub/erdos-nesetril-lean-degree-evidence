module

meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R001
public import ENReplay.DegreeTransfer.R003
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
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P005
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.DegreeTransfer.P002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P016
public import ENReplay.Keys.P019
public import ENReplay.Keys.P037
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047

@[expose] public section

/- ENReplay.Batches.Degree.B0102 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05912 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-830173) 67108864, degreeTerms% "05912 1;05913 -1;21986 -1;24319 -1;22432 -1;24402 -1;26050 -2;26819 -2;26263 -2;26963 -2;30349 -1;30810 -1;30387 -1;30855 -1;31640 -1;31681 -1;31692 -1;31721 -1;31754 -2;31820 -2;31838 -2;31883 -2;31919 -1;31973 -1;31984 -1;32022 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05913 R003.1267;21986 R003.1274;24319 R003.1226;22432 R003.1270;24402 R003.1227;26050 R003.1251;26819 R003.1228;26263 R003.1252;26963 R003.1229;26050 R003.1273;26819 R003.1230;26263 R003.1271;26963 R003.1231;30349 R003.1253;30810 R003.1232;30387 R003.1254;30855 R003.1233;31640 R003.1263;31681 R003.1234;31692 R003.1264;31721 R003.1235;31754 R003.1255;31820 R003.1236;31838 R003.1256;31883 R003.1237;31754 R003.1265;31820 R003.1238;31838 R003.1266;31883 R003.1239;31919 R003.1257;31973 R003.1240;31984 R003.1258;32022 R003.1241"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02311 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-366469) 16777216, degreeTerms% "02311 1;02321 -1;04655 -1;06880 -1;06833 -1;09379 -1;06878 -1;09417 -1;09378 -1;12247 -1;12452 -1;13250 -1;13204 -1;14125 -1;13248 -1;14180 -1;14124 -1;14433 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02321 P003.1018;04655 P003.1024;06833 P003.1025;06878 P003.1026;09378 R003.1277;06880 P003.1028;09379 P003.1029;09417 P003.1030;12247 R003.1278;12452 P003.1032;13204 P003.1033;13248 P003.1034;14124 P003.1035;13250 P003.1036;14125 P003.1037;14180 P003.1038;14433 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02311 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1160275) 67108864, degreeTerms% "02311 1;02313 -1;05923 -1;06880 -1;08932 -1;09379 -1;08980 -1;09417 -1;12152 -1;12247 -1;13072 -1;13250 -1;13849 -1;14125 -1;13904 -1;14180 -1;14341 -1;14433 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02313 P003.1018;05923 P003.1059;06880 P003.1028;08932 P003.1042;09379 P003.1029;08980 P003.1050;09417 P003.1030;12152 P003.1043;12247 R003.1278;13072 P003.1054;13250 P003.1036;13849 P003.1046;14125 P003.1037;13904 P003.1052;14180 P003.1038;14341 P003.1047;14433 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02311 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (18025) 67108864, degreeTerms% "02311 1;02317 -1;05898 -1;06833 -1;08932 -1;09379 -1;08931 -1;09378 -1;12152 -1;12247 -1;13043 -1;13204 -1;13849 -1;14125 -1;13848 -1;14124 -1;14341 -1;14433 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02317 P003.1018;05898 P003.1040;06833 P003.1025;08931 P003.1041;09378 R003.1277;08932 P003.1042;09379 P003.1029;12152 P003.1043;12247 R003.1278;13043 P003.1058;13204 P003.1033;13848 P003.1045;14124 P003.1035;13849 P003.1046;14125 P003.1037;14341 P003.1047;14433 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02311 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-859669) 16777216, degreeTerms% "02311 1;02314 -1;05921 -1;06878 -1;08980 -1;09417 -1;08931 -1;09378 -1;12152 -1;12247 -1;13070 -1;13248 -1;13904 -1;14180 -1;13848 -1;14124 -1;14341 -1;14433 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02314 P003.1018;05921 P003.1049;06878 P003.1026;08931 P003.1041;09378 R003.1277;08980 P003.1050;09417 P003.1030;12152 P003.1043;12247 R003.1278;13070 P003.1051;13248 P003.1034;13848 P003.1045;14124 P003.1035;13904 P003.1052;14180 P003.1038;14341 P003.1047;14433 P003.1039"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02311 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-161861) 16777216, degreeTerms% "02311 1;02312 -1;11955 -1;12452 -1;13072 -1;13250 -1;13043 -1;13204 -1;13849 -1;14125 -1;13070 -1;13248 -1;13904 -1;14180 -1;13848 -1;14124 -1;14341 -1;14433 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02312 P003.1018;11955 P003.1053;12452 P003.1032;13043 P003.1058;13204 P003.1033;13070 P003.1051;13248 P003.1034;13848 P003.1045;14124 P003.1035;13072 P003.1054;13250 P003.1036;13849 P003.1046;14125 P003.1037;13904 P003.1052;14180 P003.1038;14341 P003.1047;14433 P003.1039"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05918 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (76093) 67108864, degreeTerms% "05918 1;05924 -1;16493 -1;17262 -1;18570 -1;19362 -1;18578 -1;19369 -1;22623 -1;23188 -1;22407 -1;24383 -1;26230 -1;26930 -1;26247 -1;26939 -1;30377 -1;30839 -1;24314 -1;24403 -1;26820 -1;26964 -1;26825 -1;26969 -1;30811 -1;30856 -1;31682 -1;31722 -1;31821 -1;31884 -1;31827 -1;31890 -1;31974 -1;32023 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05924 R003.1267;16493 R003.1210;17262 R003.1211;18570 R003.1212;19362 R003.1213;18578 R003.1214;19369 R003.1215;22623 R003.1216;23188 R003.1217;22407 R003.1218;24383 R003.1219;26230 R003.1220;26930 R003.1221;26247 R003.1222;26939 R003.1223;30377 R003.1224;30839 R003.1225;24314 R003.1226;24403 R003.1227;26820 R003.1228;26964 R003.1229;26825 R003.1230;26969 R003.1231;30811 R003.1232;30856 R003.1233;31682 R003.1234;31722 R003.1235;31821 R003.1236;31884 R003.1237;31827 R003.1238;31890 R003.1239;31974 R003.1240;32023 R003.1241"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05918 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-386263) 33554432, degreeTerms% "05918 1;05923 -1;16505 -1;17262 -1;18599 -1;19362 -1;18603 -1;19369 -1;22643 -1;23188 -1;24302 -1;24383 -1;26786 -1;26930 -1;26795 -1;26939 -1;30787 -1;30839 -1;22426 -1;24403 -1;26262 -1;26964 -1;26268 -1;26969 -1;30388 -1;30856 -1;31693 -1;31722 -1;31839 -1;31884 -1;31842 -1;31890 -1;31985 -1;32023 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05923 R003.1267;16505 R003.1268;17262 R003.1211;18599 R003.1244;19362 R003.1213;18603 R003.1269;19369 R003.1215;22643 R003.1246;23188 R003.1217;24302 R003.1260;24383 R003.1219;26786 R003.1248;26930 R003.1221;26795 R003.1262;26939 R003.1223;30787 R003.1250;30839 R003.1225;22426 R003.1270;24403 R003.1227;26262 R003.1252;26964 R003.1229;26268 R003.1271;26969 R003.1231;30388 R003.1254;30856 R003.1233;31693 R003.1264;31722 R003.1235;31839 R003.1256;31884 R003.1237;31842 R003.1266;31890 R003.1239;31985 R003.1258;32023 R003.1241"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05918 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (17459) 33554432, degreeTerms% "05918 1;05922 -1;18377 -1;18570 -1;18599 -1;19362 -1;22507 -1;22623 -1;22643 -1;23188 -1;26030 -1;26230 -1;26786 -1;26930 -1;30334 -1;30377 -1;30787 -1;30839 -1;26049 -1;26820 -1;26262 -1;26964 -1;30350 -1;30811 -1;30388 -1;30856 -1;31755 -1;31821 -1;31839 -1;31884 -1;31920 -1;31974 -1;31985 -1;32023 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05922 R003.1267;18377 R003.1279;18570 R003.1212;18599 R003.1244;19362 R003.1213;22507 R003.1245;22623 R003.1216;22643 R003.1246;23188 R003.1217;26030 R004.1280;26230 R003.1220;26786 R003.1248;26930 R003.1221;30334 R003.1249;30377 R003.1224;30787 R003.1250;30839 R003.1225;26049 R003.1251;26820 R003.1228;26262 R003.1252;26964 R003.1229;30350 R003.1253;30811 R003.1232;30388 R003.1254;30856 R003.1233;31755 R003.1255;31821 R003.1236;31839 R003.1256;31884 R003.1237;31920 R003.1257;31974 R003.1240;31985 R003.1258;32023 R003.1241"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05918 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-392985) 67108864, degreeTerms% "05918 1;05921 -1;18381 -1;18578 -1;18603 -1;19369 -1;22507 -1;22623 -1;22643 -1;23188 -1;26038 -1;26247 -1;26795 -1;26939 -1;30334 -1;30377 -1;30787 -1;30839 -1;26053 -1;26825 -1;26268 -1;26969 -1;30350 -1;30811 -1;30388 -1;30856 -1;31761 -1;31827 -1;31842 -1;31890 -1;31920 -1;31974 -1;31985 -1;32023 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05921 R003.1267;18381 R003.1272;18578 R003.1214;18603 R003.1269;19369 R003.1215;22507 R003.1245;22623 R003.1216;22643 R003.1246;23188 R003.1217;26038 R003.1261;26247 R003.1222;26795 R003.1262;26939 R003.1223;30334 R003.1249;30377 R003.1224;30787 R003.1250;30839 R003.1225;26053 R003.1273;26825 R003.1230;26268 R003.1271;26969 R003.1231;30350 R003.1253;30811 R003.1232;30388 R003.1254;30856 R003.1233;31761 R003.1265;31827 R003.1238;31842 R003.1266;31890 R003.1239;31920 R003.1257;31974 R003.1240;31985 R003.1258;32023 R003.1241"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05918 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-817487) 67108864, degreeTerms% "05918 1;05920 -1;21967 -1;22407 -1;24302 -1;24383 -1;26030 -1;26230 -1;26786 -1;26930 -1;26038 -1;26247 -1;26795 -1;26939 -1;30334 -1;30377 -1;30787 -1;30839 -1;31641 -1;31682 -1;31693 -1;31722 -1;31755 -1;31821 -1;31839 -1;31884 -1;31761 -1;31827 -1;31842 -1;31890 -1;31920 -1;31974 -1;31985 -1;32023 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05920 R003.1267;21967 R003.1259;22407 R003.1218;24302 R003.1260;24383 R003.1219;26030 R004.1280;26230 R003.1220;26786 R003.1248;26930 R003.1221;26038 R003.1261;26247 R003.1222;26795 R003.1262;26939 R003.1223;30334 R003.1249;30377 R003.1224;30787 R003.1250;30839 R003.1225;31641 R003.1263;31682 R003.1234;31693 R003.1264;31722 R003.1235;31755 R003.1255;31821 R003.1236;31839 R003.1256;31884 R003.1237;31761 R003.1265;31827 R003.1238;31842 R003.1266;31890 R003.1239;31920 R003.1257;31974 R003.1240;31985 R003.1258;32023 R003.1241"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05918 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1287599) 67108864, degreeTerms% "05918 1;05919 -1;21980 -1;24314 -1;22426 -1;24403 -1;26049 -1;26820 -1;26262 -1;26964 -1;26053 -1;26825 -1;26268 -1;26969 -1;30350 -1;30811 -1;30388 -1;30856 -1;31641 -1;31682 -1;31693 -1;31722 -1;31755 -1;31821 -1;31839 -1;31884 -1;31761 -1;31827 -1;31842 -1;31890 -1;31920 -1;31974 -1;31985 -1;32023 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05919 R003.1267;21980 R003.1274;24314 R003.1226;22426 R003.1270;24403 R003.1227;26049 R003.1251;26820 R003.1228;26262 R003.1252;26964 R003.1229;26053 R003.1273;26825 R003.1230;26268 R003.1271;26969 R003.1231;30350 R003.1253;30811 R003.1232;30388 R003.1254;30856 R003.1233;31641 R003.1263;31682 R003.1234;31693 R003.1264;31722 R003.1235;31755 R003.1255;31821 R003.1236;31839 R003.1256;31884 R003.1237;31761 R003.1265;31827 R003.1238;31842 R003.1266;31890 R003.1239;31920 R003.1257;31974 R003.1240;31985 R003.1258;32023 R003.1241"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00703 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-17887) 2097152, degreeTerms% "00703 1;00705 -1;02342 -1;03408 -1;03299 -1;03660 -1;03460 -1;03745 -1;03677 -1;03774 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00705 P003.1055;02342 P003.1012;03299 P000.0174;03408 P003.1013;03660 P000.0272;03460 P003.1014;03677 P003.1015;03745 P003.1016;03774 P003.1017"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-17887) 2097152, degreeTerms% "00703 1;00705 -1;02342 -1;03408 -1;03299 -1;03660 -1;03460 -1;03745 -1;03677 -1;03774 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00703 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-5945801) 67108864, degreeTerms% "00703 1;00712 -1;02302 -1;03299 -2;03660 -1;03362 -1;03677 -2;03774 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00712 P001.0480;02302 P003.1018;03299 P000.0174;03299 P003.1019;03660 P000.0272;03362 P003.1020;03677 P003.1015;03677 P003.1021;03774 P003.1017"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00703 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1136833) 16777216, degreeTerms% "00703 1;00704 -1;02410 -1;03460 -2;03745 -1;03362 -1;03677 -2;03774 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00704 P001.0480;02410 P003.1056;03362 P003.1020;03460 P003.1014;03677 P003.1015;03460 P003.1023;03677 P003.1021;03745 P003.1016;03774 P003.1017"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02330 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-671855) 33554432, degreeTerms% "02330 1;02333 -1;05929 -1;06887 -1;08939 -1;09385 -1;08993 -1;09430 -1;12159 -1;12253 -1;13093 -1;13271 -1;13877 -1;14153 -1;13930 -1;14206 -1;14364 -1;14456 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02333 P003.1018;05929 P003.1049;06887 P003.1026;08939 P003.1041;09385 P003.1027;08993 P003.1050;09430 P003.1030;12159 P003.1043;12253 P003.1031;13093 P003.1051;13271 P003.1034;13877 P003.1045;14153 P003.1035;13930 P003.1052;14206 P003.1038;14364 P003.1047;14456 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02330 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-890883) 67108864, degreeTerms% "02330 1;02342 -1;04661 -1;06887 -1;06840 -1;09385 -1;06906 -1;09430 -1;09391 -1;12253 -1;12489 -1;13271 -1;13223 -1;14153 -1;13283 -1;14206 -1;14159 -1;14456 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02342 P003.1018;04661 P003.1024;06840 P003.1025;06887 P003.1026;09385 P003.1027;06906 P003.1028;09391 P003.1029;09430 P003.1030;12253 P003.1031;12489 P003.1032;13223 P003.1033;13271 P003.1034;14153 P003.1035;13283 P003.1036;14159 P003.1037;14206 P003.1038;14456 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02330 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-109889) 33554432, degreeTerms% "02330 1;02337 -1;05892 -1;08939 -1;06840 -1;09385 -1;08945 -1;12159 -1;09391 -1;12253 -1;13037 -1;13877 -1;13223 -1;14153 -1;13883 -1;14364 -1;14159 -1;14456 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02337 P003.1018;05892 P003.1060;06840 P003.1025;08939 P003.1041;09385 P003.1027;08945 P003.1042;09391 P003.1029;12159 P003.1043;12253 P003.1031;13037 P003.1044;13223 P003.1033;13877 P003.1045;14153 P003.1035;13883 P003.1046;14159 P003.1037;14364 P003.1047;14456 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02330 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-42629) 33554432, degreeTerms% "02330 1;02332 -1;05944 -1;08993 -1;06906 -1;09430 -1;08945 -1;12159 -1;09391 -1;12253 -1;13100 -1;13930 -1;13283 -1;14206 -1;13883 -1;14364 -1;14159 -1;14456 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02332 P003.1018;05944 P003.1059;06906 P003.1028;08945 P003.1042;09391 P003.1029;08993 P003.1050;09430 P003.1030;12159 P003.1043;12253 P003.1031;13100 P003.1054;13283 P003.1036;13883 P003.1046;14159 P003.1037;13930 P003.1052;14206 P003.1038;14364 P003.1047;14456 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02330 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-76463) 33554432, degreeTerms% "02330 1;02331 -1;11997 -1;13093 -1;12489 -1;13271 -1;13037 -1;13877 -1;13223 -1;14153 -1;13100 -1;13930 -1;13283 -1;14206 -1;13883 -1;14364 -1;14159 -1;14456 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02331 P003.1018;11997 P003.1053;12489 P003.1032;13037 P003.1044;13223 P003.1033;13093 P003.1051;13271 P003.1034;13877 P003.1045;14153 P003.1035;13100 P003.1054;13283 P003.1036;13883 P003.1046;14159 P003.1037;13930 P003.1052;14206 P003.1038;14364 P003.1047;14456 P003.1039"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05925 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (27333) 67108864, degreeTerms% "05925 1;05929 -1;16494 -1;17263 -1;18571 -1;19363 -1;18580 -1;19370 -1;22624 -1;23189 -1;22410 -1;24385 -2;26231 -1;26932 -2;26250 -1;26942 -2;30378 -1;30841 -2;24304 -1;26788 -1;26798 -1;30789 -1;31683 -1;31723 -1;31822 -1;31885 -1;31829 -1;31891 -1;31975 -1;32024 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05929 R003.1209;16494 R003.1210;17263 R003.1211;18571 R003.1212;19363 R003.1213;18580 R003.1214;19370 R003.1215;22624 R003.1216;23189 R003.1217;22410 R003.1218;24385 R003.1219;26231 R003.1220;26932 R003.1221;26250 R003.1222;26942 R003.1223;30378 R003.1224;30841 R003.1225;24304 R003.1226;24385 R003.1227;26788 R003.1228;26932 R003.1229;26798 R003.1230;26942 R003.1231;30789 R003.1232;30841 R003.1233;31683 R003.1234;31723 R003.1235;31822 R003.1236;31885 R003.1237;31829 R003.1238;31891 R003.1239;31975 R003.1240;32024 R003.1241"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05925 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (27333) 67108864, degreeTerms% "05925 1;05929 -1;16494 -1;17263 -1;18571 -1;19363 -1;18580 -1;19370 -1;22624 -1;23189 -1;24304 -1;24385 -2;26788 -1;26932 -2;26798 -1;26942 -2;30789 -1;30841 -2;22410 -1;26231 -1;26250 -1;30378 -1;31683 -1;31723 -1;31822 -1;31885 -1;31829 -1;31891 -1;31975 -1;32024 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05929 R003.1209;16494 R003.1210;17263 R003.1211;18571 R003.1212;19363 R003.1213;18580 R003.1214;19370 R003.1215;22624 R003.1216;23189 R003.1217;22410 R003.1218;24385 R003.1219;26231 R003.1220;26932 R003.1221;26250 R003.1222;26942 R003.1223;30378 R003.1224;30841 R003.1225;24304 R003.1226;24385 R003.1227;26788 R003.1228;26932 R003.1229;26798 R003.1230;26942 R003.1231;30789 R003.1232;30841 R003.1233;31683 R003.1234;31723 R003.1235;31822 R003.1236;31885 R003.1237;31829 R003.1238;31891 R003.1239;31975 R003.1240;32024 R003.1241"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05925 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (116919) 33554432, degreeTerms% "05925 1;05928 -1;18375 -1;18571 -2;19363 -1;22508 -1;22624 -2;23189 -1;26031 -2;26231 -2;26788 -2;26932 -2;30335 -2;30378 -2;30789 -2;30841 -2;31756 -1;31822 -2;31885 -1;31921 -1;31975 -2;32024 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05928 R003.1209;18375 R004.1282;18571 R003.1212;18571 R003.1244;19363 R003.1213;22508 R003.1245;22624 R003.1216;22624 R003.1246;23189 R003.1217;26031 R004.1280;26231 R003.1220;26788 R003.1248;26932 R003.1221;30335 R003.1249;30378 R003.1224;30789 R003.1250;30841 R003.1225;26031 R004.1283;26788 R003.1228;26231 R003.1252;26932 R003.1229;30335 R003.1253;30789 R003.1232;30378 R003.1254;30841 R003.1233;31756 R003.1255;31822 R003.1236;31822 R003.1256;31885 R003.1237;31921 R003.1257;31975 R003.1240;31975 R003.1258;32024 R003.1241"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05925 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (57201) 33554432, degreeTerms% "05925 1;05927 -1;18382 -1;18580 -2;19370 -1;22508 -1;22624 -2;23189 -1;26041 -2;26250 -2;26798 -2;26942 -2;30335 -2;30378 -2;30789 -2;30841 -2;31762 -1;31829 -2;31891 -1;31921 -1;31975 -2;32024 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05927 R003.1209;18382 R003.1272;18580 R003.1214;18580 R003.1269;19370 R003.1215;22508 R003.1245;22624 R003.1216;22624 R003.1246;23189 R003.1217;26041 R003.1261;26250 R003.1222;26798 R003.1262;26942 R003.1223;30335 R003.1249;30378 R003.1224;30789 R003.1250;30841 R003.1225;26041 R003.1273;26798 R003.1230;26250 R003.1271;26942 R003.1231;30335 R003.1253;30789 R003.1232;30378 R003.1254;30841 R003.1233;31762 R003.1265;31829 R003.1238;31829 R003.1266;31891 R003.1239;31921 R003.1257;31975 R003.1240;31975 R003.1258;32024 R003.1241"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05925 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (338093) 67108864, degreeTerms% "05925 1;05926 -1;21970 -1;22410 -1;24304 -1;24385 -1;26031 -1;26231 -1;26788 -1;26932 -1;26041 -1;26250 -1;26798 -1;26942 -1;30335 -1;30378 -1;30789 -1;30841 -1;31642 -1;31683 -2;31723 -1;31756 -1;31822 -2;31885 -1;31762 -1;31829 -2;31891 -1;31921 -1;31975 -2;32024 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05926 R003.1209;21970 R003.1259;22410 R003.1218;24304 R003.1260;24385 R003.1219;26031 R004.1280;26231 R003.1220;26788 R003.1248;26932 R003.1221;26041 R003.1261;26250 R003.1222;26798 R003.1262;26942 R003.1223;30335 R003.1249;30378 R003.1224;30789 R003.1250;30841 R003.1225;31642 R003.1263;31683 R003.1234;31683 R003.1264;31723 R003.1235;31756 R003.1255;31822 R003.1236;31822 R003.1256;31885 R003.1237;31762 R003.1265;31829 R003.1238;31829 R003.1266;31891 R003.1239;31921 R003.1257;31975 R003.1240;31975 R003.1258;32024 R003.1241"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05925 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (338093) 67108864, degreeTerms% "05925 1;05926 -1;21970 -1;24304 -1;22410 -1;24385 -1;26031 -1;26788 -1;26231 -1;26932 -1;26041 -1;26798 -1;26250 -1;26942 -1;30335 -1;30789 -1;30378 -1;30841 -1;31642 -1;31683 -2;31723 -1;31756 -1;31822 -2;31885 -1;31762 -1;31829 -2;31891 -1;31921 -1;31975 -2;32024 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05926 R003.1209;21970 R003.1259;22410 R003.1218;24304 R003.1260;24385 R003.1219;26031 R004.1280;26231 R003.1220;26788 R003.1248;26932 R003.1221;26041 R003.1261;26250 R003.1222;26798 R003.1262;26942 R003.1223;30335 R003.1249;30378 R003.1224;30789 R003.1250;30841 R003.1225;31642 R003.1263;31683 R003.1234;31683 R003.1264;31723 R003.1235;31756 R003.1255;31822 R003.1236;31822 R003.1256;31885 R003.1237;31762 R003.1265;31829 R003.1238;31829 R003.1266;31891 R003.1239;31921 R003.1257;31975 R003.1240;31975 R003.1258;32024 R003.1241"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00723 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-472515) 67108864, degreeTerms% "00723 1;00724 -1;02358 -1;03421 -1;03332 -1;03699 -2;03419 -1;03698 -1;03786 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00724 R004.1284;02358 P003.1012;03332 P000.0174;03419 R004.1285;03698 P000.0272;03421 P003.1014;03699 P003.1015;03699 P003.1064;03786 P003.1017"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00723 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-472515) 67108864, degreeTerms% "00723 1;00724 -1;02358 -1;03421 -1;03419 -1;03699 -2;03332 -1;03698 -1;03786 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00724 R004.1284;02358 P003.1012;03332 P000.0174;03419 R004.1285;03698 P000.0272;03421 P003.1014;03699 P003.1015;03699 P003.1064;03786 P003.1017"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00723 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1378759) 67108864, degreeTerms% "00723 1;00725 -1;02354 -1;03332 -1;03419 -1;03699 -1;03415 -1;03698 -2;03786 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00725 R004.1284;02354 P003.1018;03332 P000.0174;03415 P003.1019;03698 P000.0272;03419 P003.1020;03699 P003.1015;03698 P003.1063;03786 P003.1017"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00723 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1378759) 67108864, degreeTerms% "00723 1;00725 -1;02354 -1;03419 -1;03332 -1;03699 -1;03415 -1;03698 -2;03786 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00725 R004.1284;02354 P003.1018;03332 P000.0174;03415 P003.1019;03698 P000.0272;03419 P003.1020;03699 P003.1015;03698 P003.1063;03786 P003.1017"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02348 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-442381) 67108864, degreeTerms% "02348 1;02350 -1;05933 -1;06894 -1;08986 -1;09423 -1;08960 -1;09399 -1;12171 -1;12259 -1;13097 -1;13278 -1;13923 -1;14199 -1;13891 -1;14167 -1;14370 -1;14462 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02350 P003.1018;05933 P003.1059;06894 P003.1028;08960 P003.1042;09399 P003.1029;08986 P003.1050;09423 P003.1030;12171 P003.1043;12259 P003.1031;13097 P003.1054;13278 P003.1036;13891 P003.1046;14167 P003.1037;13923 P003.1052;14199 P003.1038;14370 P003.1047;14462 P003.1039"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02348 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-462591) 33554432, degreeTerms% "02348 1;02358 -1;04666 -1;06894 -1;06892 -1;09423 -1;06852 -1;09399 -1;09398 -1;12259 -1;12494 -1;13278 -1;13276 -1;14199 -1;13229 -1;14167 -1;14166 -1;14462 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02358 P003.1018;04666 P003.1024;06852 P003.1025;06892 P003.1026;09398 P003.1027;06894 P003.1028;09399 P003.1029;09423 P003.1030;12259 P003.1031;12494 P003.1032;13229 P003.1033;13276 P003.1034;14166 P003.1035;13278 P003.1036;14167 P003.1037;14199 P003.1038;14462 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02348 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-161837) 16777216, degreeTerms% "02348 1;02351 -1;05932 -1;08986 -1;06892 -1;09423 -1;08959 -1;12171 -1;09398 -1;12259 -1;13096 -1;13923 -1;13276 -1;14199 -1;13890 -1;14370 -1;14166 -1;14462 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02351 P003.1018;05932 P003.1049;06892 P003.1026;08959 P003.1041;09398 P003.1027;08986 P003.1050;09423 P003.1030;12171 P003.1043;12259 P003.1031;13096 P003.1051;13276 P003.1034;13890 P003.1045;14166 P003.1035;13923 P003.1052;14199 P003.1038;14370 P003.1047;14462 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02348 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-602257) 67108864, degreeTerms% "02348 1;02354 -1;05903 -1;08960 -1;06852 -1;09399 -1;08959 -1;12171 -1;09398 -1;12259 -1;13053 -1;13891 -1;13229 -1;14167 -1;13890 -1;14370 -1;14166 -1;14462 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02354 P003.1018;05903 P003.1040;06852 P003.1025;08959 P003.1041;09398 P003.1027;08960 P003.1042;09399 P003.1029;12171 P003.1043;12259 P003.1031;13053 P003.1044;13229 P003.1033;13890 P003.1045;14166 P003.1035;13891 P003.1046;14167 P003.1037;14370 P003.1047;14462 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02348 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-676775) 67108864, degreeTerms% "02348 1;02349 -1;12003 -1;13097 -1;12494 -1;13278 -1;13096 -1;13923 -1;13276 -1;14199 -1;13053 -1;13891 -1;13229 -1;14167 -1;13890 -1;14370 -1;14166 -1;14462 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02349 P003.1018;12003 P003.1053;12494 P003.1032;13053 P003.1044;13229 P003.1033;13096 P003.1051;13276 P003.1034;13890 P003.1045;14166 P003.1035;13097 P003.1054;13278 P003.1036;13891 P003.1046;14167 P003.1037;13923 P003.1052;14199 P003.1038;14370 P003.1047;14462 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05930 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (65739) 16777216, degreeTerms% "05930 1;05933 -1;16495 -1;17264 -1;18572 -1;19364 -2;18579 -1;22625 -1;23190 -1;22411 -1;24386 -2;26233 -1;26933 -2;26248 -1;26941 -2;30379 -1;30842 -2;24305 -1;26797 -1;26789 -1;30790 -1;31684 -1;31724 -1;31823 -1;31886 -2;31828 -1;31976 -1;32025 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05933 R003.1242;16495 R003.1210;17264 R003.1211;18572 R003.1212;19364 R003.1213;18579 R003.1214;19364 R004.1286;22625 R003.1216;23190 R003.1217;22411 R003.1218;24386 R003.1219;26233 R003.1220;26933 R003.1221;26248 R003.1222;26941 R003.1223;30379 R003.1224;30842 R003.1225;24305 R004.1287;24386 R004.1288;26797 R003.1228;26941 R003.1229;26789 R003.1230;26933 R003.1231;30790 R004.1289;30842 R004.1290;31684 R003.1234;31724 R003.1235;31823 R003.1236;31886 R003.1237;31828 R003.1238;31886 R004.1291;31976 R003.1240;32025 R003.1241"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05930 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (65739) 16777216, degreeTerms% "05930 1;05933 -1;16495 -1;17264 -1;18579 -1;19364 -2;18572 -1;22625 -1;23190 -1;24305 -1;24386 -2;26789 -1;26933 -2;26797 -1;26941 -2;30790 -1;30842 -2;22411 -1;26248 -1;26233 -1;30379 -1;31684 -1;31724 -1;31828 -1;31886 -2;31823 -1;31976 -1;32025 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05933 R003.1242;16495 R003.1210;17264 R003.1211;18572 R003.1212;19364 R003.1213;18579 R003.1214;19364 R004.1286;22625 R003.1216;23190 R003.1217;22411 R003.1218;24386 R003.1219;26233 R003.1220;26933 R003.1221;26248 R003.1222;26941 R003.1223;30379 R003.1224;30842 R003.1225;24305 R004.1287;24386 R004.1288;26797 R003.1228;26941 R003.1229;26789 R003.1230;26933 R003.1231;30790 R004.1289;30842 R004.1290;31684 R003.1234;31724 R003.1235;31823 R003.1236;31886 R003.1237;31828 R003.1238;31886 R004.1291;31976 R003.1240;32025 R003.1241"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05930 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-183531) 67108864, degreeTerms% "05930 1;05932 -1;18378 -1;18572 -1;18579 -1;19364 -1;22509 -1;22625 -2;23190 -1;26035 -1;26233 -1;26789 -1;26933 -1;30336 -2;30379 -2;30790 -2;30842 -2;26039 -1;26797 -1;26248 -1;26941 -1;31757 -1;31823 -1;31828 -1;31886 -1;31922 -1;31976 -2;32025 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05932 R003.1242;18378 R003.1279;18572 R003.1212;18579 R003.1244;19364 R003.1213;22509 R003.1245;22625 R003.1216;22625 R004.1292;23190 R003.1217;26035 R004.1280;26233 R003.1220;26789 R003.1248;26933 R003.1221;30336 R003.1249;30379 R003.1224;30790 R003.1250;30842 R003.1225;26039 R003.1251;26797 R003.1228;26248 R003.1252;26941 R003.1229;30336 R004.1293;30790 R004.1289;30379 R004.1294;30842 R004.1290;31757 R003.1255;31823 R003.1236;31828 R003.1256;31886 R003.1237;31922 R003.1257;31976 R003.1240;31976 R004.1295;32025 R003.1241"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05930 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-183531) 67108864, degreeTerms% "05930 1;05932 -1;18378 -1;18579 -1;18572 -1;19364 -1;22509 -1;22625 -2;23190 -1;26039 -1;26248 -1;26797 -1;26941 -1;30336 -2;30379 -2;30790 -2;30842 -2;26035 -1;26789 -1;26233 -1;26933 -1;31757 -1;31828 -1;31823 -1;31886 -1;31922 -1;31976 -2;32025 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05932 R003.1242;18378 R003.1279;18572 R003.1212;18579 R003.1244;19364 R003.1213;22509 R003.1245;22625 R003.1216;22625 R004.1292;23190 R003.1217;26035 R004.1280;26233 R003.1220;26789 R003.1248;26933 R003.1221;30336 R003.1249;30379 R003.1224;30790 R003.1250;30842 R003.1225;26039 R003.1251;26797 R003.1228;26248 R003.1252;26941 R003.1229;30336 R004.1293;30790 R004.1289;30379 R004.1294;30842 R004.1290;31757 R003.1255;31823 R003.1236;31828 R003.1256;31886 R003.1237;31922 R003.1257;31976 R003.1240;31976 R004.1295;32025 R003.1241"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05930 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-513411) 67108864, degreeTerms% "05930 1;05931 -1;21971 -1;22411 -1;24305 -1;24386 -1;26035 -1;26233 -1;26789 -1;26933 -1;26039 -1;26248 -1;26797 -1;26941 -1;30336 -1;30379 -1;30790 -1;30842 -1;31643 -1;31684 -2;31724 -1;31757 -2;31823 -2;31828 -2;31886 -2;31922 -1;31976 -2;32025 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05931 R003.1242;21971 R003.1259;22411 R003.1218;24305 R003.1260;24386 R003.1219;26035 R004.1280;26233 R003.1220;26789 R003.1248;26933 R003.1221;26039 R003.1261;26248 R003.1222;26797 R003.1262;26941 R003.1223;30336 R003.1249;30379 R003.1224;30790 R003.1250;30842 R003.1225;31643 R003.1263;31684 R003.1234;31684 R004.1296;31724 R003.1235;31757 R003.1255;31823 R003.1236;31828 R003.1256;31886 R003.1237;31757 R004.1297;31828 R003.1238;31823 R003.1266;31886 R004.1291;31922 R003.1257;31976 R003.1240;31976 R004.1295;32025 R003.1241"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05930 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-513411) 67108864, degreeTerms% "05930 1;05931 -1;21971 -1;24305 -1;22411 -1;24386 -1;26039 -1;26797 -1;26248 -1;26941 -1;26035 -1;26789 -1;26233 -1;26933 -1;30336 -1;30790 -1;30379 -1;30842 -1;31643 -1;31684 -2;31724 -1;31757 -2;31823 -2;31828 -2;31886 -2;31922 -1;31976 -2;32025 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05931 R003.1242;21971 R003.1259;22411 R003.1218;24305 R003.1260;24386 R003.1219;26035 R004.1280;26233 R003.1220;26789 R003.1248;26933 R003.1221;26039 R003.1261;26248 R003.1222;26797 R003.1262;26941 R003.1223;30336 R003.1249;30379 R003.1224;30790 R003.1250;30842 R003.1225;31643 R003.1263;31684 R003.1234;31684 R004.1296;31724 R003.1235;31757 R003.1255;31823 R003.1236;31828 R003.1256;31886 R003.1237;31757 R004.1297;31828 R003.1238;31823 R003.1266;31886 R004.1291;31922 R003.1257;31976 R003.1240;31976 R004.1295;32025 R003.1241"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02378 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4602627) 67108864, degreeTerms% "02378 1;02381 -1;05940 -1;06952 -1;09012 -1;09447 -1;09019 -1;09454 -1;12190 -1;12269 -1;13081 -1;13310 -1;13955 -1;14231 -1;13962 -1;14238 -1;14386 -1;14478 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02381 P003.1018;05940 P003.1072;06952 P003.1026;09012 P003.1041;09447 P003.1027;09019 P003.1050;09454 P003.1030;12190 P003.1043;12269 P003.1031;13081 P003.1061;13310 P003.1034;13955 P003.1045;14231 P003.1035;13962 P003.1052;14238 P003.1038;14386 P003.1047;14478 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02378 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-113547) 8388608, degreeTerms% "02378 1;02386 -1;04682 -1;06952 -1;06951 -1;09447 -1;06963 -1;09454 -1;09452 -1;12269 -1;12468 -1;13310 -1;13309 -1;14231 -1;13315 -1;14238 -1;14236 -1;14478 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02386 P003.1018;04682 P003.1024;06951 P003.1025;06952 P003.1026;09447 P003.1027;06963 P003.1028;09452 P003.1029;09454 P003.1030;12269 P003.1031;12468 P003.1032;13309 P003.1033;13310 P003.1034;14231 P003.1035;13315 P003.1036;14236 P003.1037;14238 P003.1038;14478 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02378 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1888833) 33554432, degreeTerms% "02378 1;02382 -1;05938 -1;09012 -1;06951 -1;09447 -1;09017 -1;12190 -1;09452 -1;12269 -1;13078 -1;13955 -1;13309 -1;14231 -1;13960 -1;14386 -1;14236 -1;14478 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02382 P003.1018;05938 P003.1060;06951 P003.1025;09012 P003.1041;09447 P003.1027;09017 P003.1042;09452 P003.1029;12190 P003.1043;12269 P003.1031;13078 P003.1044;13309 P003.1033;13955 P003.1045;14231 P003.1035;13960 P003.1046;14236 P003.1037;14386 P003.1047;14478 P003.1039"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02378 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-415747) 33554432, degreeTerms% "02378 1;02380 -1;05961 -1;09019 -1;06963 -1;09454 -1;09017 -1;12190 -1;09452 -1;12269 -1;13123 -1;13962 -1;13315 -1;14238 -1;13960 -1;14386 -1;14236 -1;14478 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02380 P003.1018;05961 P003.1059;06963 P003.1028;09017 P003.1042;09452 P003.1029;09019 P003.1050;09454 P003.1030;12190 P003.1043;12269 P003.1031;13123 P003.1054;13315 P003.1036;13960 P003.1046;14236 P003.1037;13962 P003.1052;14238 P003.1038;14386 P003.1047;14478 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02378 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-240031) 33554432, degreeTerms% "02378 1;02379 -1;11962 -1;13081 -1;12468 -1;13310 -1;13078 -1;13955 -1;13309 -1;14231 -1;13123 -1;13962 -1;13315 -1;14238 -1;13960 -1;14386 -1;14236 -1;14478 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02379 P003.1018;11962 P003.1053;12468 P003.1032;13078 P003.1044;13309 P003.1033;13081 P003.1061;13310 P003.1034;13955 P003.1045;14231 P003.1035;13123 P003.1054;13315 P003.1036;13960 P003.1046;14236 P003.1037;13962 P003.1052;14238 P003.1038;14386 P003.1047;14478 P003.1039"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05934 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-398861) 33554432, degreeTerms% "05934 1;05940 -1;16496 -1;17266 -1;18573 -1;19365 -1;18581 -1;19372 -1;22626 -1;23191 -1;22408 -1;24387 -1;26232 -1;26934 -1;26249 -1;26943 -1;30380 -1;30843 -1;24310 -1;24392 -1;26805 -1;26949 -1;26806 -1;26950 -1;30798 -1;30847 -1;31685 -1;31725 -1;31824 -1;31887 -1;31830 -1;31892 -1;31977 -1;32026 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05940 R003.1267;16496 R003.1210;17266 R003.1211;18573 R003.1212;19365 R003.1213;18581 R003.1214;19372 R003.1215;22626 R003.1216;23191 R003.1217;22408 R003.1218;24387 R003.1219;26232 R003.1220;26934 R003.1221;26249 R003.1222;26943 R003.1223;30380 R003.1224;30843 R003.1225;24310 R003.1226;24392 R003.1227;26805 R003.1228;26949 R003.1229;26806 R003.1230;26950 R003.1231;30798 R003.1232;30847 R003.1233;31685 R003.1234;31725 R003.1235;31824 R003.1236;31887 R003.1237;31830 R003.1238;31892 R003.1239;31977 R003.1240;32026 R003.1241"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05934 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1585245) 67108864, degreeTerms% "05934 1;05939 -1;16500 -1;17266 -1;18592 -1;19365 -1;18593 -1;19372 -1;22637 -1;23191 -1;24303 -1;24387 -1;26790 -1;26934 -1;26799 -1;26943 -1;30791 -1;30843 -1;22422 -1;24392 -1;26255 -1;26949 -1;26257 -1;26950 -1;30383 -1;30847 -1;31688 -1;31725 -1;31833 -1;31887 -1;31834 -1;31892 -1;31980 -1;32026 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05939 R003.1267;16500 R003.1268;17266 R003.1211;18592 R003.1244;19365 R003.1213;18593 R003.1269;19372 R003.1215;22637 R003.1246;23191 R003.1217;24303 R003.1260;24387 R003.1219;26790 R003.1248;26934 R003.1221;26799 R003.1262;26943 R003.1223;30791 R003.1250;30843 R003.1225;22422 R003.1270;24392 R003.1227;26255 R003.1252;26949 R003.1229;26257 R003.1271;26950 R003.1231;30383 R003.1254;30847 R003.1233;31688 R003.1264;31725 R003.1235;31833 R003.1256;31887 R003.1237;31834 R003.1266;31892 R003.1239;31980 R003.1258;32026 R003.1241"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05934 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-7131) 8388608, degreeTerms% "05934 1;05938 -1;18379 -1;18573 -1;18592 -1;19365 -1;22510 -1;22626 -1;22637 -1;23191 -1;26034 -1;26232 -1;26790 -1;26934 -1;30337 -1;30380 -1;30791 -1;30843 -1;26044 -1;26805 -1;26255 -1;26949 -1;30343 -1;30798 -1;30383 -1;30847 -1;31758 -1;31824 -1;31833 -1;31887 -1;31923 -1;31977 -1;31980 -1;32026 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05938 R003.1267;18379 R003.1279;18573 R003.1212;18592 R003.1244;19365 R003.1213;22510 R003.1245;22626 R003.1216;22637 R003.1246;23191 R003.1217;26034 R004.1280;26232 R003.1220;26790 R003.1248;26934 R003.1221;30337 R003.1249;30380 R003.1224;30791 R003.1250;30843 R003.1225;26044 R003.1251;26805 R003.1228;26255 R003.1252;26949 R003.1229;30343 R003.1253;30798 R003.1232;30383 R003.1254;30847 R003.1233;31758 R003.1255;31824 R003.1236;31833 R003.1256;31887 R003.1237;31923 R003.1257;31977 R003.1240;31980 R003.1258;32026 R003.1241"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05934 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-393863) 67108864, degreeTerms% "05934 1;05937 -1;18383 -1;18581 -1;18593 -1;19372 -1;22510 -1;22626 -1;22637 -1;23191 -1;26040 -1;26249 -1;26799 -1;26943 -1;30337 -1;30380 -1;30791 -1;30843 -1;26046 -1;26806 -1;26257 -1;26950 -1;30343 -1;30798 -1;30383 -1;30847 -1;31763 -1;31830 -1;31834 -1;31892 -1;31923 -1;31977 -1;31980 -1;32026 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05937 R003.1267;18383 R003.1272;18581 R003.1214;18593 R003.1269;19372 R003.1215;22510 R003.1245;22626 R003.1216;22637 R003.1246;23191 R003.1217;26040 R003.1261;26249 R003.1222;26799 R003.1262;26943 R003.1223;30337 R003.1249;30380 R003.1224;30791 R003.1250;30843 R003.1225;26046 R003.1273;26806 R003.1230;26257 R003.1271;26950 R003.1231;30343 R003.1253;30798 R003.1232;30383 R003.1254;30847 R003.1233;31763 R003.1265;31830 R003.1238;31834 R003.1266;31892 R003.1239;31923 R003.1257;31977 R003.1240;31980 R003.1258;32026 R003.1241"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05934 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (42269) 16777216, degreeTerms% "05934 1;05936 -1;21968 -1;22408 -1;24303 -1;24387 -1;26034 -1;26232 -1;26790 -1;26934 -1;26040 -1;26249 -1;26799 -1;26943 -1;30337 -1;30380 -1;30791 -1;30843 -1;31644 -1;31685 -1;31688 -1;31725 -1;31758 -1;31824 -1;31833 -1;31887 -1;31763 -1;31830 -1;31834 -1;31892 -1;31923 -1;31977 -1;31980 -1;32026 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05936 R003.1267;21968 R003.1259;22408 R003.1218;24303 R003.1260;24387 R003.1219;26034 R004.1280;26232 R003.1220;26790 R003.1248;26934 R003.1221;26040 R003.1261;26249 R003.1222;26799 R003.1262;26943 R003.1223;30337 R003.1249;30380 R003.1224;30791 R003.1250;30843 R003.1225;31644 R003.1263;31685 R003.1234;31688 R003.1264;31725 R003.1235;31758 R003.1255;31824 R003.1236;31833 R003.1256;31887 R003.1237;31763 R003.1265;31830 R003.1238;31834 R003.1266;31892 R003.1239;31923 R003.1257;31977 R003.1240;31980 R003.1258;32026 R003.1241"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05934 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (207051) 33554432, degreeTerms% "05934 1;05935 -1;21976 -1;24310 -1;22422 -1;24392 -1;26044 -1;26805 -1;26255 -1;26949 -1;26046 -1;26806 -1;26257 -1;26950 -1;30343 -1;30798 -1;30383 -1;30847 -1;31644 -1;31685 -1;31688 -1;31725 -1;31758 -1;31824 -1;31833 -1;31887 -1;31763 -1;31830 -1;31834 -1;31892 -1;31923 -1;31977 -1;31980 -1;32026 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05935 R003.1267;21976 R003.1274;24310 R003.1226;22422 R003.1270;24392 R003.1227;26044 R003.1251;26805 R003.1228;26255 R003.1252;26949 R003.1229;26046 R003.1273;26806 R003.1230;26257 R003.1271;26950 R003.1231;30343 R003.1253;30798 R003.1232;30383 R003.1254;30847 R003.1233;31644 R003.1263;31685 R003.1234;31688 R003.1264;31725 R003.1235;31758 R003.1255;31824 R003.1236;31833 R003.1256;31887 R003.1237;31763 R003.1265;31830 R003.1238;31834 R003.1266;31892 R003.1239;31923 R003.1257;31977 R003.1240;31980 R003.1258;32026 R003.1241"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00698 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2024929) 67108864, degreeTerms% "00698 1;00701 -1;02341 -1;03462 -1;03298 -1;03678 -1;03405 -1;03743 -1;03658 -1;03772 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00701 P001.0480;02341 P003.1022;03298 P003.1019;03405 P003.1013;03658 P000.0281;03462 P003.1023;03678 P003.1021;03743 P003.1016;03772 P003.1070"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00698 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-61751) 8388608, degreeTerms% "00698 1;00699 -1;02417 -1;03462 -1;03365 -1;03678 -1;03455 -1;03743 -1;03673 -1;03772 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00699 P001.0480;02417 P003.1056;03365 P003.1020;03455 P003.1014;03673 P003.1015;03462 P003.1023;03678 P003.1021;03743 P003.1016;03772 P003.1070"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00698 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1614055) 67108864, degreeTerms% "00698 1;00710 -1;02300 -1;03298 -1;03365 -1;03678 -1;03294 -1;03658 -1;03673 -1;03772 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00710 P001.0480;02300 P003.1018;03294 P000.0174;03298 P003.1019;03658 P000.0281;03365 P003.1020;03673 P003.1015;03678 P003.1021;03772 P003.1070"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00698 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-610675) 33554432, degreeTerms% "00698 1;00704 -1;02332 -1;03405 -1;03455 -1;03743 -1;03294 -1;03658 -1;03673 -1;03772 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00704 P001.0480;02332 P003.1012;03294 P000.0174;03405 P003.1013;03658 P000.0281;03455 P003.1014;03673 P003.1015;03743 P003.1016;03772 P003.1070"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02407 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (404869) 67108864, degreeTerms% "02407 1;02409 -1;05947 -1;06991 -1;09038 -1;09465 -1;09066 -1;09485 -1;12207 -1;12279 -1;13104 -1;13380 -1;14034 -1;14310 -1;14048 -1;14324 -1;14396 -1;14488 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02409 P003.1018;05947 R001.0379;06991 P003.1028;09038 P003.1042;09465 P003.1029;09066 P003.1050;09485 P003.1030;12207 P003.1043;12279 P003.1031;13104 P003.1071;13380 P003.1036;14034 P003.1046;14310 P003.1037;14048 P003.1052;14324 P003.1038;14396 P003.1047;14488 P003.1039"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02407 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (50091) 33554432, degreeTerms% "02407 1;02417 -1;04691 -1;06991 -1;06976 -1;09465 -1;06989 -1;09485 -1;09464 -1;12279 -1;12513 -1;13380 -1;13372 -1;14310 -1;13378 -1;14324 -1;14309 -1;14488 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02417 P003.1018;04691 P003.1024;06976 P003.1025;06989 P003.1026;09464 P003.1027;06991 P003.1028;09465 P003.1029;09485 P003.1030;12279 P003.1031;12513 P003.1032;13372 P003.1033;13378 P003.1034;14309 P003.1035;13380 P003.1036;14310 P003.1037;14324 P003.1038;14488 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02407 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (62493) 16777216, degreeTerms% "02407 1;02413 -1;05915 -1;09038 -1;06976 -1;09465 -1;09037 -1;12207 -1;09464 -1;12279 -1;13064 -1;14034 -1;13372 -1;14310 -1;14033 -1;14396 -1;14309 -1;14488 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02413 P003.1018;05915 P003.1060;06976 P003.1025;09037 P003.1041;09464 P003.1027;09038 P003.1042;09465 P003.1029;12207 P003.1043;12279 P003.1031;13064 P003.1044;13372 P003.1033;14033 P003.1045;14309 P003.1035;14034 P003.1046;14310 P003.1037;14396 P003.1047;14488 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02407 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2339027) 67108864, degreeTerms% "02407 1;02410 -1;05944 -1;09066 -1;06989 -1;09485 -1;09037 -1;12207 -1;09464 -1;12279 -1;13100 -1;14048 -1;13378 -1;14324 -1;14033 -1;14396 -1;14309 -1;14488 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02410 P003.1018;05944 P003.1072;06989 P003.1026;09037 P003.1041;09464 P003.1027;09066 P003.1050;09485 P003.1030;12207 P003.1043;12279 P003.1031;13100 P003.1061;13378 P003.1034;14033 P003.1045;14309 P003.1035;14048 P003.1052;14324 P003.1038;14396 P003.1047;14488 P003.1039"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02407 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3877) 8388608, degreeTerms% "02407 1;02408 -1;12015 -1;13104 -1;12513 -1;13380 -1;13064 -1;14034 -1;13372 -1;14310 -1;13100 -1;14048 -1;13378 -1;14324 -1;14033 -1;14396 -1;14309 -1;14488 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02408 P003.1018;12015 P003.1053;12513 P003.1032;13064 P003.1044;13372 P003.1033;13100 P003.1061;13378 P003.1034;14033 P003.1045;14309 P003.1035;13104 P003.1071;13380 P003.1036;14034 P003.1046;14310 P003.1037;14048 P003.1052;14324 P003.1038;14396 P003.1047;14488 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02327 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-68495) 33554432, degreeTerms% "02327 1;02341 -1;04660 -1;06908 -1;06839 -1;09392 -1;06885 -1;09429 -1;09384 -1;12252 -1;12488 -1;13285 -1;13222 -1;14160 -1;13269 -1;14205 -1;14152 -1;14455 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02341 P003.1018;04660 P003.1024;06839 P003.1025;06885 P003.1026;09384 R003.1277;06908 P003.1028;09392 P003.1029;09429 P003.1030;12252 R003.1278;12488 P003.1032;13222 P003.1033;13269 P003.1034;14152 P003.1035;13285 P003.1036;14160 P003.1037;14205 P003.1038;14455 P003.1039"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02327 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (91199) 67108864, degreeTerms% "02327 1;02329 -1;05946 -1;06908 -1;08946 -1;09392 -1;08992 -1;09429 -1;12158 -1;12252 -1;13102 -1;13285 -1;13884 -1;14160 -1;13929 -1;14205 -1;14363 -1;14455 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02329 P003.1018;05946 P003.1059;06908 P003.1028;08946 P003.1042;09392 P003.1029;08992 P003.1050;09429 P003.1030;12158 P003.1043;12252 R003.1278;13102 P003.1054;13285 P003.1036;13884 P003.1046;14160 P003.1037;13929 P003.1052;14205 P003.1038;14363 P003.1047;14455 P003.1039"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06576
end
end

/- ENReplay.Batches.Degree.B0103 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06592

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02327 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (7847) 33554432, degreeTerms% "02327 1;02336 -1;05891 -1;06839 -1;08946 -1;09392 -1;08938 -1;09384 -1;12158 -1;12252 -1;13036 -1;13222 -1;13884 -1;14160 -1;13876 -1;14152 -1;14363 -1;14455 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02336 P003.1018;05891 P003.1060;06839 P003.1025;08938 P003.1041;09384 R003.1277;08946 P003.1042;09392 P003.1029;12158 P003.1043;12252 R003.1278;13036 P003.1044;13222 P003.1033;13876 P003.1045;14152 P003.1035;13884 P003.1046;14160 P003.1037;14363 P003.1047;14455 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02327 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-339225) 33554432, degreeTerms% "02327 1;02332 -1;05927 -1;06885 -1;08992 -1;09429 -1;08938 -1;09384 -1;12158 -1;12252 -1;13091 -1;13269 -1;13929 -1;14205 -1;13876 -1;14152 -1;14363 -1;14455 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02332 P003.1018;05927 P003.1049;06885 P003.1026;08938 P003.1041;09384 R003.1277;08992 P003.1050;09429 P003.1030;12158 P003.1043;12252 R003.1278;13091 P003.1061;13269 P003.1034;13876 P003.1045;14152 P003.1035;13929 P003.1052;14205 P003.1038;14363 P003.1047;14455 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02327 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-659091) 67108864, degreeTerms% "02327 1;02328 -1;11996 -1;12488 -1;13102 -1;13285 -1;13036 -1;13222 -1;13884 -1;14160 -1;13091 -1;13269 -1;13929 -1;14205 -1;13876 -1;14152 -1;14363 -1;14455 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02328 P003.1018;11996 P003.1053;12488 P003.1032;13036 P003.1044;13222 P003.1033;13091 P003.1061;13269 P003.1034;13876 P003.1045;14152 P003.1035;13102 P003.1054;13285 P003.1036;13884 P003.1046;14160 P003.1037;13929 P003.1052;14205 P003.1038;14363 P003.1047;14455 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05941 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (104797) 33554432, degreeTerms% "05941 1;05947 -1;16497 -1;17267 -1;18574 -1;19366 -1;18582 -1;19373 -1;22627 -1;23192 -1;22412 -1;24389 -1;26235 -1;26937 -1;26252 -1;26946 -1;30381 -1;30844 -1;24321 -1;24405 -1;26823 -1;26967 -1;26828 -1;26972 -1;30815 -1;30860 -1;31686 -1;31726 -1;31825 -1;31888 -1;31831 -1;31893 -1;31978 -1;32027 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05947 R003.1267;16497 R003.1210;17267 R003.1211;18574 R003.1212;19366 R003.1213;18582 R003.1214;19373 R003.1215;22627 R003.1216;23192 R003.1217;22412 R003.1218;24389 R003.1219;26235 R003.1220;26937 R003.1221;26252 R003.1222;26946 R003.1223;30381 R003.1224;30844 R003.1225;24321 R003.1226;24405 R003.1227;26823 R003.1228;26967 R003.1229;26828 R003.1230;26972 R003.1231;30815 R003.1232;30860 R003.1233;31686 R003.1234;31726 R003.1235;31825 R003.1236;31888 R003.1237;31831 R003.1238;31893 R003.1239;31978 R003.1240;32027 R003.1241"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05941 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (267825) 33554432, degreeTerms% "05941 1;05946 -1;16506 -1;17267 -1;18600 -1;19366 -1;18604 -1;19373 -1;22644 -1;23192 -1;24307 -1;24389 -1;26793 -1;26937 -1;26802 -1;26946 -1;30795 -1;30844 -1;22433 -1;24405 -1;26265 -1;26967 -1;26274 -1;26972 -1;30392 -1;30860 -1;31694 -1;31726 -1;31840 -1;31888 -1;31843 -1;31893 -1;31986 -1;32027 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05946 R003.1267;16506 R003.1268;17267 R003.1211;18600 R003.1244;19366 R003.1213;18604 R003.1269;19373 R003.1215;22644 R003.1246;23192 R003.1217;24307 R003.1260;24389 R003.1219;26793 R003.1248;26937 R003.1221;26802 R003.1262;26946 R003.1223;30795 R003.1250;30844 R003.1225;22433 R003.1270;24405 R003.1227;26265 R003.1252;26967 R003.1229;26274 R003.1271;26972 R003.1231;30392 R003.1254;30860 R003.1233;31694 R003.1264;31726 R003.1235;31840 R003.1256;31888 R003.1237;31843 R003.1266;31893 R003.1239;31986 R003.1258;32027 R003.1241"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05941 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-59299) 33554432, degreeTerms% "05941 1;05945 -1;18376 -1;18574 -1;18600 -1;19366 -1;22511 -1;22627 -1;22644 -1;23192 -1;26033 -1;26235 -1;26793 -1;26937 -1;30341 -1;30381 -1;30795 -1;30844 -1;26050 -1;26823 -1;26265 -1;26967 -1;30354 -1;30815 -1;30392 -1;30860 -1;31759 -1;31825 -1;31840 -1;31888 -1;31924 -1;31978 -1;31986 -1;32027 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05945 R003.1267;18376 R004.1282;18574 R003.1212;18600 R003.1244;19366 R003.1213;22511 R003.1245;22627 R003.1216;22644 R003.1246;23192 R003.1217;26033 R004.1280;26235 R003.1220;26793 R003.1248;26937 R003.1221;30341 R003.1249;30381 R003.1224;30795 R003.1250;30844 R003.1225;26050 R004.1283;26823 R003.1228;26265 R003.1252;26967 R003.1229;30354 R003.1253;30815 R003.1232;30392 R003.1254;30860 R003.1233;31759 R003.1255;31825 R003.1236;31840 R003.1256;31888 R003.1237;31924 R003.1257;31978 R003.1240;31986 R003.1258;32027 R003.1241"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05941 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-770493) 67108864, degreeTerms% "05941 1;05944 -1;18382 -1;18582 -1;18604 -1;19373 -1;22511 -1;22627 -1;22644 -1;23192 -1;26041 -1;26252 -1;26802 -1;26946 -1;30341 -1;30381 -1;30795 -1;30844 -1;26058 -1;26828 -1;26274 -1;26972 -1;30354 -1;30815 -1;30392 -1;30860 -1;31764 -1;31831 -1;31843 -1;31893 -1;31924 -1;31978 -1;31986 -1;32027 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05944 R003.1267;18382 R004.1298;18582 R003.1214;18604 R003.1269;19373 R003.1215;22511 R003.1245;22627 R003.1216;22644 R003.1246;23192 R003.1217;26041 R004.1281;26252 R003.1222;26802 R003.1262;26946 R003.1223;30341 R003.1249;30381 R003.1224;30795 R003.1250;30844 R003.1225;26058 R003.1273;26828 R003.1230;26274 R003.1271;26972 R003.1231;30354 R003.1253;30815 R003.1232;30392 R003.1254;30860 R003.1233;31764 R003.1265;31831 R003.1238;31843 R003.1266;31893 R003.1239;31924 R003.1257;31978 R003.1240;31986 R003.1258;32027 R003.1241"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05941 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1425355) 67108864, degreeTerms% "05941 1;05943 -1;21972 -1;22412 -1;24307 -1;24389 -1;26033 -1;26235 -1;26793 -1;26937 -1;26041 -1;26252 -1;26802 -1;26946 -1;30341 -1;30381 -1;30795 -1;30844 -1;31645 -1;31686 -1;31694 -1;31726 -1;31759 -1;31825 -1;31840 -1;31888 -1;31764 -1;31831 -1;31843 -1;31893 -1;31924 -1;31978 -1;31986 -1;32027 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05943 R003.1267;21972 R003.1259;22412 R003.1218;24307 R003.1260;24389 R003.1219;26033 R004.1280;26235 R003.1220;26793 R003.1248;26937 R003.1221;26041 R004.1281;26252 R003.1222;26802 R003.1262;26946 R003.1223;30341 R003.1249;30381 R003.1224;30795 R003.1250;30844 R003.1225;31645 R003.1263;31686 R003.1234;31694 R003.1264;31726 R003.1235;31759 R003.1255;31825 R003.1236;31840 R003.1256;31888 R003.1237;31764 R003.1265;31831 R003.1238;31843 R003.1266;31893 R003.1239;31924 R003.1257;31978 R003.1240;31986 R003.1258;32027 R003.1241"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05941 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-364559) 67108864, degreeTerms% "05941 1;05942 -1;21987 -1;24321 -1;22433 -1;24405 -1;26050 -1;26823 -1;26265 -1;26967 -1;26058 -1;26828 -1;26274 -1;26972 -1;30354 -1;30815 -1;30392 -1;30860 -1;31645 -1;31686 -1;31694 -1;31726 -1;31759 -1;31825 -1;31840 -1;31888 -1;31764 -1;31831 -1;31843 -1;31893 -1;31924 -1;31978 -1;31986 -1;32027 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05942 R003.1267;21987 R003.1274;24321 R003.1226;22433 R003.1270;24405 R003.1227;26050 R004.1283;26823 R003.1228;26265 R003.1252;26967 R003.1229;26058 R003.1273;26828 R003.1230;26274 R003.1271;26972 R003.1231;30354 R003.1253;30815 R003.1232;30392 R003.1254;30860 R003.1233;31645 R003.1263;31686 R003.1234;31694 R003.1264;31726 R003.1235;31759 R003.1255;31825 R003.1236;31840 R003.1256;31888 R003.1237;31764 R003.1265;31831 R003.1238;31843 R003.1266;31893 R003.1239;31924 R003.1257;31978 R003.1240;31986 R003.1258;32027 R003.1241"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02364 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1258147) 33554432, degreeTerms% "02364 1;02370 -1;04672 -1;06945 -1;06944 -2;09442 -2;09441 -1;12264 -1;12447 -1;13291 -1;13290 -2;14212 -2;14211 -1;14468 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02370 P003.1018;04672 P003.1024;06944 P003.1025;06944 P003.1026;09441 R003.1277;06945 P003.1028;09442 P003.1029;09442 P003.1030;12264 R003.1278;12447 P003.1032;13290 P003.1033;13290 P003.1034;14211 P003.1035;13291 P003.1036;14212 P003.1037;14212 P003.1038;14468 P003.1039"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02364 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1224141) 33554432, degreeTerms% "02364 1;02366 -1;05952 -1;06945 -1;09006 -2;09442 -2;12184 -1;12264 -1;13108 -1;13291 -1;13936 -2;14212 -2;14376 -1;14468 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02366 P003.1018;05952 P003.1059;06945 P003.1028;09006 P003.1042;09442 P003.1029;09006 P003.1050;09442 P003.1030;12184 P003.1043;12264 R003.1278;13108 P003.1054;13291 P003.1036;13936 P003.1046;14212 P003.1037;13936 P003.1052;14212 P003.1038;14376 P003.1047;14468 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02364 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-637119) 67108864, degreeTerms% "02364 1;02367 -1;05951 -1;06944 -1;09006 -1;09442 -1;09005 -1;09441 -1;12184 -1;12264 -1;13107 -1;13290 -1;13936 -1;14212 -1;13935 -1;14211 -1;14376 -1;14468 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02367 P003.1057;05951 P003.1040;06944 P003.1025;09005 P003.1041;09441 R003.1277;09006 P003.1042;09442 P003.1029;12184 P003.1043;12264 R003.1278;13107 P003.1058;13290 P003.1033;13935 P003.1045;14211 P003.1035;13936 P003.1046;14212 P003.1037;14376 P003.1047;14468 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-637119) 67108864, degreeTerms% "02364 1;02367 -1;05951 -1;06944 -1;09006 -1;09442 -1;09005 -1;09441 -1;12184 -1;12264 -1;13107 -1;13290 -1;13936 -1;14212 -1;13935 -1;14211 -1;14376 -1;14468 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02364 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-277601) 67108864, degreeTerms% "02364 1;02365 -1;11945 -1;12447 -1;13108 -1;13291 -1;13107 -2;13290 -2;13936 -2;14212 -2;13935 -1;14211 -1;14376 -1;14468 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02365 P003.1018;11945 P003.1053;12447 P003.1032;13107 P003.1058;13290 P003.1033;13107 P003.1051;13290 P003.1034;13935 P003.1045;14211 P003.1035;13108 P003.1054;13291 P003.1036;13936 P003.1046;14212 P003.1037;13936 P003.1052;14212 P003.1038;14376 P003.1047;14468 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05948 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-198399) 16777216, degreeTerms% "05948 1;05953 -1;16498 -1;17273 -1;18591 -2;19375 -2;22636 -1;23194 -1;22419 -1;24390 -1;26254 -2;26947 -2;30382 -1;30845 -1;24313 -1;24406 -1;26829 -2;26973 -2;30816 -1;30861 -1;31687 -1;31727 -1;31832 -2;31894 -2;31979 -1;32028 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05953 R003.1267;16498 R003.1210;17273 R003.1211;18591 R003.1212;19375 R003.1213;18591 R003.1214;19375 R003.1215;22636 R003.1216;23194 R003.1217;22419 R003.1218;24390 R003.1219;26254 R003.1220;26947 R003.1221;26254 R003.1222;26947 R003.1223;30382 R003.1224;30845 R003.1225;24313 R003.1226;24406 R003.1227;26829 R003.1228;26973 R003.1229;26829 R003.1230;26973 R003.1231;30816 R003.1232;30861 R003.1233;31687 R003.1234;31727 R003.1235;31832 R003.1236;31894 R003.1237;31832 R003.1238;31894 R003.1239;31979 R003.1240;32028 R003.1241"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05948 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-145485) 8388608, degreeTerms% "05948 1;05952 -1;16507 -1;17273 -1;18606 -2;19375 -2;22647 -1;23194 -1;24308 -1;24390 -1;26803 -2;26947 -2;30796 -1;30845 -1;22424 -1;24406 -1;26267 -2;26973 -2;30393 -1;30861 -1;31695 -1;31727 -1;31844 -2;31894 -2;31987 -1;32028 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05952 R003.1267;16507 R003.1268;17273 R003.1211;18606 R003.1244;19375 R003.1213;18606 R003.1269;19375 R003.1215;22647 R003.1246;23194 R003.1217;24308 R003.1260;24390 R003.1219;26803 R003.1248;26947 R003.1221;26803 R003.1262;26947 R003.1223;30796 R003.1250;30845 R003.1225;22424 R003.1270;24406 R003.1227;26267 R003.1252;26973 R003.1229;26267 R003.1271;26973 R003.1231;30393 R003.1254;30861 R003.1233;31695 R003.1264;31727 R003.1235;31844 R003.1256;31894 R003.1237;31844 R003.1266;31894 R003.1239;31987 R003.1258;32028 R003.1241"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows06592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06608

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05948 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (142211) 33554432, degreeTerms% "05948 1;05951 -1;18384 -1;18591 -1;18606 -1;19375 -1;22514 -1;22636 -1;22647 -1;23194 -1;26043 -1;26254 -1;26803 -1;26947 -1;30342 -1;30382 -1;30796 -1;30845 -1;26052 -1;26829 -1;26267 -1;26973 -1;30355 -1;30816 -1;30393 -1;30861 -1;31765 -1;31832 -1;31844 -1;31894 -1;31925 -1;31979 -1;31987 -1;32028 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05951 R003.1275;18384 R003.1243;18591 R003.1212;18606 R003.1244;19375 R003.1213;22514 R003.1245;22636 R003.1216;22647 R003.1246;23194 R003.1217;26043 R003.1247;26254 R003.1220;26803 R003.1248;26947 R003.1221;30342 R003.1249;30382 R003.1224;30796 R003.1250;30845 R003.1225;26052 R003.1251;26829 R003.1228;26267 R003.1252;26973 R003.1229;30355 R003.1253;30816 R003.1232;30393 R003.1254;30861 R003.1233;31765 R003.1255;31832 R003.1236;31844 R003.1256;31894 R003.1237;31925 R003.1257;31979 R003.1240;31987 R003.1258;32028 R003.1241"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (142211) 33554432, degreeTerms% "05948 1;05951 -1;18384 -1;18591 -1;18606 -1;19375 -1;22514 -1;22636 -1;22647 -1;23194 -1;26043 -1;26254 -1;26803 -1;26947 -1;30342 -1;30382 -1;30796 -1;30845 -1;26052 -1;26829 -1;26267 -1;26973 -1;30355 -1;30816 -1;30393 -1;30861 -1;31765 -1;31832 -1;31844 -1;31894 -1;31925 -1;31979 -1;31987 -1;32028 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05948 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1121305) 67108864, degreeTerms% "05948 1;05950 -1;21973 -1;22419 -1;24308 -1;24390 -1;26043 -2;26254 -2;26803 -2;26947 -2;30342 -1;30382 -1;30796 -1;30845 -1;31646 -1;31687 -1;31695 -1;31727 -1;31765 -2;31832 -2;31844 -2;31894 -2;31925 -1;31979 -1;31987 -1;32028 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05950 R003.1267;21973 R003.1259;22419 R003.1218;24308 R003.1260;24390 R003.1219;26043 R003.1247;26254 R003.1220;26803 R003.1248;26947 R003.1221;26043 R003.1261;26254 R003.1222;26803 R003.1262;26947 R003.1223;30342 R003.1249;30382 R003.1224;30796 R003.1250;30845 R003.1225;31646 R003.1263;31687 R003.1234;31695 R003.1264;31727 R003.1235;31765 R003.1255;31832 R003.1236;31844 R003.1256;31894 R003.1237;31765 R003.1265;31832 R003.1238;31844 R003.1266;31894 R003.1239;31925 R003.1257;31979 R003.1240;31987 R003.1258;32028 R003.1241"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05948 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1197099) 67108864, degreeTerms% "05948 1;05949 -1;21978 -1;24313 -1;22424 -1;24406 -1;26052 -2;26829 -2;26267 -2;26973 -2;30355 -1;30816 -1;30393 -1;30861 -1;31646 -1;31687 -1;31695 -1;31727 -1;31765 -2;31832 -2;31844 -2;31894 -2;31925 -1;31979 -1;31987 -1;32028 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05949 R003.1267;21978 R003.1274;24313 R003.1226;22424 R003.1270;24406 R003.1227;26052 R003.1251;26829 R003.1228;26267 R003.1252;26973 R003.1229;26052 R003.1273;26829 R003.1230;26267 R003.1271;26973 R003.1231;30355 R003.1253;30816 R003.1232;30393 R003.1254;30861 R003.1233;31646 R003.1263;31687 R003.1234;31695 R003.1264;31727 R003.1235;31765 R003.1255;31832 R003.1236;31844 R003.1256;31894 R003.1237;31765 R003.1265;31832 R003.1238;31844 R003.1266;31894 R003.1239;31925 R003.1257;31979 R003.1240;31987 R003.1258;32028 R003.1241"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05954 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-874179) 67108864, degreeTerms% "05954 1;05957 -1;16501 -1;17274 -1;18594 -2;19376 -2;22638 -1;23195 -1;22420 -1;24393 -2;26256 -2;26951 -4;30384 -1;30848 -2;24309 -1;26807 -2;30799 -1;31689 -1;31728 -1;31835 -2;31895 -2;31981 -1;32029 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05957 R003.1209;16501 R003.1210;17274 R003.1211;18594 R003.1212;19376 R003.1213;18594 R003.1214;19376 R003.1215;22638 R003.1216;23195 R003.1217;22420 R003.1218;24393 R003.1219;26256 R003.1220;26951 R003.1221;26256 R003.1222;26951 R003.1223;30384 R003.1224;30848 R003.1225;24309 R003.1226;24393 R003.1227;26807 R003.1228;26951 R003.1229;26807 R003.1230;26951 R003.1231;30799 R003.1232;30848 R003.1233;31689 R003.1234;31728 R003.1235;31835 R003.1236;31895 R003.1237;31835 R003.1238;31895 R003.1239;31981 R003.1240;32029 R003.1241"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05954 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-874179) 67108864, degreeTerms% "05954 1;05957 -1;16501 -1;17274 -1;18594 -2;19376 -2;22638 -1;23195 -1;24309 -1;24393 -2;26807 -2;26951 -4;30799 -1;30848 -2;22420 -1;26256 -2;30384 -1;31689 -1;31728 -1;31835 -2;31895 -2;31981 -1;32029 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05957 R003.1209;16501 R003.1210;17274 R003.1211;18594 R003.1212;19376 R003.1213;18594 R003.1214;19376 R003.1215;22638 R003.1216;23195 R003.1217;22420 R003.1218;24393 R003.1219;26256 R003.1220;26951 R003.1221;26256 R003.1222;26951 R003.1223;30384 R003.1224;30848 R003.1225;24309 R003.1226;24393 R003.1227;26807 R003.1228;26951 R003.1229;26807 R003.1230;26951 R003.1231;30799 R003.1232;30848 R003.1233;31689 R003.1234;31728 R003.1235;31835 R003.1236;31895 R003.1237;31835 R003.1238;31895 R003.1239;31981 R003.1240;32029 R003.1241"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05954 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1632417) 67108864, degreeTerms% "05954 1;05956 -1;18385 -1;18594 -2;19376 -1;22515 -1;22638 -2;23195 -1;26045 -2;26256 -2;26807 -2;26951 -2;30344 -2;30384 -2;30799 -2;30848 -2;31766 -1;31835 -2;31895 -1;31926 -1;31981 -2;32029 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05956 R003.1242;18385 R003.1243;18594 R003.1212;18594 R003.1244;19376 R003.1213;22515 R003.1245;22638 R003.1216;22638 R003.1246;23195 R003.1217;26045 R003.1247;26256 R003.1220;26807 R003.1248;26951 R003.1221;30344 R003.1249;30384 R003.1224;30799 R003.1250;30848 R003.1225;26045 R003.1251;26807 R003.1228;26256 R003.1252;26951 R003.1229;30344 R003.1253;30799 R003.1232;30384 R003.1254;30848 R003.1233;31766 R003.1255;31835 R003.1236;31835 R003.1256;31895 R003.1237;31926 R003.1257;31981 R003.1240;31981 R003.1258;32029 R003.1241"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1632417) 67108864, degreeTerms% "05954 1;05956 -1;18385 -1;18594 -2;19376 -1;22515 -1;22638 -2;23195 -1;26045 -2;26256 -2;26807 -2;26951 -2;30344 -2;30384 -2;30799 -2;30848 -2;31766 -1;31835 -2;31895 -1;31926 -1;31981 -2;32029 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05954 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-392173) 67108864, degreeTerms% "05954 1;05955 -1;21974 -1;22420 -1;24309 -1;24393 -1;26045 -2;26256 -2;26807 -2;26951 -2;30344 -1;30384 -1;30799 -1;30848 -1;31647 -1;31689 -2;31728 -1;31766 -2;31835 -4;31895 -2;31926 -1;31981 -2;32029 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05955 R003.1209;21974 R003.1259;22420 R003.1218;24309 R003.1260;24393 R003.1219;26045 R003.1247;26256 R003.1220;26807 R003.1248;26951 R003.1221;26045 R003.1261;26256 R003.1222;26807 R003.1262;26951 R003.1223;30344 R003.1249;30384 R003.1224;30799 R003.1250;30848 R003.1225;31647 R003.1263;31689 R003.1234;31689 R003.1264;31728 R003.1235;31766 R003.1255;31835 R003.1236;31835 R003.1256;31895 R003.1237;31766 R003.1265;31835 R003.1238;31835 R003.1266;31895 R003.1239;31926 R003.1257;31981 R003.1240;31981 R003.1258;32029 R003.1241"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05954 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-392173) 67108864, degreeTerms% "05954 1;05955 -1;21974 -1;24309 -1;22420 -1;24393 -1;26045 -2;26807 -2;26256 -2;26951 -2;30344 -1;30799 -1;30384 -1;30848 -1;31647 -1;31689 -2;31728 -1;31766 -2;31835 -4;31895 -2;31926 -1;31981 -2;32029 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05955 R003.1209;21974 R003.1259;22420 R003.1218;24309 R003.1260;24393 R003.1219;26045 R003.1247;26256 R003.1220;26807 R003.1248;26951 R003.1221;26045 R003.1261;26256 R003.1222;26807 R003.1262;26951 R003.1223;30344 R003.1249;30384 R003.1224;30799 R003.1250;30848 R003.1225;31647 R003.1263;31689 R003.1234;31689 R003.1264;31728 R003.1235;31766 R003.1255;31835 R003.1236;31835 R003.1256;31895 R003.1237;31766 R003.1265;31835 R003.1238;31835 R003.1266;31895 R003.1239;31926 R003.1257;31981 R003.1240;31981 R003.1258;32029 R003.1241"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02375 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-731583) 67108864, degreeTerms% "02375 1;02385 -1;04681 -1;06964 -1;06950 -2;09453 -2;09446 -1;12268 -1;12467 -1;13316 -1;13308 -2;14237 -2;14230 -1;14477 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02385 P003.1018;04681 P003.1024;06950 P003.1025;06950 P003.1026;09446 R003.1277;06964 P003.1028;09453 P003.1029;09453 P003.1030;12268 R003.1278;12467 P003.1032;13308 P003.1033;13308 P003.1034;14230 P003.1035;13316 P003.1036;14237 P003.1037;14237 P003.1038;14477 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02375 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2609105) 67108864, degreeTerms% "02375 1;02377 -1;05962 -1;06964 -1;09018 -2;09453 -2;12189 -1;12268 -1;13124 -1;13316 -1;13961 -2;14237 -2;14385 -1;14477 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02377 P003.1018;05962 P003.1059;06964 P003.1028;09018 P003.1042;09453 P003.1029;09018 P003.1050;09453 P003.1030;12189 P003.1043;12268 R003.1278;13124 P003.1054;13316 P003.1036;13961 P003.1046;14237 P003.1037;13961 P003.1052;14237 P003.1038;14385 P003.1047;14477 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02375 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-217417) 33554432, degreeTerms% "02375 1;02380 -1;05937 -1;06950 -1;09018 -1;09453 -1;09011 -1;09446 -1;12189 -1;12268 -1;13077 -1;13308 -1;13961 -1;14237 -1;13954 -1;14230 -1;14385 -1;14477 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02380 P003.1057;05937 P003.1060;06950 P003.1025;09011 P003.1041;09446 R003.1277;09018 P003.1042;09453 P003.1029;12189 P003.1043;12268 R003.1278;13077 P003.1044;13308 P003.1033;13954 P003.1045;14230 P003.1035;13961 P003.1046;14237 P003.1037;14385 P003.1047;14477 P003.1039"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-217417) 33554432, degreeTerms% "02375 1;02380 -1;05937 -1;06950 -1;09018 -1;09453 -1;09011 -1;09446 -1;12189 -1;12268 -1;13077 -1;13308 -1;13961 -1;14237 -1;13954 -1;14230 -1;14385 -1;14477 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02375 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (14117) 16777216, degreeTerms% "02375 1;02376 -1;11961 -1;12467 -1;13124 -1;13316 -1;13077 -2;13308 -2;13961 -2;14237 -2;13954 -1;14230 -1;14385 -1;14477 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02376 P003.1018;11961 P003.1053;12467 P003.1032;13077 P003.1044;13308 P003.1033;13077 P003.1061;13308 P003.1034;13954 P003.1045;14230 P003.1035;13124 P003.1054;13316 P003.1036;13961 P003.1046;14237 P003.1037;13961 P003.1052;14237 P003.1038;14385 P003.1047;14477 P003.1039"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05958 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-779831) 67108864, degreeTerms% "05958 1;05963 -1;16502 -1;17275 -1;18595 -2;19377 -2;22639 -1;23196 -1;22423 -1;24395 -1;26259 -2;26954 -2;30385 -1;30849 -1;24317 -1;24408 -1;26832 -2;26976 -2;30819 -1;30863 -1;31690 -1;31729 -1;31836 -2;31896 -2;31982 -1;32030 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05963 R003.1267;16502 R003.1210;17275 R003.1211;18595 R003.1212;19377 R003.1213;18595 R003.1214;19377 R003.1215;22639 R003.1216;23196 R003.1217;22423 R003.1218;24395 R003.1219;26259 R003.1220;26954 R003.1221;26259 R003.1222;26954 R003.1223;30385 R003.1224;30849 R003.1225;24317 R003.1226;24408 R003.1227;26832 R003.1228;26976 R003.1229;26832 R003.1230;26976 R003.1231;30819 R003.1232;30863 R003.1233;31690 R003.1234;31729 R003.1235;31836 R003.1236;31896 R003.1237;31836 R003.1238;31896 R003.1239;31982 R003.1240;32030 R003.1241"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05958 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (36885) 67108864, degreeTerms% "05958 1;05962 -1;16508 -1;17275 -1;18607 -2;19377 -2;22648 -1;23196 -1;24312 -1;24395 -1;26810 -2;26954 -2;30802 -1;30849 -1;22427 -1;24408 -1;26270 -2;26976 -2;30395 -1;30863 -1;31696 -1;31729 -1;31845 -2;31896 -2;31988 -1;32030 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05962 R003.1267;16508 R003.1268;17275 R003.1211;18607 R003.1244;19377 R003.1213;18607 R003.1269;19377 R003.1215;22648 R003.1246;23196 R003.1217;24312 R003.1260;24395 R003.1219;26810 R003.1248;26954 R003.1221;26810 R003.1262;26954 R003.1223;30802 R003.1250;30849 R003.1225;22427 R003.1270;24408 R003.1227;26270 R003.1252;26976 R003.1229;26270 R003.1271;26976 R003.1231;30395 R003.1254;30863 R003.1233;31696 R003.1264;31729 R003.1235;31845 R003.1256;31896 R003.1237;31845 R003.1266;31896 R003.1239;31988 R003.1258;32030 R003.1241"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05958 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (6603) 33554432, degreeTerms% "05958 1;05961 -1;18383 -1;18595 -1;18607 -1;19377 -1;22516 -1;22639 -1;22648 -1;23196 -1;26046 -1;26259 -1;26810 -1;26954 -1;30347 -1;30385 -1;30802 -1;30849 -1;26055 -1;26832 -1;26270 -1;26976 -1;30358 -1;30819 -1;30395 -1;30863 -1;31767 -1;31836 -1;31845 -1;31896 -1;31927 -1;31982 -1;31988 -1;32030 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05961 R003.1275;18383 R004.1282;18595 R003.1212;18607 R003.1244;19377 R003.1213;22516 R003.1245;22639 R003.1216;22648 R003.1246;23196 R003.1217;26046 R004.1280;26259 R003.1220;26810 R003.1248;26954 R003.1221;30347 R003.1249;30385 R003.1224;30802 R003.1250;30849 R003.1225;26055 R003.1251;26832 R003.1228;26270 R003.1252;26976 R003.1229;30358 R003.1253;30819 R003.1232;30395 R003.1254;30863 R003.1233;31767 R003.1255;31836 R003.1236;31845 R003.1256;31896 R003.1237;31927 R003.1257;31982 R003.1240;31988 R003.1258;32030 R003.1241"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (6603) 33554432, degreeTerms% "05958 1;05961 -1;18383 -1;18595 -1;18607 -1;19377 -1;22516 -1;22639 -1;22648 -1;23196 -1;26046 -1;26259 -1;26810 -1;26954 -1;30347 -1;30385 -1;30802 -1;30849 -1;26055 -1;26832 -1;26270 -1;26976 -1;30358 -1;30819 -1;30395 -1;30863 -1;31767 -1;31836 -1;31845 -1;31896 -1;31927 -1;31982 -1;31988 -1;32030 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05958 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-547315) 16777216, degreeTerms% "05958 1;05960 -1;21977 -1;22423 -1;24312 -1;24395 -1;26046 -2;26259 -2;26810 -2;26954 -2;30347 -1;30385 -1;30802 -1;30849 -1;31648 -1;31690 -1;31696 -1;31729 -1;31767 -2;31836 -2;31845 -2;31896 -2;31927 -1;31982 -1;31988 -1;32030 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05960 R003.1267;21977 R003.1259;22423 R003.1218;24312 R003.1260;24395 R003.1219;26046 R004.1280;26259 R003.1220;26810 R003.1248;26954 R003.1221;26046 R004.1281;26259 R003.1222;26810 R003.1262;26954 R003.1223;30347 R003.1249;30385 R003.1224;30802 R003.1250;30849 R003.1225;31648 R003.1263;31690 R003.1234;31696 R003.1264;31729 R003.1235;31767 R003.1255;31836 R003.1236;31845 R003.1256;31896 R003.1237;31767 R003.1265;31836 R003.1238;31845 R003.1266;31896 R003.1239;31927 R003.1257;31982 R003.1240;31988 R003.1258;32030 R003.1241"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05958 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1119467) 67108864, degreeTerms% "05958 1;05959 -1;21981 -1;24317 -1;22427 -1;24408 -1;26055 -2;26832 -2;26270 -2;26976 -2;30358 -1;30819 -1;30395 -1;30863 -1;31648 -1;31690 -1;31696 -1;31729 -1;31767 -2;31836 -2;31845 -2;31896 -2;31927 -1;31982 -1;31988 -1;32030 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05959 R003.1267;21981 R003.1274;24317 R003.1226;22427 R003.1270;24408 R003.1227;26055 R003.1251;26832 R003.1228;26270 R003.1252;26976 R003.1229;26055 R003.1273;26832 R003.1230;26270 R003.1271;26976 R003.1231;30358 R003.1253;30819 R003.1232;30395 R003.1254;30863 R003.1233;31648 R003.1263;31690 R003.1234;31696 R003.1264;31729 R003.1235;31767 R003.1255;31836 R003.1236;31845 R003.1256;31896 R003.1237;31767 R003.1265;31836 R003.1238;31845 R003.1266;31896 R003.1239;31927 R003.1257;31982 R003.1240;31988 R003.1258;32030 R003.1241"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00681 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2869993) 67108864, degreeTerms% "00681 1;00682 -1;02401 -1;03519 -1;03347 -2;03712 -2;03646 -1;03762 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00682 P001.0602;02401 P003.1022;03347 P003.1019;03347 P003.1013;03646 P000.0281;03519 P003.1023;03712 P003.1021;03712 P003.1016;03762 R004.1299"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2869993) 67108864, degreeTerms% "00681 1;00682 -1;02401 -1;03519 -1;03347 -2;03712 -2;03646 -1;03762 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00681 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-503215) 67108864, degreeTerms% "00681 1;00686 -1;02282 -1;03347 -2;03712 -1;03280 -1;03646 -2;03762 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00686 P003.1066;02282 P003.1018;03280 P000.0174;03347 P003.1019;03646 P000.0281;03347 P003.1020;03646 R004.1300;03712 P003.1021;03762 R004.1299"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-503215) 67108864, degreeTerms% "00681 1;00686 -1;02282 -1;03347 -2;03712 -1;03280 -1;03646 -2;03762 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02391 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-73775) 16777216, degreeTerms% "02391 1;02393 -1;05967 -1;07009 -1;09052 -2;09472 -2;12201 -1;12273 -1;13138 -1;13386 -1;14041 -2;14317 -2;14391 -1;14483 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02393 P003.1018;05967 P003.1059;07009 P003.1028;09052 P003.1042;09472 P003.1029;09052 P003.1050;09472 P003.1030;12201 P003.1043;12273 R003.1278;13138 P003.1054;13386 P003.1036;14041 P003.1046;14317 P003.1037;14041 P003.1052;14317 P003.1038;14391 P003.1047;14483 P003.1039"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02391 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-685881) 67108864, degreeTerms% "02391 1;02401 -1;04686 -1;07009 -1;06969 -2;09472 -2;09458 -1;12273 -1;12508 -1;13386 -1;13365 -2;14317 -2;14303 -1;14483 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02401 P003.1018;04686 P003.1024;06969 P003.1025;06969 P003.1026;09458 R003.1277;07009 P003.1028;09472 P003.1029;09472 P003.1030;12273 R003.1278;12508 P003.1032;13365 P003.1033;13365 P003.1034;14303 P003.1035;13386 P003.1036;14317 P003.1037;14317 P003.1038;14483 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02391 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-229549) 33554432, degreeTerms% "02391 1;02396 -1;05908 -1;09052 -1;06969 -1;09472 -1;09031 -1;12201 -1;09458 -1;12273 -1;13057 -1;14041 -1;13365 -1;14317 -1;14027 -1;14391 -1;14303 -1;14483 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02396 P003.1057;05908 P003.1060;06969 P003.1025;09031 P003.1041;09458 R003.1277;09052 P003.1042;09472 P003.1029;12201 P003.1043;12273 R003.1278;13057 P003.1044;13365 P003.1033;14027 P003.1045;14303 P003.1035;14041 P003.1046;14317 P003.1037;14391 P003.1047;14483 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-229549) 33554432, degreeTerms% "02391 1;02396 -1;05908 -1;09052 -1;06969 -1;09472 -1;09031 -1;12201 -1;09458 -1;12273 -1;13057 -1;14041 -1;13365 -1;14317 -1;14027 -1;14391 -1;14303 -1;14483 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02391 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-934501) 67108864, degreeTerms% "02391 1;02392 -1;12009 -1;13138 -1;12508 -1;13386 -1;13057 -2;14041 -2;13365 -2;14317 -2;14027 -1;14391 -1;14303 -1;14483 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02392 P003.1018;12009 P003.1053;12508 P003.1032;13057 P003.1044;13365 P003.1033;13057 P003.1061;13365 P003.1034;14027 P003.1045;14303 P003.1035;13138 P003.1054;13386 P003.1036;14041 P003.1046;14317 P003.1037;14041 P003.1052;14317 P003.1038;14391 P003.1047;14483 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05964 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-166159) 67108864, degreeTerms% "05964 1;05967 -1;16509 -1;17276 -1;18609 -2;19378 -2;22650 -1;23197 -1;22434 -1;24411 -2;26279 -2;26982 -4;30396 -1;30864 -2;24324 -1;26838 -2;30826 -1;31697 -1;31730 -1;31846 -2;31897 -2;31989 -1;32031 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05967 R003.1209;16509 R003.1210;17276 R003.1211;18609 R003.1212;19378 R003.1213;18609 R003.1214;19378 R003.1215;22650 R003.1216;23197 R003.1217;22434 R003.1218;24411 R003.1219;26279 R003.1220;26982 R003.1221;26279 R003.1222;26982 R003.1223;30396 R003.1224;30864 R003.1225;24324 R003.1226;24411 R003.1227;26838 R003.1228;26982 R003.1229;26838 R003.1230;26982 R003.1231;30826 R003.1232;30864 R003.1233;31697 R003.1234;31730 R003.1235;31846 R003.1236;31897 R003.1237;31846 R003.1238;31897 R003.1239;31989 R003.1240;32031 R003.1241"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05964 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-166159) 67108864, degreeTerms% "05964 1;05967 -1;16509 -1;17276 -1;18609 -2;19378 -2;22650 -1;23197 -1;24324 -1;24411 -2;26838 -2;26982 -4;30826 -1;30864 -2;22434 -1;26279 -2;30396 -1;31697 -1;31730 -1;31846 -2;31897 -2;31989 -1;32031 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05967 R003.1209;16509 R003.1210;17276 R003.1211;18609 R003.1212;19378 R003.1213;18609 R003.1214;19378 R003.1215;22650 R003.1216;23197 R003.1217;22434 R003.1218;24411 R003.1219;26279 R003.1220;26982 R003.1221;26279 R003.1222;26982 R003.1223;30396 R003.1224;30864 R003.1225;24324 R003.1226;24411 R003.1227;26838 R003.1228;26982 R003.1229;26838 R003.1230;26982 R003.1231;30826 R003.1232;30864 R003.1233;31697 R003.1234;31730 R003.1235;31846 R003.1236;31897 R003.1237;31846 R003.1238;31897 R003.1239;31989 R003.1240;32031 R003.1241"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05964 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (22899) 16777216, degreeTerms% "05964 1;05966 -1;18380 -1;18609 -2;19378 -1;22518 -1;22650 -2;23197 -1;26057 -2;26279 -2;26838 -2;26982 -2;30365 -2;30396 -2;30826 -2;30864 -2;31768 -1;31846 -2;31897 -1;31928 -1;31989 -2;32031 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05966 R003.1242;18380 R004.1282;18609 R003.1212;18609 R003.1244;19378 R003.1213;22518 R003.1245;22650 R003.1216;22650 R003.1246;23197 R003.1217;26057 R004.1280;26279 R003.1220;26838 R003.1248;26982 R003.1221;30365 R003.1249;30396 R003.1224;30826 R003.1250;30864 R003.1225;26057 R004.1283;26838 R003.1228;26279 R003.1252;26982 R003.1229;30365 R003.1253;30826 R003.1232;30396 R003.1254;30864 R003.1233;31768 R003.1255;31846 R003.1236;31846 R003.1256;31897 R003.1237;31928 R003.1257;31989 R003.1240;31989 R003.1258;32031 R003.1241"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (22899) 16777216, degreeTerms% "05964 1;05966 -1;18380 -1;18609 -2;19378 -1;22518 -1;22650 -2;23197 -1;26057 -2;26279 -2;26838 -2;26982 -2;30365 -2;30396 -2;30826 -2;30864 -2;31768 -1;31846 -2;31897 -1;31928 -1;31989 -2;32031 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05964 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (35455) 67108864, degreeTerms% "05964 1;05965 -1;21988 -1;22434 -1;24324 -1;24411 -1;26057 -2;26279 -2;26838 -2;26982 -2;30365 -1;30396 -1;30826 -1;30864 -1;31649 -1;31697 -2;31730 -1;31768 -2;31846 -4;31897 -2;31928 -1;31989 -2;32031 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05965 R003.1209;21988 R003.1259;22434 R003.1218;24324 R003.1260;24411 R003.1219;26057 R004.1280;26279 R003.1220;26838 R003.1248;26982 R003.1221;26057 R004.1281;26279 R003.1222;26838 R003.1262;26982 R003.1223;30365 R003.1249;30396 R003.1224;30826 R003.1250;30864 R003.1225;31649 R003.1263;31697 R003.1234;31697 R003.1264;31730 R003.1235;31768 R003.1255;31846 R003.1236;31846 R003.1256;31897 R003.1237;31768 R003.1265;31846 R003.1238;31846 R003.1266;31897 R003.1239;31928 R003.1257;31989 R003.1240;31989 R003.1258;32031 R003.1241"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05964 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (35455) 67108864, degreeTerms% "05964 1;05965 -1;21988 -1;24324 -1;22434 -1;24411 -1;26057 -2;26838 -2;26279 -2;26982 -2;30365 -1;30826 -1;30396 -1;30864 -1;31649 -1;31697 -2;31730 -1;31768 -2;31846 -4;31897 -2;31928 -1;31989 -2;32031 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05965 R003.1209;21988 R003.1259;22434 R003.1218;24324 R003.1260;24411 R003.1219;26057 R004.1280;26279 R003.1220;26838 R003.1248;26982 R003.1221;26057 R004.1281;26279 R003.1222;26838 R003.1262;26982 R003.1223;30365 R003.1249;30396 R003.1224;30826 R003.1250;30864 R003.1225;31649 R003.1263;31697 R003.1234;31697 R003.1264;31730 R003.1235;31768 R003.1255;31846 R003.1236;31846 R003.1256;31897 R003.1237;31768 R003.1265;31846 R003.1238;31846 R003.1266;31897 R003.1239;31928 R003.1257;31989 R003.1240;31989 R003.1258;32031 R003.1241"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01902 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2241387) 33554432, degreeTerms% "01902 1;01903 -1;05973 -1;07279 -1;09604 -2;10048 -2;12819 -1;13128 -1;12290 -1;12436 -1;12567 -2;12736 -2;12986 -1;13345 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01903 P002.0921;05973 P002.0951;12290 P002.0930;07279 P002.0942;12436 P002.0931;09604 P003.0960;12567 P002.0953;10048 P002.0943;12736 P002.0957;09604 P003.0962;12567 P002.0954;10048 P002.0944;12736 P002.0958;12819 P003.0961;12986 P002.0936;13128 P002.0959;13345 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01902 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-27693) 524288, degreeTerms% "01902 1;01909 -1;04836 -1;07279 -1;07211 -2;10048 -2;11966 -1;13128 -1;06138 -1;12436 -1;08762 -2;12736 -2;12063 -1;13345 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01909 P002.0921;04836 P002.0938;06138 P002.0923;07211 P002.0939;08762 P002.0925;07211 P002.0940;08762 P002.0927;11966 P002.0941;12063 P002.0929;07279 P002.0942;12436 P002.0931;10048 P002.0943;12736 P002.0957;10048 P002.0944;12736 P002.0958;13128 P002.0959;13345 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01902 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-315071) 16777216, degreeTerms% "01902 1;01905 -1;05194 -1;09604 -1;07211 -1;10048 -1;08571 -1;12819 -1;11966 -1;13128 -1;06299 -1;12567 -1;08762 -1;12736 -1;09126 -1;12986 -1;12063 -1;13345 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01905 P002.0946;05194 P002.0947;06299 P002.0924;07211 P002.0939;08762 P002.0925;08571 P002.0948;09126 P002.0928;11966 P002.0941;12063 P002.0929;09604 P003.0960;12567 P002.0953;10048 P002.0943;12736 P002.0957;12819 P003.0961;12986 P002.0936;13128 P002.0959;13345 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-315071) 16777216, degreeTerms% "01902 1;01905 -1;05194 -1;09604 -1;07211 -1;10048 -1;08571 -1;12819 -1;11966 -1;13128 -1;06299 -1;12567 -1;08762 -1;12736 -1;09126 -1;12986 -1;12063 -1;13345 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01902 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3555061) 67108864, degreeTerms% "01902 1;01913 -1;04516 -1;12290 -1;06138 -1;12436 -1;06299 -2;12567 -2;08762 -2;12736 -2;09126 -1;12986 -1;12063 -1;13345 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01913 P002.0921;04516 P002.0922;06138 P002.0923;06299 P002.0924;08762 P002.0925;06299 P002.0926;08762 P002.0927;09126 P002.0928;12063 P002.0929;12290 P002.0930;12436 P002.0931;12567 P002.0953;12736 P002.0957;12567 P002.0954;12736 P002.0958;12986 P002.0936;13345 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05968 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (417077) 67108864, degreeTerms% "05968 1;05973 -1;16510 -1;17277 -1;18612 -2;19514 -2;22892 -1;23249 -1;22050 -1;24268 -1;25838 -2;26728 -2;30425 -1;30900 -1;25132 -1;25186 -1;28272 -2;28357 -2;31318 -1;31659 -1;32038 -1;32112 -1;32189 -2;32310 -2;32402 -1;32508 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05973 R004.1301;16510 R004.1302;17277 R004.1303;18612 R004.1304;19514 R004.1305;18612 R004.1306;19514 R004.1307;22892 R004.1308;23249 R004.1309;22050 R004.1310;24268 R004.1311;25838 R004.1312;26728 R004.1313;25838 R004.1314;26728 R004.1315;30425 R004.1316;30900 R004.1317;25132 R004.1318;25186 R004.1319;28272 R004.1320;28357 R004.1321;28272 R004.1322;28357 R004.1323;31318 R004.1324;31659 R004.1325;32038 R004.1326;32112 R004.1327;32189 R004.1328;32310 R004.1329;32189 R004.1330;32310 R004.1331;32402 R004.1332;32508 R004.1333"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05968 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3587339) 33554432, degreeTerms% "05968 1;05972 -1;16738 -1;17277 -1;19380 -2;19514 -2;23199 -1;23249 -1;24146 -1;24268 -1;26497 -2;26728 -2;30865 -1;30900 -1;24558 -1;25186 -1;27545 -2;28357 -2;31627 -1;31659 -1;32070 -1;32112 -1;32244 -2;32310 -2;32450 -1;32508 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05972 R004.1301;16738 R004.1334;17277 R004.1303;19380 R004.1335;19514 R004.1305;19380 R004.1336;19514 R004.1307;23199 R004.1337;23249 R004.1309;24146 R004.1338;24268 R004.1311;26497 R004.1339;26728 R004.1313;26497 R004.1340;26728 R004.1315;30865 R004.1341;30900 R004.1317;24558 R004.1342;25186 R004.1319;27545 R004.1343;28357 R004.1321;27545 R004.1344;28357 R004.1323;31627 R004.1345;31659 R004.1325;32070 R004.1346;32112 R004.1327;32244 R004.1347;32310 R004.1329;32244 R004.1348;32310 R004.1331;32450 R004.1349;32508 R004.1333"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05968 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (465023) 33554432, degreeTerms% "05968 1;05971 -1;18009 -1;18612 -1;19380 -1;19514 -1;22654 -1;22892 -1;23199 -1;23249 -1;24696 -1;25838 -1;26497 -1;26728 -1;30397 -1;30425 -1;30865 -1;30900 -1;27417 -1;28272 -1;27545 -1;28357 -1;31292 -1;31318 -1;31627 -1;31659 -1;32142 -1;32189 -1;32244 -1;32310 -1;32354 -1;32402 -1;32450 -1;32508 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05971 R004.1350;18009 R004.1351;18612 R004.1304;19380 R004.1335;19514 R004.1305;22654 R004.1352;22892 R004.1308;23199 R004.1337;23249 R004.1309;24696 R004.1353;25838 R004.1312;26497 R004.1339;26728 R004.1313;30397 R004.1354;30425 R004.1316;30865 R004.1341;30900 R004.1317;27417 R004.1355;28272 R004.1320;27545 R004.1343;28357 R004.1321;31292 R004.1356;31318 R004.1324;31627 R004.1345;31659 R004.1325;32142 R004.1357;32189 R004.1328;32244 R004.1347;32310 R004.1329;32354 R004.1358;32402 R004.1332;32450 R004.1349;32508 R004.1333"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (465023) 33554432, degreeTerms% "05968 1;05971 -1;18009 -1;18612 -1;19380 -1;19514 -1;22654 -1;22892 -1;23199 -1;23249 -1;24696 -1;25838 -1;26497 -1;26728 -1;30397 -1;30425 -1;30865 -1;30900 -1;27417 -1;28272 -1;27545 -1;28357 -1;31292 -1;31318 -1;31627 -1;31659 -1;32142 -1;32189 -1;32244 -1;32310 -1;32354 -1;32402 -1;32450 -1;32508 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05968 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-198121) 67108864, degreeTerms% "05968 1;05970 -1;21621 -1;22050 -1;24146 -1;24268 -1;24696 -2;25838 -2;26497 -2;26728 -2;30397 -1;30425 -1;30865 -1;30900 -1;23487 -1;32038 -1;32070 -1;32112 -1;32142 -2;32189 -2;32244 -2;32310 -2;32354 -1;32402 -1;32450 -1;32508 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05970 R004.1301;21621 R004.1359;22050 R004.1310;24146 R004.1338;24268 R004.1311;24696 R004.1353;25838 R004.1312;26497 R004.1339;26728 R004.1313;24696 R004.1360;25838 R004.1314;26497 R004.1340;26728 R004.1315;30397 R004.1354;30425 R004.1316;30865 R004.1341;30900 R004.1317;23487 R004.1361;32038 R004.1326;32070 R004.1346;32112 R004.1327;32142 R004.1357;32189 R004.1328;32244 R004.1347;32310 R004.1329;32142 R004.1362;32189 R004.1330;32244 R004.1348;32310 R004.1331;32354 R004.1358;32402 R004.1332;32450 R004.1349;32508 R004.1333"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05968 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1375033) 33554432, degreeTerms% "05968 1;05969 -1;22043 -1;25132 -1;24558 -1;25186 -1;27417 -2;28272 -2;27545 -2;28357 -2;31292 -1;31318 -1;31627 -1;31659 -1;23487 -1;32038 -1;32070 -1;32112 -1;32142 -2;32189 -2;32244 -2;32310 -2;32354 -1;32402 -1;32450 -1;32508 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05969 R004.1301;22043 R004.1363;25132 R004.1318;24558 R004.1342;25186 R004.1319;27417 R004.1355;28272 R004.1320;27545 R004.1343;28357 R004.1321;27417 R004.1364;28272 R004.1322;27545 R004.1344;28357 R004.1323;31292 R004.1356;31318 R004.1324;31627 R004.1345;31659 R004.1325;23487 R004.1361;32038 R004.1326;32070 R004.1346;32112 R004.1327;32142 R004.1357;32189 R004.1328;32244 R004.1347;32310 R004.1329;32142 R004.1362;32189 R004.1330;32244 R004.1348;32310 R004.1331;32354 R004.1358;32402 R004.1332;32450 R004.1349;32508 R004.1333"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05974 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (805257) 67108864, degreeTerms% "05974 1;05979 -1;16511 -1;17279 -1;18614 -2;19515 -2;22893 -1;23250 -1;22052 -1;24270 -1;25840 -2;26729 -2;30426 -1;30901 -1;25127 -1;25183 -1;28266 -2;28353 -2;31319 -1;31660 -1;32039 -1;32113 -1;32190 -2;32311 -2;32403 -1;32509 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05979 R004.1301;16511 R004.1302;17279 R004.1303;18614 R004.1304;19515 R004.1305;18614 R004.1306;19515 R004.1307;22893 R004.1308;23250 R004.1309;22052 R004.1310;24270 R004.1311;25840 R004.1312;26729 R004.1313;25840 R004.1314;26729 R004.1315;30426 R004.1316;30901 R004.1317;25127 R004.1318;25183 R004.1319;28266 R004.1320;28353 R004.1321;28266 R004.1322;28353 R004.1323;31319 R004.1324;31660 R004.1325;32039 R004.1326;32113 R004.1327;32190 R004.1328;32311 R004.1329;32190 R004.1330;32311 R004.1331;32403 R004.1332;32509 R004.1333"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06640
end
end
