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
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759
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

@[expose] public section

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
