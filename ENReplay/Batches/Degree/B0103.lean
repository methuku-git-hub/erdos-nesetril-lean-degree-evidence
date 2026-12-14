module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R003
public import ENReplay.DegreeTransfer.R004
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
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
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
public import ENReplay.Keys.P002
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760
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
