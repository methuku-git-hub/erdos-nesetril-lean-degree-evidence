module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R000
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02315 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-321949) 33554432, degreeTerms% "02315 1;02318 -1;05899 -1;06834 -1;08933 -2;09380 -2;12153 -1;12248 -1;13044 -1;13205 -1;13850 -2;14126 -2;14342 -1;14434 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02318 P003.1018;05899 P003.1040;06834 P003.1025;08933 P003.1041;09380 P003.1027;08933 P003.1042;09380 P003.1029;12153 P003.1043;12248 P003.1031;13044 P003.1058;13205 P003.1033;13850 P003.1045;14126 P003.1035;13850 P003.1046;14126 P003.1037;14342 P003.1047;14434 P003.1039"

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
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02315 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1334801) 67108864, degreeTerms% "02315 1;02317 -1;05922 -1;06879 -1;08933 -1;09380 -1;08979 -1;09416 -1;12153 -1;12248 -1;13071 -1;13249 -1;13850 -1;14126 -1;13903 -1;14179 -1;14342 -1;14434 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02317 P003.1048;05922 P003.1049;06879 P003.1026;08933 P003.1041;09380 P003.1027;08979 P003.1050;09416 P003.1030;12153 P003.1043;12248 P003.1031;13071 P003.1051;13249 P003.1034;13850 P003.1045;14126 P003.1035;13903 P003.1052;14179 P003.1038;14342 P003.1047;14434 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1334801) 67108864, degreeTerms% "02315 1;02317 -1;05922 -1;06879 -1;08933 -1;09380 -1;08979 -1;09416 -1;12153 -1;12248 -1;13071 -1;13249 -1;13850 -1;14126 -1;13903 -1;14179 -1;14342 -1;14434 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02315 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-592953) 67108864, degreeTerms% "02315 1;02316 -1;11956 -1;12453 -1;13044 -1;13205 -1;13071 -2;13249 -2;13850 -2;14126 -2;13903 -1;14179 -1;14342 -1;14434 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02316 P003.1018;11956 P003.1053;12453 P003.1032;13044 P003.1058;13205 P003.1033;13071 P003.1051;13249 P003.1034;13850 P003.1045;14126 P003.1035;13071 P003.1054;13249 P003.1036;13850 P003.1046;14126 P003.1037;13903 P003.1052;14179 P003.1038;14342 P003.1047;14434 P003.1039"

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
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05895 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-330459) 16777216, degreeTerms% "05895 1;05900 -1;16487 -1;17257 -1;18561 -2;19358 -2;22615 -1;23184 -1;22399 -1;24367 -1;26220 -2;26909 -2;30369 -1;30830 -1;24296 -1;24370 -1;26780 -2;26913 -2;30781 -1;30833 -1;31676 -1;31718 -1;31814 -2;31880 -2;31968 -1;32019 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05900 R003.1267;16487 R003.1210;17257 R003.1211;18561 R003.1212;19358 R003.1213;18561 R003.1214;19358 R003.1215;22615 R003.1216;23184 R003.1217;22399 R003.1218;24367 R003.1219;26220 R003.1220;26909 R003.1221;26220 R003.1222;26909 R003.1223;30369 R003.1224;30830 R003.1225;24296 R003.1226;24370 R003.1227;26780 R003.1228;26913 R003.1229;26780 R003.1230;26913 R003.1231;30781 R003.1232;30833 R003.1233;31676 R003.1234;31718 R003.1235;31814 R003.1236;31880 R003.1237;31814 R003.1238;31880 R003.1239;31968 R003.1240;32019 R003.1241"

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
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05895 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-465899) 33554432, degreeTerms% "05895 1;05899 -1;16489 -1;17257 -1;18564 -2;19358 -2;22617 -1;23184 -1;24295 -1;24367 -1;26776 -2;26909 -2;30778 -1;30830 -1;22400 -1;24370 -1;26222 -2;26913 -2;30371 -1;30833 -1;31678 -1;31718 -1;31817 -2;31880 -2;31970 -1;32019 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05899 R003.1267;16489 R003.1268;17257 R003.1211;18564 R003.1244;19358 R003.1213;18564 R003.1269;19358 R003.1215;22617 R003.1246;23184 R003.1217;24295 R003.1260;24367 R003.1219;26776 R003.1248;26909 R003.1221;26776 R003.1262;26909 R003.1223;30778 R003.1250;30830 R003.1225;22400 R003.1270;24370 R003.1227;26222 R003.1252;26913 R003.1229;26222 R003.1271;26913 R003.1231;30371 R003.1254;30833 R003.1233;31678 R003.1264;31718 R003.1235;31817 R003.1256;31880 R003.1237;31817 R003.1266;31880 R003.1239;31970 R003.1258;32019 R003.1241"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05895 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (306623) 33554432, degreeTerms% "05895 1;05898 -1;18377 -1;18561 -1;18564 -1;19358 -1;22502 -1;22615 -1;22617 -1;23184 -1;26030 -1;26220 -1;26776 -1;26909 -1;30326 -1;30369 -1;30778 -1;30830 -1;26032 -1;26780 -1;26222 -1;26913 -1;30328 -1;30781 -1;30371 -1;30833 -1;31751 -1;31814 -1;31817 -1;31880 -1;31916 -1;31968 -1;31970 -1;32019 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05898 R003.1275;18377 R003.1243;18561 R003.1212;18564 R003.1244;19358 R003.1213;22502 R003.1245;22615 R003.1216;22617 R003.1246;23184 R003.1217;26030 R003.1247;26220 R003.1220;26776 R003.1248;26909 R003.1221;30326 R003.1249;30369 R003.1224;30778 R003.1250;30830 R003.1225;26032 R003.1251;26780 R003.1228;26222 R003.1252;26913 R003.1229;30328 R003.1253;30781 R003.1232;30371 R003.1254;30833 R003.1233;31751 R003.1255;31814 R003.1236;31817 R003.1256;31880 R003.1237;31916 R003.1257;31968 R003.1240;31970 R003.1258;32019 R003.1241"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (306623) 33554432, degreeTerms% "05895 1;05898 -1;18377 -1;18561 -1;18564 -1;19358 -1;22502 -1;22615 -1;22617 -1;23184 -1;26030 -1;26220 -1;26776 -1;26909 -1;30326 -1;30369 -1;30778 -1;30830 -1;26032 -1;26780 -1;26222 -1;26913 -1;30328 -1;30781 -1;30371 -1;30833 -1;31751 -1;31814 -1;31817 -1;31880 -1;31916 -1;31968 -1;31970 -1;32019 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05895 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-762271) 67108864, degreeTerms% "05895 1;05897 -1;21960 -1;22399 -1;24295 -1;24367 -1;26030 -2;26220 -2;26776 -2;26909 -2;30326 -1;30369 -1;30778 -1;30830 -1;31637 -1;31676 -1;31678 -1;31718 -1;31751 -2;31814 -2;31817 -2;31880 -2;31916 -1;31968 -1;31970 -1;32019 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05897 R003.1267;21960 R003.1259;22399 R003.1218;24295 R003.1260;24367 R003.1219;26030 R003.1247;26220 R003.1220;26776 R003.1248;26909 R003.1221;26030 R003.1261;26220 R003.1222;26776 R003.1262;26909 R003.1223;30326 R003.1249;30369 R003.1224;30778 R003.1250;30830 R003.1225;31637 R003.1263;31676 R003.1234;31678 R003.1264;31718 R003.1235;31751 R003.1255;31814 R003.1236;31817 R003.1256;31880 R003.1237;31751 R003.1265;31814 R003.1238;31817 R003.1266;31880 R003.1239;31916 R003.1257;31968 R003.1240;31970 R003.1258;32019 R003.1241"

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
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05895 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (339175) 33554432, degreeTerms% "05895 1;05896 -1;21961 -1;24296 -1;22400 -1;24370 -1;26032 -2;26780 -2;26222 -2;26913 -2;30328 -1;30781 -1;30371 -1;30833 -1;31637 -1;31676 -1;31678 -1;31718 -1;31751 -2;31814 -2;31817 -2;31880 -2;31916 -1;31968 -1;31970 -1;32019 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05896 R003.1267;21961 R003.1274;24296 R003.1226;22400 R003.1270;24370 R003.1227;26032 R003.1251;26780 R003.1228;26222 R003.1252;26913 R003.1229;26032 R003.1273;26780 R003.1230;26222 R003.1271;26913 R003.1231;30328 R003.1253;30781 R003.1232;30371 R003.1254;30833 R003.1233;31637 R003.1263;31676 R003.1234;31678 R003.1264;31718 R003.1235;31751 R003.1255;31814 R003.1236;31817 R003.1256;31880 R003.1237;31751 R003.1265;31814 R003.1238;31817 R003.1266;31880 R003.1239;31916 R003.1257;31968 R003.1240;31970 R003.1258;32019 R003.1241"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00721 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (144357) 67108864, degreeTerms% "00721 1;00722 -1;02359 -1;03334 -1;03418 -2;03701 -2;03694 -1;03785 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00722 P001.0602;02359 P003.1065;03418 P003.1019;03418 P003.1013;03694 P000.0272;03334 P003.1023;03701 R000.0002;03701 R003.1276;03785 P003.1017"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (144357) 67108864, degreeTerms% "00721 1;00722 -1;02359 -1;03334 -1;03418 -2;03701 -2;03694 -1;03785 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00721 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (281373) 33554432, degreeTerms% "00721 1;00725 -1;02351 -1;03418 -2;03701 -1;03329 -1;03694 -2;03785 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00725 P003.1066;02351 P003.1018;03329 P000.0174;03418 P003.1019;03694 P000.0272;03418 P003.1020;03694 P003.1015;03701 R000.0002;03785 P003.1017"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (281373) 33554432, degreeTerms% "00721 1;00725 -1;02351 -1;03418 -2;03701 -1;03329 -1;03694 -2;03785 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02352 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-398949) 33554432, degreeTerms% "02352 1;02355 -1;05904 -1;06853 -1;08961 -2;09400 -2;12172 -1;12260 -1;13054 -1;13230 -1;13892 -2;14168 -2;14371 -1;14463 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02355 P003.1018;05904 P003.1040;06853 P003.1025;08961 P003.1041;09400 P003.1027;08961 P003.1042;09400 P003.1029;12172 P003.1043;12260 P003.1031;13054 P003.1058;13230 P003.1033;13892 P003.1045;14168 P003.1035;13892 P003.1046;14168 P003.1037;14371 P003.1047;14463 P003.1039"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02352 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1157293) 67108864, degreeTerms% "02352 1;02359 -1;04667 -1;06853 -1;06893 -2;09400 -2;09422 -1;12260 -1;12495 -1;13230 -1;13277 -2;14168 -2;14198 -1;14463 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02359 P003.1018;04667 P003.1024;06853 P003.1025;06893 P003.1026;09400 P003.1027;06893 P003.1028;09400 P003.1029;09422 P003.1030;12260 P003.1031;12495 P003.1032;13230 P003.1033;13277 P003.1034;14168 P003.1035;13277 P003.1036;14168 P003.1037;14198 P003.1038;14463 P003.1039"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02352 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-890937) 67108864, degreeTerms% "02352 1;02354 -1;05932 -1;08961 -1;06893 -1;09400 -1;08985 -1;12172 -1;09422 -1;12260 -1;13096 -1;13892 -1;13277 -1;14168 -1;13922 -1;14371 -1;14198 -1;14463 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02354 P003.1048;05932 R001.0375;06893 P003.1026;08961 P003.1041;09400 P003.1027;08985 P003.1050;09422 P003.1030;12172 P003.1043;12260 P003.1031;13096 P003.1067;13277 P003.1034;13892 P003.1045;14168 P003.1035;13922 P003.1052;14198 P003.1038;14371 P003.1047;14463 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-890937) 67108864, degreeTerms% "02352 1;02354 -1;05932 -1;08961 -1;06893 -1;09400 -1;08985 -1;12172 -1;09422 -1;12260 -1;13096 -1;13892 -1;13277 -1;14168 -1;13922 -1;14371 -1;14198 -1;14463 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02352 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-531081) 67108864, degreeTerms% "02352 1;02353 -1;12004 -1;13054 -1;12495 -1;13230 -1;13096 -2;13892 -2;13277 -2;14168 -2;13922 -1;14371 -1;14198 -1;14463 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02353 P003.1018;12004 P003.1053;12495 P003.1032;13054 P003.1058;13230 P003.1033;13096 P003.1067;13277 P003.1034;13892 P003.1045;14168 P003.1035;13096 P003.1068;13277 P003.1036;13892 P003.1046;14168 P003.1037;13922 P003.1052;14198 P003.1038;14371 P003.1047;14463 P003.1039"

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
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05901 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-55345) 33554432, degreeTerms% "05901 1;05904 -1;16490 -1;17258 -1;18565 -2;19359 -2;22618 -1;23185 -1;22403 -1;24372 -2;26225 -2;26916 -4;30374 -1;30836 -2;24299 -1;26783 -2;30784 -1;31679 -1;31719 -1;31818 -2;31881 -2;31971 -1;32020 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05904 R003.1209;16490 R003.1210;17258 R003.1211;18565 R003.1212;19359 R003.1213;18565 R003.1214;19359 R003.1215;22618 R003.1216;23185 R003.1217;22403 R003.1218;24372 R003.1219;26225 R003.1220;26916 R003.1221;26225 R003.1222;26916 R003.1223;30374 R003.1224;30836 R003.1225;24299 R003.1226;24372 R003.1227;26783 R003.1228;26916 R003.1229;26783 R003.1230;26916 R003.1231;30784 R003.1232;30836 R003.1233;31679 R003.1234;31719 R003.1235;31818 R003.1236;31881 R003.1237;31818 R003.1238;31881 R003.1239;31971 R003.1240;32020 R003.1241"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05901 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-55345) 33554432, degreeTerms% "05901 1;05904 -1;16490 -1;17258 -1;18565 -2;19359 -2;22618 -1;23185 -1;24299 -1;24372 -2;26783 -2;26916 -4;30784 -1;30836 -2;22403 -1;26225 -2;30374 -1;31679 -1;31719 -1;31818 -2;31881 -2;31971 -1;32020 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05904 R003.1209;16490 R003.1210;17258 R003.1211;18565 R003.1212;19359 R003.1213;18565 R003.1214;19359 R003.1215;22618 R003.1216;23185 R003.1217;22403 R003.1218;24372 R003.1219;26225 R003.1220;26916 R003.1221;26225 R003.1222;26916 R003.1223;30374 R003.1224;30836 R003.1225;24299 R003.1226;24372 R003.1227;26783 R003.1228;26916 R003.1229;26783 R003.1230;26916 R003.1231;30784 R003.1232;30836 R003.1233;31679 R003.1234;31719 R003.1235;31818 R003.1236;31881 R003.1237;31818 R003.1238;31881 R003.1239;31971 R003.1240;32020 R003.1241"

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
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05901 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1137) 2097152, degreeTerms% "05901 1;05903 -1;18378 -1;18565 -2;19359 -1;22503 -1;22618 -2;23185 -1;26035 -2;26225 -2;26783 -2;26916 -2;30331 -2;30374 -2;30784 -2;30836 -2;31752 -1;31818 -2;31881 -1;31917 -1;31971 -2;32020 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05903 R003.1242;18378 R003.1243;18565 R003.1212;18565 R003.1244;19359 R003.1213;22503 R003.1245;22618 R003.1216;22618 R003.1246;23185 R003.1217;26035 R003.1247;26225 R003.1220;26783 R003.1248;26916 R003.1221;30331 R003.1249;30374 R003.1224;30784 R003.1250;30836 R003.1225;26035 R003.1251;26783 R003.1228;26225 R003.1252;26916 R003.1229;30331 R003.1253;30784 R003.1232;30374 R003.1254;30836 R003.1233;31752 R003.1255;31818 R003.1236;31818 R003.1256;31881 R003.1237;31917 R003.1257;31971 R003.1240;31971 R003.1258;32020 R003.1241"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1137) 2097152, degreeTerms% "05901 1;05903 -1;18378 -1;18565 -2;19359 -1;22503 -1;22618 -2;23185 -1;26035 -2;26225 -2;26783 -2;26916 -2;30331 -2;30374 -2;30784 -2;30836 -2;31752 -1;31818 -2;31881 -1;31917 -1;31971 -2;32020 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05901 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (102359) 16777216, degreeTerms% "05901 1;05902 -1;21964 -1;22403 -1;24299 -1;24372 -1;26035 -2;26225 -2;26783 -2;26916 -2;30331 -1;30374 -1;30784 -1;30836 -1;31638 -1;31679 -2;31719 -1;31752 -2;31818 -4;31881 -2;31917 -1;31971 -2;32020 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05902 R003.1209;21964 R003.1259;22403 R003.1218;24299 R003.1260;24372 R003.1219;26035 R003.1247;26225 R003.1220;26783 R003.1248;26916 R003.1221;26035 R003.1261;26225 R003.1222;26783 R003.1262;26916 R003.1223;30331 R003.1249;30374 R003.1224;30784 R003.1250;30836 R003.1225;31638 R003.1263;31679 R003.1234;31679 R003.1264;31719 R003.1235;31752 R003.1255;31818 R003.1236;31818 R003.1256;31881 R003.1237;31752 R003.1265;31818 R003.1238;31818 R003.1266;31881 R003.1239;31917 R003.1257;31971 R003.1240;31971 R003.1258;32020 R003.1241"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05901 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (102359) 16777216, degreeTerms% "05901 1;05902 -1;21964 -1;24299 -1;22403 -1;24372 -1;26035 -2;26783 -2;26225 -2;26916 -2;30331 -1;30784 -1;30374 -1;30836 -1;31638 -1;31679 -2;31719 -1;31752 -2;31818 -4;31881 -2;31917 -1;31971 -2;32020 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05902 R003.1209;21964 R003.1259;22403 R003.1218;24299 R003.1260;24372 R003.1219;26035 R003.1247;26225 R003.1220;26783 R003.1248;26916 R003.1221;26035 R003.1261;26225 R003.1222;26783 R003.1262;26916 R003.1223;30331 R003.1249;30374 R003.1224;30784 R003.1250;30836 R003.1225;31638 R003.1263;31679 R003.1234;31679 R003.1264;31719 R003.1235;31752 R003.1255;31818 R003.1236;31818 R003.1256;31881 R003.1237;31752 R003.1265;31818 R003.1238;31818 R003.1266;31881 R003.1239;31917 R003.1257;31971 R003.1240;31971 R003.1258;32020 R003.1241"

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
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00684 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-401101) 67108864, degreeTerms% "00684 1;00688 -1;02289 -1;03354 -1;03283 -1;03650 -1;03352 -1;03716 -1;03649 -1;03764 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00688 P001.0480;02289 P003.1012;03283 P000.0174;03352 P003.1013;03649 P000.0281;03354 P003.1014;03650 P003.1015;03716 P003.1016;03764 P003.1070"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00684 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-582627) 67108864, degreeTerms% "00684 1;00685 -1;02402 -1;03354 -1;03348 -1;03650 -1;03517 -1;03716 -1;03710 -1;03764 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00685 P001.0480;02402 P003.1056;03348 P003.1020;03354 P003.1014;03650 P003.1015;03517 P003.1023;03710 P003.1021;03716 P003.1016;03764 P003.1070"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00684 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-11205) 2097152, degreeTerms% "00684 1;00691 -1;02285 -1;03283 -1;03348 -1;03650 -1;03343 -1;03649 -1;03710 -1;03764 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00691 P001.0480;02285 P003.1018;03283 P000.0174;03343 P003.1019;03649 P000.0281;03348 P003.1020;03650 P003.1015;03710 P003.1021;03764 P003.1070"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00684 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-424091) 33554432, degreeTerms% "00684 1;00686 -1;02396 -1;03352 -1;03517 -1;03716 -1;03343 -1;03649 -1;03710 -1;03764 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00686 P001.0480;02396 P003.1022;03343 P003.1019;03352 P003.1013;03649 P000.0281;03517 P003.1023;03710 P003.1021;03716 P003.1016;03764 P003.1070"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02394 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-298031) 67108864, degreeTerms% "02394 1;02397 -1;05911 -1;06971 -1;09032 -1;09459 -1;09053 -1;09473 -1;12202 -1;12274 -1;13061 -1;13367 -1;14028 -1;14304 -1;14042 -1;14318 -1;14392 -1;14484 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02397 P003.1018;05911 P003.1072;06971 P003.1026;09032 P003.1041;09459 P003.1027;09053 P003.1050;09473 P003.1030;12202 P003.1043;12274 P003.1031;13061 P003.1061;13367 P003.1034;14028 P003.1045;14304 P003.1035;14042 P003.1052;14318 P003.1038;14392 P003.1047;14484 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02394 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-331809) 67108864, degreeTerms% "02394 1;02402 -1;04687 -1;06971 -1;06970 -1;09459 -1;07008 -1;09473 -1;09471 -1;12274 -1;12509 -1;13367 -1;13366 -1;14304 -1;13385 -1;14318 -1;14316 -1;14484 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02402 P003.1018;04687 P003.1024;06970 P003.1025;06971 P003.1026;09459 P003.1027;07008 P003.1028;09471 P003.1029;09473 P003.1030;12274 P003.1031;12509 P003.1032;13366 P003.1033;13367 P003.1034;14304 P003.1035;13385 P003.1036;14316 P003.1037;14318 P003.1038;14484 P003.1039"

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
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02394 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (4401) 67108864, degreeTerms% "02394 1;02398 -1;05909 -1;09032 -1;06970 -1;09459 -1;09051 -1;12202 -1;09471 -1;12274 -1;13058 -1;14028 -1;13366 -1;14304 -1;14040 -1;14392 -1;14316 -1;14484 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02398 P003.1018;05909 P003.1060;06970 P003.1025;09032 P003.1041;09459 P003.1027;09051 P003.1042;09471 P003.1029;12202 P003.1043;12274 P003.1031;13058 P003.1044;13366 P003.1033;14028 P003.1045;14304 P003.1035;14040 P003.1046;14316 P003.1037;14392 P003.1047;14484 P003.1039"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02394 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-174583) 16777216, degreeTerms% "02394 1;02396 -1;05966 -1;09053 -1;07008 -1;09473 -1;09051 -1;12202 -1;09471 -1;12274 -1;13137 -1;14042 -1;13385 -1;14318 -1;14040 -1;14392 -1;14316 -1;14484 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02396 P003.1018;05966 P003.1059;07008 P003.1028;09051 P003.1042;09471 P003.1029;09053 P003.1050;09473 P003.1030;12202 P003.1043;12274 P003.1031;13137 P003.1071;13385 P003.1036;14040 P003.1046;14316 P003.1037;14042 P003.1052;14318 P003.1038;14392 P003.1047;14484 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02394 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-277499) 67108864, degreeTerms% "02394 1;02395 -1;12010 -1;13061 -1;12509 -1;13367 -1;13058 -1;14028 -1;13366 -1;14304 -1;13137 -1;14042 -1;13385 -1;14318 -1;14040 -1;14392 -1;14316 -1;14484 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02395 P003.1018;12010 P003.1053;12509 P003.1032;13058 P003.1044;13366 P003.1033;13061 P003.1061;13367 P003.1034;14028 P003.1045;14304 P003.1035;13137 P003.1071;13385 P003.1036;14040 P003.1046;14316 P003.1037;14042 P003.1052;14318 P003.1038;14392 P003.1047;14484 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02279 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-185453) 16777216, degreeTerms% "02279 1;02289 -1;04644 -1;06860 -1;06814 -1;09361 -1;06858 -1;09406 -1;09360 -1;12237 -1;12473 -1;13237 -1;13191 -1;14105 -1;13235 -1;14174 -1;14104 -1;14421 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02289 P003.1018;04644 P003.1024;06814 P003.1025;06858 P003.1026;09360 R003.1277;06860 P003.1028;09361 P003.1029;09406 P003.1030;12237 R003.1278;12473 P003.1032;13191 P003.1033;13235 P003.1034;14104 P003.1035;13237 P003.1036;14105 P003.1037;14174 P003.1038;14421 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02279 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (95657) 16777216, degreeTerms% "02279 1;02281 -1;05910 -1;06860 -1;08912 -1;09361 -1;08974 -1;09406 -1;12140 -1;12237 -1;13059 -1;13237 -1;13829 -1;14105 -1;13898 -1;14174 -1;14329 -1;14421 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02281 P003.1018;05910 P003.1059;06860 P003.1028;08912 P003.1042;09361 P003.1029;08974 P003.1050;09406 P003.1030;12140 P003.1043;12237 R003.1278;13059 P003.1054;13237 P003.1036;13829 P003.1046;14105 P003.1037;13898 P003.1052;14174 P003.1038;14329 P003.1047;14421 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02279 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (10091) 16777216, degreeTerms% "02279 1;02285 -1;05886 -1;06814 -1;08912 -1;09361 -1;08911 -1;09360 -1;12140 -1;12237 -1;13032 -1;13191 -1;13829 -1;14105 -1;13828 -1;14104 -1;14329 -1;14421 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02285 P003.1018;05886 P003.1040;06814 P003.1025;08911 P003.1041;09360 R003.1277;08912 P003.1042;09361 P003.1029;12140 P003.1043;12237 R003.1278;13032 P003.1044;13191 P003.1033;13828 P003.1045;14104 P003.1035;13829 P003.1046;14105 P003.1037;14329 P003.1047;14421 P003.1039"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02279 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-961119) 33554432, degreeTerms% "02279 1;02282 -1;05908 -1;06858 -1;08974 -1;09406 -1;08911 -1;09360 -1;12140 -1;12237 -1;13057 -1;13235 -1;13898 -1;14174 -1;13828 -1;14104 -1;14329 -1;14421 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02282 P003.1018;05908 P003.1049;06858 P003.1026;08911 P003.1041;09360 R003.1277;08974 P003.1050;09406 P003.1030;12140 P003.1043;12237 R003.1278;13057 P003.1051;13235 P003.1034;13828 P003.1045;14104 P003.1035;13898 P003.1052;14174 P003.1038;14329 P003.1047;14421 P003.1039"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02279 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (150611) 67108864, degreeTerms% "02279 1;02280 -1;11984 -1;12473 -1;13059 -1;13237 -1;13032 -1;13191 -1;13829 -1;14105 -1;13057 -1;13235 -1;13898 -1;14174 -1;13828 -1;14104 -1;14329 -1;14421 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02280 P003.1018;11984 P003.1053;12473 P003.1032;13032 P003.1044;13191 P003.1033;13057 P003.1051;13235 P003.1034;13828 P003.1045;14104 P003.1035;13059 P003.1054;13237 P003.1036;13829 P003.1046;14105 P003.1037;13898 P003.1052;14174 P003.1038;14329 P003.1047;14421 P003.1039"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05905 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (8653) 67108864, degreeTerms% "05905 1;05911 -1;16491 -1;17259 -1;18567 -1;19360 -1;18576 -1;19367 -1;22620 -1;23186 -1;22404 -1;24381 -1;26227 -1;26928 -1;26246 -1;26938 -1;30375 -1;30837 -1;24318 -1;24401 -1;26818 -1;26962 -1;26824 -1;26968 -1;30809 -1;30854 -1;31680 -1;31720 -1;31819 -1;31882 -1;31826 -1;31889 -1;31972 -1;32021 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05911 R003.1267;16491 R003.1210;17259 R003.1211;18567 R003.1212;19360 R003.1213;18576 R003.1214;19367 R003.1215;22620 R003.1216;23186 R003.1217;22404 R003.1218;24381 R003.1219;26227 R003.1220;26928 R003.1221;26246 R003.1222;26938 R003.1223;30375 R003.1224;30837 R003.1225;24318 R003.1226;24401 R003.1227;26818 R003.1228;26962 R003.1229;26824 R003.1230;26968 R003.1231;30809 R003.1232;30854 R003.1233;31680 R003.1234;31720 R003.1235;31819 R003.1236;31882 R003.1237;31826 R003.1238;31889 R003.1239;31972 R003.1240;32021 R003.1241"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05905 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (26597) 4194304, degreeTerms% "05905 1;05910 -1;16503 -1;17259 -1;18597 -1;19360 -1;18602 -1;19367 -1;22641 -1;23186 -1;24300 -1;24381 -1;26784 -1;26928 -1;26794 -1;26938 -1;30785 -1;30837 -1;22431 -1;24401 -1;26261 -1;26962 -1;26272 -1;26968 -1;30386 -1;30854 -1;31691 -1;31720 -1;31837 -1;31882 -1;31841 -1;31889 -1;31983 -1;32021 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05910 R003.1267;16503 R003.1268;17259 R003.1211;18597 R003.1244;19360 R003.1213;18602 R003.1269;19367 R003.1215;22641 R003.1246;23186 R003.1217;24300 R003.1260;24381 R003.1219;26784 R003.1248;26928 R003.1221;26794 R003.1262;26938 R003.1223;30785 R003.1250;30837 R003.1225;22431 R003.1270;24401 R003.1227;26261 R003.1252;26962 R003.1229;26272 R003.1271;26968 R003.1231;30386 R003.1254;30854 R003.1233;31691 R003.1264;31720 R003.1235;31837 R003.1256;31882 R003.1237;31841 R003.1266;31889 R003.1239;31983 R003.1258;32021 R003.1241"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05905 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (274625) 67108864, degreeTerms% "05905 1;05909 -1;18374 -1;18567 -1;18597 -1;19360 -1;22505 -1;22620 -1;22641 -1;23186 -1;26027 -1;26227 -1;26784 -1;26928 -1;30332 -1;30375 -1;30785 -1;30837 -1;26048 -1;26818 -1;26261 -1;26962 -1;30348 -1;30809 -1;30386 -1;30854 -1;31753 -1;31819 -1;31837 -1;31882 -1;31918 -1;31972 -1;31983 -1;32021 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05909 R003.1267;18374 R003.1279;18567 R003.1212;18597 R003.1244;19360 R003.1213;22505 R003.1245;22620 R003.1216;22641 R003.1246;23186 R003.1217;26027 R004.1280;26227 R003.1220;26784 R003.1248;26928 R003.1221;30332 R003.1249;30375 R003.1224;30785 R003.1250;30837 R003.1225;26048 R003.1251;26818 R003.1228;26261 R003.1252;26962 R003.1229;30348 R003.1253;30809 R003.1232;30386 R003.1254;30854 R003.1233;31753 R003.1255;31819 R003.1236;31837 R003.1256;31882 R003.1237;31918 R003.1257;31972 R003.1240;31983 R003.1258;32021 R003.1241"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05905 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-124359) 33554432, degreeTerms% "05905 1;05908 -1;18380 -1;18576 -1;18602 -1;19367 -1;22505 -1;22620 -1;22641 -1;23186 -1;26037 -1;26246 -1;26794 -1;26938 -1;30332 -1;30375 -1;30785 -1;30837 -1;26057 -1;26824 -1;26272 -1;26968 -1;30348 -1;30809 -1;30386 -1;30854 -1;31760 -1;31826 -1;31841 -1;31889 -1;31918 -1;31972 -1;31983 -1;32021 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05908 R003.1267;18380 R003.1272;18576 R003.1214;18602 R003.1269;19367 R003.1215;22505 R003.1245;22620 R003.1216;22641 R003.1246;23186 R003.1217;26037 R003.1261;26246 R003.1222;26794 R003.1262;26938 R003.1223;30332 R003.1249;30375 R003.1224;30785 R003.1250;30837 R003.1225;26057 R003.1273;26824 R003.1230;26272 R003.1271;26968 R003.1231;30348 R003.1253;30809 R003.1232;30386 R003.1254;30854 R003.1233;31760 R003.1265;31826 R003.1238;31841 R003.1266;31889 R003.1239;31918 R003.1257;31972 R003.1240;31983 R003.1258;32021 R003.1241"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05905 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-43951) 67108864, degreeTerms% "05905 1;05907 -1;21965 -1;22404 -1;24300 -1;24381 -1;26027 -1;26227 -1;26784 -1;26928 -1;26037 -1;26246 -1;26794 -1;26938 -1;30332 -1;30375 -1;30785 -1;30837 -1;31639 -1;31680 -1;31691 -1;31720 -1;31753 -1;31819 -1;31837 -1;31882 -1;31760 -1;31826 -1;31841 -1;31889 -1;31918 -1;31972 -1;31983 -1;32021 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05907 R003.1267;21965 R003.1259;22404 R003.1218;24300 R003.1260;24381 R003.1219;26027 R004.1280;26227 R003.1220;26784 R003.1248;26928 R003.1221;26037 R003.1261;26246 R003.1222;26794 R003.1262;26938 R003.1223;30332 R003.1249;30375 R003.1224;30785 R003.1250;30837 R003.1225;31639 R003.1263;31680 R003.1234;31691 R003.1264;31720 R003.1235;31753 R003.1255;31819 R003.1236;31837 R003.1256;31882 R003.1237;31760 R003.1265;31826 R003.1238;31841 R003.1266;31889 R003.1239;31918 R003.1257;31972 R003.1240;31983 R003.1258;32021 R003.1241"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05905 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-417579) 33554432, degreeTerms% "05905 1;05906 -1;21985 -1;24318 -1;22431 -1;24401 -1;26048 -1;26818 -1;26261 -1;26962 -1;26057 -1;26824 -1;26272 -1;26968 -1;30348 -1;30809 -1;30386 -1;30854 -1;31639 -1;31680 -1;31691 -1;31720 -1;31753 -1;31819 -1;31837 -1;31882 -1;31760 -1;31826 -1;31841 -1;31889 -1;31918 -1;31972 -1;31983 -1;32021 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05906 R003.1267;21985 R003.1274;24318 R003.1226;22431 R003.1270;24401 R003.1227;26048 R003.1251;26818 R003.1228;26261 R003.1252;26962 R003.1229;26057 R003.1273;26824 R003.1230;26272 R003.1271;26968 R003.1231;30348 R003.1253;30809 R003.1232;30386 R003.1254;30854 R003.1233;31639 R003.1263;31680 R003.1234;31691 R003.1264;31720 R003.1235;31753 R003.1255;31819 R003.1236;31837 R003.1256;31882 R003.1237;31760 R003.1265;31826 R003.1238;31841 R003.1266;31889 R003.1239;31918 R003.1257;31972 R003.1240;31983 R003.1258;32021 R003.1241"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00707 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-25223) 67108864, degreeTerms% "00707 1;00714 -1;02305 -1;03370 -1;03303 -2;03683 -2;03662 -1;03776 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00714 P001.0480;02305 P003.1018;03303 P000.0174;03303 P003.1019;03662 P000.0281;03370 P003.1020;03683 P003.1015;03683 P003.1021;03776 P003.1070"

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
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00707 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-518947) 33554432, degreeTerms% "00707 1;00708 -1;02418 -1;03370 -1;03456 -2;03683 -2;03738 -1;03776 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00708 P001.0480;02418 P003.1056;03370 P003.1020;03456 P003.1014;03683 P003.1015;03456 P003.1023;03683 P003.1021;03738 P003.1016;03776 P003.1070"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00707 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1868219) 67108864, degreeTerms% "00707 1;00710 -1;02336 -1;03303 -1;03456 -1;03683 -1;03401 -1;03662 -1;03738 -1;03776 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00710 P003.1055;02336 P003.1012;03303 P000.0174;03401 P003.1013;03662 P000.0281;03456 P003.1014;03683 P003.1015;03738 P003.1016;03776 P003.1070"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00707 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1868219) 67108864, degreeTerms% "00707 1;00710 -1;02336 -1;03303 -1;03456 -1;03683 -1;03401 -1;03662 -1;03738 -1;03776 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00710 P003.1055;02336 P003.1012;03303 P000.0174;03401 P003.1013;03662 P000.0281;03456 P003.1014;03683 P003.1015;03738 P003.1016;03776 P003.1070"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02411 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-404519) 33554432, degreeTerms% "02411 1;02414 -1;05917 -1;06977 -1;09039 -2;09466 -2;12208 -1;12280 -1;13067 -1;13373 -1;14035 -2;14311 -2;14397 -1;14489 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02414 P003.1018;05917 P003.1060;06977 P003.1025;09039 P003.1041;09466 P003.1027;09039 P003.1042;09466 P003.1029;12208 P003.1043;12280 P003.1031;13067 P003.1044;13373 P003.1033;14035 P003.1045;14311 P003.1035;14035 P003.1046;14311 P003.1037;14397 P003.1047;14489 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02411 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-868027) 67108864, degreeTerms% "02411 1;02418 -1;04692 -1;06977 -1;06990 -2;09466 -2;09484 -1;12280 -1;12514 -1;13373 -1;13379 -2;14311 -2;14323 -1;14489 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02418 P003.1018;04692 P003.1024;06977 P003.1025;06990 P003.1026;09466 P003.1027;06990 P003.1028;09466 P003.1029;09484 P003.1030;12280 P003.1031;12514 P003.1032;13373 P003.1033;13379 P003.1034;14311 P003.1035;13379 P003.1036;14311 P003.1037;14323 P003.1038;14489 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02411 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-531913) 67108864, degreeTerms% "02411 1;02413 -1;05945 -1;09039 -1;06990 -1;09466 -1;09065 -1;12208 -1;09484 -1;12280 -1;13101 -1;14035 -1;13379 -1;14311 -1;14047 -1;14397 -1;14323 -1;14489 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02413 P003.1048;05945 P003.1072;06990 P003.1026;09039 P003.1041;09466 P003.1027;09065 P003.1050;09484 P003.1030;12208 P003.1043;12280 P003.1031;13101 P003.1061;13379 P003.1034;14035 P003.1045;14311 P003.1035;14047 P003.1052;14323 P003.1038;14397 P003.1047;14489 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-531913) 67108864, degreeTerms% "02411 1;02413 -1;05945 -1;09039 -1;06990 -1;09466 -1;09065 -1;12208 -1;09484 -1;12280 -1;13101 -1;14035 -1;13379 -1;14311 -1;14047 -1;14397 -1;14323 -1;14489 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02411 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1731909) 67108864, degreeTerms% "02411 1;02412 -1;12016 -1;13067 -1;12514 -1;13373 -1;13101 -2;14035 -2;13379 -2;14311 -2;14047 -1;14397 -1;14323 -1;14489 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02412 P003.1018;12016 P003.1053;12514 P003.1032;13067 P003.1044;13373 P003.1033;13101 P003.1061;13379 P003.1034;14035 P003.1045;14311 P003.1035;13101 P003.1071;13379 P003.1036;14035 P003.1046;14311 P003.1037;14047 P003.1052;14323 P003.1038;14397 P003.1047;14489 P003.1039"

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
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02295 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1147361) 67108864, degreeTerms% "02295 1;02305 -1;04649 -1;06866 -1;06820 -2;09373 -2;09366 -1;12242 -1;12478 -1;13243 -1;13197 -2;14118 -2;14111 -1;14427 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02305 P003.1018;04649 P003.1024;06820 P003.1025;06820 P003.1026;09366 R003.1277;06866 P003.1028;09373 P003.1029;09373 P003.1030;12242 R003.1278;12478 P003.1032;13197 P003.1033;13197 P003.1034;14111 P003.1035;13243 P003.1036;14118 P003.1037;14118 P003.1038;14427 P003.1039"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02295 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-268879) 67108864, degreeTerms% "02295 1;02297 -1;05916 -1;06866 -1;08925 -2;09373 -2;12146 -1;12242 -1;13065 -1;13243 -1;13842 -2;14118 -2;14335 -1;14427 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02297 P003.1018;05916 P003.1059;06866 P003.1028;08925 P003.1042;09373 P003.1029;08925 P003.1050;09373 P003.1030;12146 P003.1043;12242 R003.1278;13065 P003.1054;13243 P003.1036;13842 P003.1046;14118 P003.1037;13842 P003.1052;14118 P003.1038;14335 P003.1047;14427 P003.1039"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02295 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-54969) 16777216, degreeTerms% "02295 1;02300 -1;05891 -1;06820 -1;08925 -1;09373 -1;08918 -1;09366 -1;12146 -1;12242 -1;13036 -1;13197 -1;13842 -1;14118 -1;13835 -1;14111 -1;14335 -1;14427 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02300 P003.1057;05891 P003.1040;06820 P003.1025;08918 P003.1041;09366 R003.1277;08925 P003.1042;09373 P003.1029;12146 P003.1043;12242 R003.1278;13036 P003.1058;13197 P003.1033;13835 P003.1045;14111 P003.1035;13842 P003.1046;14118 P003.1037;14335 P003.1047;14427 P003.1039"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-54969) 16777216, degreeTerms% "02295 1;02300 -1;05891 -1;06820 -1;08925 -1;09373 -1;08918 -1;09366 -1;12146 -1;12242 -1;13036 -1;13197 -1;13842 -1;14118 -1;13835 -1;14111 -1;14335 -1;14427 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02295 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-362069) 33554432, degreeTerms% "02295 1;02296 -1;11990 -1;12478 -1;13065 -1;13243 -1;13036 -2;13197 -2;13842 -2;14118 -2;13835 -1;14111 -1;14335 -1;14427 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02296 P003.1018;11990 P003.1053;12478 P003.1032;13036 P003.1058;13197 P003.1033;13036 P003.1051;13197 P003.1034;13835 P003.1045;14111 P003.1035;13065 P003.1054;13243 P003.1036;13842 P003.1046;14118 P003.1037;13842 P003.1052;14118 P003.1038;14335 P003.1047;14427 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05912 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-231255) 33554432, degreeTerms% "05912 1;05917 -1;16492 -1;17260 -1;18568 -2;19361 -2;22621 -1;23187 -1;22405 -1;24382 -1;26229 -2;26929 -2;30376 -1;30838 -1;24319 -1;24402 -1;26819 -2;26963 -2;30810 -1;30855 -1;31681 -1;31721 -1;31820 -2;31883 -2;31973 -1;32022 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05917 R003.1267;16492 R003.1210;17260 R003.1211;18568 R003.1212;19361 R003.1213;18568 R003.1214;19361 R003.1215;22621 R003.1216;23187 R003.1217;22405 R003.1218;24382 R003.1219;26229 R003.1220;26929 R003.1221;26229 R003.1222;26929 R003.1223;30376 R003.1224;30838 R003.1225;24319 R003.1226;24402 R003.1227;26819 R003.1228;26963 R003.1229;26819 R003.1230;26963 R003.1231;30810 R003.1232;30855 R003.1233;31681 R003.1234;31721 R003.1235;31820 R003.1236;31883 R003.1237;31820 R003.1238;31883 R003.1239;31973 R003.1240;32022 R003.1241"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05912 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-431465) 67108864, degreeTerms% "05912 1;05916 -1;16504 -1;17260 -1;18598 -2;19361 -2;22642 -1;23187 -1;24301 -1;24382 -1;26785 -2;26929 -2;30786 -1;30838 -1;22432 -1;24402 -1;26263 -2;26963 -2;30387 -1;30855 -1;31692 -1;31721 -1;31838 -2;31883 -2;31984 -1;32022 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05916 R003.1267;16504 R003.1268;17260 R003.1211;18598 R003.1244;19361 R003.1213;18598 R003.1269;19361 R003.1215;22642 R003.1246;23187 R003.1217;24301 R003.1260;24382 R003.1219;26785 R003.1248;26929 R003.1221;26785 R003.1262;26929 R003.1223;30786 R003.1250;30838 R003.1225;22432 R003.1270;24402 R003.1227;26263 R003.1252;26963 R003.1229;26263 R003.1271;26963 R003.1231;30387 R003.1254;30855 R003.1233;31692 R003.1264;31721 R003.1235;31838 R003.1256;31883 R003.1237;31838 R003.1266;31883 R003.1239;31984 R003.1258;32022 R003.1241"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05912 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (27303) 33554432, degreeTerms% "05912 1;05915 -1;18376 -1;18568 -1;18598 -1;19361 -1;22506 -1;22621 -1;22642 -1;23187 -1;26029 -1;26229 -1;26785 -1;26929 -1;30333 -1;30376 -1;30786 -1;30838 -1;26050 -1;26819 -1;26263 -1;26963 -1;30349 -1;30810 -1;30387 -1;30855 -1;31754 -1;31820 -1;31838 -1;31883 -1;31919 -1;31973 -1;31984 -1;32022 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05915 R003.1275;18376 R003.1279;18568 R003.1212;18598 R003.1244;19361 R003.1213;22506 R003.1245;22621 R003.1216;22642 R003.1246;23187 R003.1217;26029 R004.1280;26229 R003.1220;26785 R003.1248;26929 R003.1221;30333 R003.1249;30376 R003.1224;30786 R003.1250;30838 R003.1225;26050 R003.1251;26819 R003.1228;26263 R003.1252;26963 R003.1229;30349 R003.1253;30810 R003.1232;30387 R003.1254;30855 R003.1233;31754 R003.1255;31820 R003.1236;31838 R003.1256;31883 R003.1237;31919 R003.1257;31973 R003.1240;31984 R003.1258;32022 R003.1241"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (27303) 33554432, degreeTerms% "05912 1;05915 -1;18376 -1;18568 -1;18598 -1;19361 -1;22506 -1;22621 -1;22642 -1;23187 -1;26029 -1;26229 -1;26785 -1;26929 -1;30333 -1;30376 -1;30786 -1;30838 -1;26050 -1;26819 -1;26263 -1;26963 -1;30349 -1;30810 -1;30387 -1;30855 -1;31754 -1;31820 -1;31838 -1;31883 -1;31919 -1;31973 -1;31984 -1;32022 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨759, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05912 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-154505) 16777216, degreeTerms% "05912 1;05914 -1;21966 -1;22405 -1;24301 -1;24382 -1;26029 -2;26229 -2;26785 -2;26929 -2;30333 -1;30376 -1;30786 -1;30838 -1;31640 -1;31681 -1;31692 -1;31721 -1;31754 -2;31820 -2;31838 -2;31883 -2;31919 -1;31973 -1;31984 -1;32022 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05914 R003.1267;21966 R003.1259;22405 R003.1218;24301 R003.1260;24382 R003.1219;26029 R004.1280;26229 R003.1220;26785 R003.1248;26929 R003.1221;26029 R004.1281;26229 R003.1222;26785 R003.1262;26929 R003.1223;30333 R003.1249;30376 R003.1224;30786 R003.1250;30838 R003.1225;31640 R003.1263;31681 R003.1234;31692 R003.1264;31721 R003.1235;31754 R003.1255;31820 R003.1236;31838 R003.1256;31883 R003.1237;31754 R003.1265;31820 R003.1238;31838 R003.1266;31883 R003.1239;31919 R003.1257;31973 R003.1240;31984 R003.1258;32022 R003.1241"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06512
end
