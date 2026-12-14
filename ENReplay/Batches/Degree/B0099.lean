module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R003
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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05841 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-361263) 67108864, degreeTerms% "05841 1;05843 -1;17959 -1;18525 -2;19345 -1;22486 -1;22582 -2;23172 -1;25997 -2;26184 -2;26732 -2;26864 -2;30305 -2;30338 -2;30752 -2;30792 -2;31400 -1;31455 -2;31509 -1;31533 -1;31577 -2;31619 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05843 R003.1193;17959 R003.1185;18525 R003.1133;18525 R003.1163;19345 R003.1134;22486 R003.1178;22582 R003.1135;22582 R003.1164;23172 R003.1136;25997 R003.1186;26184 R003.1141;26732 R003.1167;26864 R003.1142;30305 R003.1180;30338 R003.1143;30752 R003.1168;30792 R003.1144;25997 R003.1187;26732 R003.1149;26184 R003.1171;26864 R003.1150;30305 R003.1182;30752 R003.1151;30338 R003.1172;30792 R003.1152;31400 R003.1188;31455 R003.1157;31455 R003.1175;31509 R003.1158;31533 R003.1184;31577 R003.1159;31577 R003.1176;31619 R003.1160"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05841 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1397283) 67108864, degreeTerms% "05841 1;05842 -1;21908 -1;22332 -1;24272 -1;24337 -1;25985 -1;26165 -1;26722 -1;26854 -1;25997 -1;26184 -1;26732 -1;26864 -1;30305 -1;30338 -1;30752 -1;30792 -1;31302 -1;31334 -2;31368 -1;31394 -1;31448 -2;31503 -1;31400 -1;31455 -2;31509 -1;31533 -1;31577 -2;31619 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05842 R003.1193;21908 R003.1189;22332 R003.1137;24272 R003.1165;24337 R003.1138;25985 R003.1179;26165 R003.1139;26722 R003.1166;26854 R003.1140;25997 R003.1186;26184 R003.1141;26732 R003.1167;26864 R003.1142;30305 R003.1180;30338 R003.1143;30752 R003.1168;30792 R003.1144;31302 R003.1190;31334 R003.1153;31334 R003.1173;31368 R003.1154;31394 R003.1183;31448 R003.1155;31448 R003.1174;31503 R003.1156;31400 R003.1188;31455 R003.1157;31455 R003.1175;31509 R003.1158;31533 R003.1184;31577 R003.1159;31577 R003.1176;31619 R003.1160"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05841 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1397283) 67108864, degreeTerms% "05841 1;05842 -1;21908 -1;24272 -1;22332 -1;24337 -1;25985 -1;26722 -1;26165 -1;26854 -1;25997 -1;26732 -1;26184 -1;26864 -1;30305 -1;30752 -1;30338 -1;30792 -1;31302 -1;31334 -2;31368 -1;31394 -1;31448 -2;31503 -1;31400 -1;31455 -2;31509 -1;31533 -1;31577 -2;31619 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05842 R003.1193;21908 R003.1189;22332 R003.1137;24272 R003.1165;24337 R003.1138;25985 R003.1179;26165 R003.1139;26722 R003.1166;26854 R003.1140;25997 R003.1186;26184 R003.1141;26732 R003.1167;26864 R003.1142;30305 R003.1180;30338 R003.1143;30752 R003.1168;30792 R003.1144;31302 R003.1190;31334 R003.1153;31334 R003.1173;31368 R003.1154;31394 R003.1183;31448 R003.1155;31448 R003.1174;31503 R003.1156;31400 R003.1188;31455 R003.1157;31455 R003.1175;31509 R003.1158;31533 R003.1184;31577 R003.1159;31577 R003.1176;31619 R003.1160"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00662 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-57091) 4194304, degreeTerms% "00662 1;00663 -1;02145 -1;03175 -1;02915 -1;03595 -2;02970 -1;03429 -1;03749 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00663 P003.1004;02145 P002.0780;02915 P002.0817;02970 P002.0821;03429 P002.0771;03175 P002.0781;03595 P002.0813;03595 P002.0832;03749 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00662 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-57091) 4194304, degreeTerms% "00662 1;00663 -1;02145 -1;03175 -1;02970 -1;03595 -2;02915 -1;03429 -1;03749 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00663 P003.1004;02145 P002.0780;02915 P002.0817;02970 P002.0821;03429 P002.0771;03175 P002.0781;03595 P002.0813;03595 P002.0832;03749 P002.0775"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00662 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-988451) 67108864, degreeTerms% "00662 1;00668 -1;01607 -1;02915 -1;02970 -1;03595 -1;01825 -1;03429 -2;03749 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00668 P003.1004;01607 P002.0776;01825 P002.0769;02915 P002.0817;03429 P002.0771;02970 P002.0820;03429 P002.0831;03595 P002.0813;03749 P002.0775"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00662 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-988451) 67108864, degreeTerms% "00662 1;00668 -1;01607 -1;02970 -1;02915 -1;03595 -1;01825 -1;03429 -2;03749 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00668 P003.1004;01607 P002.0776;01825 P002.0769;02915 P002.0817;03429 P002.0771;02970 P002.0820;03429 P002.0831;03595 P002.0813;03749 P002.0775"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02131 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-5610813) 67108864, degreeTerms% "02131 1;02133 -1;05849 -1;06694 -1;08730 -1;09241 -1;08702 -1;09214 -1;12052 -1;12176 -1;12788 -1;12919 -1;13548 -1;13751 -1;13515 -1;13718 -1;14001 -1;14277 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02133 P003.0966;05849 P003.0995;06694 P003.0971;08702 P003.0985;09214 P003.0972;08730 P003.0992;09241 P003.0973;12052 P003.0986;12176 P003.0974;12788 P003.0996;12919 P003.0979;13515 P003.0989;13718 P003.0980;13548 P003.0994;13751 P003.0981;14001 P003.0990;14277 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02131 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (203101) 8388608, degreeTerms% "02131 1;02145 -1;04592 -1;06694 -1;06490 -1;09241 -1;06455 -1;09214 -1;08965 -1;12176 -1;12403 -1;12919 -1;12698 -1;13751 -1;12665 -1;13718 -1;13437 -1;14277 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02145 P003.0966;04592 P003.0967;06455 P003.0968;06490 P003.0969;08965 P003.0970;06694 P003.0971;09214 P003.0972;09241 P003.0973;12176 P003.0974;12403 P003.0975;12665 P003.0976;12698 P003.0977;13437 P003.0978;12919 P003.0979;13718 P003.0980;13751 P003.0981;14277 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02131 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-295899) 16777216, degreeTerms% "02131 1;02136 -1;05321 -1;08730 -1;06490 -1;09241 -1;07517 -1;12052 -1;08965 -1;12176 -1;09954 -1;13548 -1;12698 -1;13751 -1;11027 -1;14001 -1;13437 -1;14277 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02136 P003.0966;05321 P003.0991;06490 P003.0969;07517 P003.0984;08965 P003.0970;08730 P003.0992;09241 P003.0973;12052 P003.0986;12176 P003.0974;09954 P003.0993;12698 P003.0977;11027 P003.0988;13437 P003.0978;13548 P003.0994;13751 P003.0981;14001 P003.0990;14277 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02131 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-56623) 67108864, degreeTerms% "02131 1;02140 -1;05258 -1;08702 -1;06455 -1;09214 -1;07517 -1;12052 -1;08965 -1;12176 -1;09884 -1;13515 -1;12665 -1;13718 -1;11027 -1;14001 -1;13437 -1;14277 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02140 P003.0966;05258 P003.0983;06455 P003.0968;07517 P003.0984;08965 P003.0970;08702 P003.0985;09214 P003.0972;12052 P003.0986;12176 P003.0974;09884 P003.0987;12665 P003.0976;11027 P003.0988;13437 P003.0978;13515 P003.0989;13718 P003.0980;14001 P003.0990;14277 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02131 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2754955) 33554432, degreeTerms% "02131 1;02132 -1;08638 -1;12788 -1;12403 -1;12919 -1;09954 -1;13548 -1;12698 -1;13751 -1;09884 -1;13515 -1;12665 -1;13718 -1;11027 -1;14001 -1;13437 -1;14277 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02132 P003.0966;08638 P003.0997;12403 P003.0975;09884 P003.0987;12665 P003.0976;09954 P003.0993;12698 P003.0977;11027 P003.0988;13437 P003.0978;12788 P003.0996;12919 P003.0979;13515 P003.0989;13718 P003.0980;13548 P003.0994;13751 P003.0981;14001 P003.0990;14277 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05846 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3917605) 67108864, degreeTerms% "05846 1;05849 -1;16470 -1;17241 -1;18517 -1;19339 -2;18524 -1;22583 -1;23173 -1;22333 -1;24338 -2;26167 -1;26855 -2;26182 -1;26863 -2;30339 -1;30793 -2;24273 -1;26731 -1;26723 -1;30753 -1;31335 -1;31369 -1;31449 -1;31504 -2;31454 -1;31578 -1;31620 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05849 R003.1194;16470 R003.1129;17241 R003.1130;18517 R003.1131;19339 R003.1132;18524 R003.1133;19339 R003.1195;22583 R003.1135;23173 R003.1136;22333 R003.1137;24338 R003.1138;26167 R003.1139;26855 R003.1140;26182 R003.1141;26863 R003.1142;30339 R003.1143;30793 R003.1144;24273 R003.1196;24338 R003.1197;26731 R003.1147;26863 R003.1148;26723 R003.1149;26855 R003.1150;30753 R003.1198;30793 R003.1199;31335 R003.1153;31369 R003.1154;31449 R003.1155;31504 R003.1156;31454 R003.1157;31504 R003.1200;31578 R003.1159;31620 R003.1160"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05846 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3917605) 67108864, degreeTerms% "05846 1;05849 -1;16470 -1;17241 -1;18524 -1;19339 -2;18517 -1;22583 -1;23173 -1;24273 -1;24338 -2;26723 -1;26855 -2;26731 -1;26863 -2;30753 -1;30793 -2;22333 -1;26182 -1;26167 -1;30339 -1;31335 -1;31369 -1;31454 -1;31504 -2;31449 -1;31578 -1;31620 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05849 R003.1194;16470 R003.1129;17241 R003.1130;18517 R003.1131;19339 R003.1132;18524 R003.1133;19339 R003.1195;22583 R003.1135;23173 R003.1136;22333 R003.1137;24338 R003.1138;26167 R003.1139;26855 R003.1140;26182 R003.1141;26863 R003.1142;30339 R003.1143;30793 R003.1144;24273 R003.1196;24338 R003.1197;26731 R003.1147;26863 R003.1148;26723 R003.1149;26855 R003.1150;30753 R003.1198;30793 R003.1199;31335 R003.1153;31369 R003.1154;31449 R003.1155;31504 R003.1156;31454 R003.1157;31504 R003.1200;31578 R003.1159;31620 R003.1160"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05846 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (380215) 67108864, degreeTerms% "05846 1;05848 -1;17948 -1;18517 -1;18524 -1;19339 -1;22487 -1;22583 -2;23173 -1;25989 -1;26167 -1;26723 -1;26855 -1;30306 -2;30339 -2;30753 -2;30793 -2;25993 -1;26731 -1;26182 -1;26863 -1;31395 -1;31449 -1;31454 -1;31504 -1;31534 -1;31578 -2;31620 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05848 R003.1194;17948 R003.1177;18517 R003.1131;18524 R003.1162;19339 R003.1132;22487 R003.1178;22583 R003.1135;22583 R003.1201;23173 R003.1136;25989 R003.1179;26167 R003.1139;26723 R003.1166;26855 R003.1140;30306 R003.1180;30339 R003.1143;30753 R003.1168;30793 R003.1144;25993 R003.1181;26731 R003.1147;26182 R003.1170;26863 R003.1148;30306 R003.1202;30753 R003.1198;30339 R003.1203;30793 R003.1199;31395 R003.1183;31449 R003.1155;31454 R003.1174;31504 R003.1156;31534 R003.1184;31578 R003.1159;31578 R003.1204;31620 R003.1160"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05846 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (380215) 67108864, degreeTerms% "05846 1;05848 -1;17948 -1;18524 -1;18517 -1;19339 -1;22487 -1;22583 -2;23173 -1;25993 -1;26182 -1;26731 -1;26863 -1;30306 -2;30339 -2;30753 -2;30793 -2;25989 -1;26723 -1;26167 -1;26855 -1;31395 -1;31454 -1;31449 -1;31504 -1;31534 -1;31578 -2;31620 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05848 R003.1194;17948 R003.1177;18517 R003.1131;18524 R003.1162;19339 R003.1132;22487 R003.1178;22583 R003.1135;22583 R003.1201;23173 R003.1136;25989 R003.1179;26167 R003.1139;26723 R003.1166;26855 R003.1140;30306 R003.1180;30339 R003.1143;30753 R003.1168;30793 R003.1144;25993 R003.1181;26731 R003.1147;26182 R003.1170;26863 R003.1148;30306 R003.1202;30753 R003.1198;30339 R003.1203;30793 R003.1199;31395 R003.1183;31449 R003.1155;31454 R003.1174;31504 R003.1156;31534 R003.1184;31578 R003.1159;31578 R003.1204;31620 R003.1160"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows06336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05846 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4480571) 67108864, degreeTerms% "05846 1;05847 -1;21909 -1;22333 -1;24273 -1;24338 -1;25989 -1;26167 -1;26723 -1;26855 -1;25993 -1;26182 -1;26731 -1;26863 -1;30306 -1;30339 -1;30753 -1;30793 -1;31303 -1;31335 -2;31369 -1;31395 -2;31449 -2;31454 -2;31504 -2;31534 -1;31578 -2;31620 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05847 R003.1194;21909 R003.1189;22333 R003.1137;24273 R003.1165;24338 R003.1138;25989 R003.1179;26167 R003.1139;26723 R003.1166;26855 R003.1140;25993 R003.1186;26182 R003.1141;26731 R003.1167;26863 R003.1142;30306 R003.1180;30339 R003.1143;30753 R003.1168;30793 R003.1144;31303 R003.1190;31335 R003.1153;31335 R003.1205;31369 R003.1154;31395 R003.1183;31449 R003.1155;31454 R003.1174;31504 R003.1156;31395 R003.1206;31454 R003.1157;31449 R003.1175;31504 R003.1200;31534 R003.1184;31578 R003.1159;31578 R003.1204;31620 R003.1160"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05846 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4480571) 67108864, degreeTerms% "05846 1;05847 -1;21909 -1;24273 -1;22333 -1;24338 -1;25993 -1;26731 -1;26182 -1;26863 -1;25989 -1;26723 -1;26167 -1;26855 -1;30306 -1;30753 -1;30339 -1;30793 -1;31303 -1;31335 -2;31369 -1;31395 -2;31449 -2;31454 -2;31504 -2;31534 -1;31578 -2;31620 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05847 R003.1194;21909 R003.1189;22333 R003.1137;24273 R003.1165;24338 R003.1138;25989 R003.1179;26167 R003.1139;26723 R003.1166;26855 R003.1140;25993 R003.1186;26182 R003.1141;26731 R003.1167;26863 R003.1142;30306 R003.1180;30339 R003.1143;30753 R003.1168;30793 R003.1144;31303 R003.1190;31335 R003.1153;31335 R003.1205;31369 R003.1154;31395 R003.1183;31449 R003.1155;31454 R003.1174;31504 R003.1156;31395 R003.1206;31454 R003.1157;31449 R003.1175;31504 R003.1200;31534 R003.1184;31578 R003.1159;31578 R003.1204;31620 R003.1160"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02184 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2627543) 33554432, degreeTerms% "02184 1;02186 -1;05856 -1;06752 -1;08772 -1;09281 -1;08793 -1;09295 -1;12075 -1;12194 -1;12772 -1;12951 -1;13581 -1;13784 -1;13595 -1;13798 -1;14020 -1;14296 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02186 P003.0966;05856 P003.1006;06752 P003.0971;08772 P003.0985;09281 P003.0972;08793 P003.0992;09295 P003.0973;12075 P003.0986;12194 P003.0974;12772 P003.1003;12951 P003.0979;13581 P003.0989;13784 P003.0980;13595 P003.0994;13798 P003.0981;14020 P003.0990;14296 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02184 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-601379) 67108864, degreeTerms% "02184 1;02198 -1;04616 -1;06752 -1;06567 -1;09281 -1;06581 -1;09295 -1;09023 -1;12194 -1;12367 -1;12951 -1;12725 -1;13784 -1;12730 -1;13798 -1;13455 -1;14296 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02198 P003.0966;04616 P003.0967;06567 P003.0968;06581 P003.0969;09023 P003.0970;06752 P003.0971;09281 P003.0972;09295 P003.0973;12194 P003.0974;12367 P003.0975;12725 P003.0976;12730 P003.0977;13455 P003.0978;12951 P003.0979;13784 P003.0980;13798 P003.0981;14296 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02184 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3950971) 33554432, degreeTerms% "02184 1;02193 -1;05328 -1;08772 -1;06567 -1;09281 -1;07554 -1;12075 -1;09023 -1;12194 -1;09968 -1;13581 -1;12725 -1;13784 -1;11059 -1;14020 -1;13455 -1;14296 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02193 P003.0966;05328 P003.0983;06567 P003.0968;07554 P003.0984;09023 P003.0970;08772 P003.0985;09281 P003.0972;12075 P003.0986;12194 P003.0974;09968 P003.0987;12725 P003.0976;11059 P003.0988;13455 P003.0978;13581 P003.0989;13784 P003.0980;14020 P003.0990;14296 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02184 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-361501) 67108864, degreeTerms% "02184 1;02189 -1;05398 -1;08793 -1;06581 -1;09295 -1;07554 -1;12075 -1;09023 -1;12194 -1;10017 -1;13595 -1;12730 -1;13798 -1;11059 -1;14020 -1;13455 -1;14296 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02189 P003.0966;05398 P003.0991;06581 P003.0969;07554 P003.0984;09023 P003.0970;08793 P003.0992;09295 P003.0973;12075 P003.0986;12194 P003.0974;10017 P003.0993;12730 P003.0977;11059 P003.0988;13455 P003.0978;13595 P003.0994;13798 P003.0981;14020 P003.0990;14296 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02184 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-134303) 2097152, degreeTerms% "02184 1;02185 -1;08565 -1;12772 -1;12367 -1;12951 -1;09968 -1;13581 -1;12725 -1;13784 -1;10017 -1;13595 -1;12730 -1;13798 -1;11059 -1;14020 -1;13455 -1;14296 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02185 P003.0966;08565 P003.0997;12367 P003.0975;09968 P003.0987;12725 P003.0976;10017 P003.0993;12730 P003.0977;11059 P003.0988;13455 P003.0978;12772 P003.1003;12951 P003.0979;13581 P003.0989;13784 P003.0980;13595 P003.0994;13798 P003.0981;14020 P003.0990;14296 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05850 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (463999) 67108864, degreeTerms% "05850 1;05856 -1;16471 -1;17243 -1;18518 -1;19340 -1;18526 -1;19347 -1;22584 -1;23174 -1;22330 -1;24339 -1;26166 -1;26856 -1;26183 -1;26865 -1;30340 -1;30794 -1;24278 -1;24344 -1;26739 -1;26871 -1;26740 -1;26872 -1;30758 -1;30800 -1;31336 -1;31370 -1;31450 -1;31505 -1;31456 -1;31510 -1;31579 -1;31621 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05856 R003.1128;16471 R003.1129;17243 R003.1130;18518 R003.1131;19340 R003.1132;18526 R003.1133;19347 R003.1134;22584 R003.1135;23174 R003.1136;22330 R003.1137;24339 R003.1138;26166 R003.1139;26856 R003.1140;26183 R003.1141;26865 R003.1142;30340 R003.1143;30794 R003.1144;24278 R003.1145;24344 R003.1146;26739 R003.1147;26871 R003.1148;26740 R003.1149;26872 R003.1150;30758 R003.1151;30800 R003.1152;31336 R003.1153;31370 R003.1154;31450 R003.1155;31505 R003.1156;31456 R003.1157;31510 R003.1158;31579 R003.1159;31621 R003.1160"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05850 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-508671) 8388608, degreeTerms% "05850 1;05855 -1;16475 -1;17243 -1;18537 -1;19340 -1;18538 -1;19347 -1;22595 -1;23174 -1;24271 -1;24339 -1;26724 -1;26856 -1;26733 -1;26865 -1;30754 -1;30794 -1;22344 -1;24344 -1;26189 -1;26871 -1;26191 -1;26872 -1;30345 -1;30800 -1;31339 -1;31370 -1;31459 -1;31505 -1;31460 -1;31510 -1;31582 -1;31621 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05855 R003.1128;16475 R003.1161;17243 R003.1130;18537 R003.1162;19340 R003.1132;18538 R003.1163;19347 R003.1134;22595 R003.1164;23174 R003.1136;24271 R003.1165;24339 R003.1138;26724 R003.1166;26856 R003.1140;26733 R003.1167;26865 R003.1142;30754 R003.1168;30794 R003.1144;22344 R003.1169;24344 R003.1146;26189 R003.1170;26871 R003.1148;26191 R003.1171;26872 R003.1150;30345 R003.1172;30800 R003.1152;31339 R003.1173;31370 R003.1154;31459 R003.1174;31505 R003.1156;31460 R003.1175;31510 R003.1158;31582 R003.1176;31621 R003.1160"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05850 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (2478567) 67108864, degreeTerms% "05850 1;05854 -1;17949 -1;18518 -1;18537 -1;19340 -1;22488 -1;22584 -1;22595 -1;23174 -1;25988 -1;26166 -1;26724 -1;26856 -1;30307 -1;30340 -1;30754 -1;30794 -1;26000 -1;26739 -1;26189 -1;26871 -1;30310 -1;30758 -1;30345 -1;30800 -1;31396 -1;31450 -1;31459 -1;31505 -1;31535 -1;31579 -1;31582 -1;31621 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05854 R003.1128;17949 R003.1177;18518 R003.1131;18537 R003.1162;19340 R003.1132;22488 R003.1178;22584 R003.1135;22595 R003.1164;23174 R003.1136;25988 R003.1179;26166 R003.1139;26724 R003.1166;26856 R003.1140;30307 R003.1180;30340 R003.1143;30754 R003.1168;30794 R003.1144;26000 R003.1181;26739 R003.1147;26189 R003.1170;26871 R003.1148;30310 R003.1182;30758 R003.1151;30345 R003.1172;30800 R003.1152;31396 R003.1183;31450 R003.1155;31459 R003.1174;31505 R003.1156;31535 R003.1184;31579 R003.1159;31582 R003.1176;31621 R003.1160"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05850 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-5014093) 67108864, degreeTerms% "05850 1;05853 -1;17960 -1;18526 -1;18538 -1;19347 -1;22488 -1;22584 -1;22595 -1;23174 -1;25996 -1;26183 -1;26733 -1;26865 -1;30307 -1;30340 -1;30754 -1;30794 -1;26004 -1;26740 -1;26191 -1;26872 -1;30310 -1;30758 -1;30345 -1;30800 -1;31401 -1;31456 -1;31460 -1;31510 -1;31535 -1;31579 -1;31582 -1;31621 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05853 R003.1128;17960 R003.1185;18526 R003.1133;18538 R003.1163;19347 R003.1134;22488 R003.1178;22584 R003.1135;22595 R003.1164;23174 R003.1136;25996 R003.1186;26183 R003.1141;26733 R003.1167;26865 R003.1142;30307 R003.1180;30340 R003.1143;30754 R003.1168;30794 R003.1144;26004 R003.1187;26740 R003.1149;26191 R003.1171;26872 R003.1150;30310 R003.1182;30758 R003.1151;30345 R003.1172;30800 R003.1152;31401 R003.1188;31456 R003.1157;31460 R003.1175;31510 R003.1158;31535 R003.1184;31579 R003.1159;31582 R003.1176;31621 R003.1160"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05850 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-282565) 16777216, degreeTerms% "05850 1;05852 -1;21906 -1;22330 -1;24271 -1;24339 -1;25988 -1;26166 -1;26724 -1;26856 -1;25996 -1;26183 -1;26733 -1;26865 -1;30307 -1;30340 -1;30754 -1;30794 -1;31304 -1;31336 -1;31339 -1;31370 -1;31396 -1;31450 -1;31459 -1;31505 -1;31401 -1;31456 -1;31460 -1;31510 -1;31535 -1;31579 -1;31582 -1;31621 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05852 R003.1128;21906 R003.1189;22330 R003.1137;24271 R003.1165;24339 R003.1138;25988 R003.1179;26166 R003.1139;26724 R003.1166;26856 R003.1140;25996 R003.1186;26183 R003.1141;26733 R003.1167;26865 R003.1142;30307 R003.1180;30340 R003.1143;30754 R003.1168;30794 R003.1144;31304 R003.1190;31336 R003.1153;31339 R003.1173;31370 R003.1154;31396 R003.1183;31450 R003.1155;31459 R003.1174;31505 R003.1156;31401 R003.1188;31456 R003.1157;31460 R003.1175;31510 R003.1158;31535 R003.1184;31579 R003.1159;31582 R003.1176;31621 R003.1160"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05850 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-703677) 16777216, degreeTerms% "05850 1;05851 -1;21914 -1;24278 -1;22344 -1;24344 -1;26000 -1;26739 -1;26189 -1;26871 -1;26004 -1;26740 -1;26191 -1;26872 -1;30310 -1;30758 -1;30345 -1;30800 -1;31304 -1;31336 -1;31339 -1;31370 -1;31396 -1;31450 -1;31459 -1;31505 -1;31401 -1;31456 -1;31460 -1;31510 -1;31535 -1;31579 -1;31582 -1;31621 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05851 R003.1128;21914 R003.1191;24278 R003.1145;22344 R003.1169;24344 R003.1146;26000 R003.1181;26739 R003.1147;26189 R003.1170;26871 R003.1148;26004 R003.1187;26740 R003.1149;26191 R003.1171;26872 R003.1150;30310 R003.1182;30758 R003.1151;30345 R003.1172;30800 R003.1152;31304 R003.1190;31336 R003.1153;31339 R003.1173;31370 R003.1154;31396 R003.1183;31450 R003.1155;31459 R003.1174;31505 R003.1156;31401 R003.1188;31456 R003.1157;31460 R003.1175;31510 R003.1158;31535 R003.1184;31579 R003.1159;31582 R003.1176;31621 R003.1160"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00545 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-25315) 8388608, degreeTerms% "00545 1;00548 -1;02103 -1;03216 -1;02811 -1;03552 -1;02868 -1;03565 -1;03293 -1;03669 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00548 P001.0478;02103 P002.0780;02811 P002.0777;02868 P002.0770;03293 P002.0771;03216 P002.0781;03552 P002.0779;03565 P002.0774;03669 P002.0775"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00545 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-263673) 33554432, degreeTerms% "00545 1;00546 -1;02235 -1;03216 -1;02847 -1;03552 -1;02889 -1;03565 -1;03311 -1;03669 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00546 P001.0478;02235 P002.0814;02847 P002.0778;02889 P002.0772;03311 P003.1007;03216 P002.0781;03552 P002.0779;03565 P002.0774;03669 P002.0775"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00545 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (113289) 16777216, degreeTerms% "00545 1;00564 -1;01470 -1;02811 -1;02847 -1;03552 -1;01764 -1;03293 -1;03311 -1;03669 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00564 P001.0478;01470 P002.0776;01764 P002.0909;02811 P002.0777;03293 P002.0771;02847 P002.0778;03311 P003.1007;03552 P002.0779;03669 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00545 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1874903) 67108864, degreeTerms% "00545 1;00554 -1;01507 -1;02868 -1;02889 -1;03565 -1;01764 -1;03293 -1;03311 -1;03669 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00554 P001.0478;01507 P002.0768;01764 P002.0909;02868 P002.0770;03293 P002.0771;02889 P002.0772;03311 P003.1007;03565 P002.0774;03669 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02221 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (49703) 4194304, degreeTerms% "02221 1;02223 -1;05863 -1;06791 -1;08814 -1;09308 -1;08856 -1;09335 -1;12092 -1;12212 -1;12795 -1;13021 -1;13608 -1;13811 -1;13613 -1;13816 -1;14033 -1;14309 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02223 P003.0966;05863 P003.1006;06791 P003.0971;08814 P003.0985;09308 P003.0972;08856 P003.0992;09335 P003.0973;12092 P003.0986;12212 P003.0974;12795 P003.1003;13021 P003.0979;13608 P003.1010;13811 P003.1008;13613 P003.1011;13816 P003.1009;14033 P003.0990;14309 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02221 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (72277) 16777216, degreeTerms% "02221 1;02235 -1;04627 -1;06791 -1;06595 -1;09308 -1;06609 -1;09335 -1;09043 -1;12212 -1;12430 -1;13021 -1;12608 -1;13811 -1;12622 -1;13816 -1;13402 -1;14309 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02235 P003.0966;04627 P003.0967;06595 P003.0968;06609 P003.0969;09043 P003.0970;06791 P003.0971;09308 P003.0972;09335 P003.0973;12212 P003.0974;12430 P003.0975;12608 P003.0976;12622 P003.1002;13402 P003.0978;13021 P003.0979;13811 P003.1008;13816 P003.1009;14309 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02221 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1535) 33554432, degreeTerms% "02221 1;02230 -1;05272 -1;08814 -1;06595 -1;09308 -1;07487 -1;12092 -1;09043 -1;12212 -1;09821 -1;13608 -1;12608 -1;13811 -1;10984 -1;14033 -1;13402 -1;14309 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02230 P003.0966;05272 P003.0983;06595 P003.0968;07487 P003.0984;09043 P003.0970;08814 P003.0985;09308 P003.0972;12092 P003.0986;12212 P003.0974;09821 P003.0987;12608 P003.0976;10984 P003.0988;13402 P003.0978;13608 P003.1010;13811 P003.1008;14033 P003.0990;14309 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02221 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2461549) 67108864, degreeTerms% "02221 1;02226 -1;05300 -1;08856 -1;06609 -1;09335 -1;07487 -1;12092 -1;09043 -1;12212 -1;09835 -1;13613 -1;12622 -1;13816 -1;10984 -1;14033 -1;13402 -1;14309 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02226 P003.0966;05300 P003.0991;06609 P003.0969;07487 P003.0984;09043 P003.0970;08856 P003.0992;09335 P003.0973;12092 P003.0986;12212 P003.0974;09835 P003.0993;12622 P003.1002;10984 P003.0988;13402 P003.0978;13613 P003.1011;13816 P003.1009;14033 P003.0990;14309 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02221 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-246439) 33554432, degreeTerms% "02221 1;02222 -1;08611 -1;12795 -1;12430 -1;13021 -1;09821 -1;13608 -1;12608 -1;13811 -1;09835 -1;13613 -1;12622 -1;13816 -1;10984 -1;14033 -1;13402 -1;14309 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02222 P003.0966;08611 P003.0997;12430 P003.0975;09821 P003.0987;12608 P003.0976;09835 P003.0993;12622 P003.1002;10984 P003.0988;13402 P003.0978;12795 P003.1003;13021 P003.0979;13608 P003.1010;13811 P003.1008;13613 P003.1011;13816 P003.1009;14033 P003.0990;14309 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02089 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1044417) 67108864, degreeTerms% "02089 1;02103 -1;04580 -1;06708 -1;06434 -1;09207 -1;06483 -1;09248 -1;08937 -1;12157 -1;12391 -1;12926 -1;12594 -1;13711 -1;12615 -1;13758 -1;13395 -1;14263 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02103 P003.0966;04580 P003.0967;06434 P003.0968;06483 P003.0969;08937 P003.0970;06708 P003.0971;09207 P003.0972;09248 P003.0973;12157 P003.0974;12391 P003.0975;12594 P003.0976;12615 P003.1002;13395 P003.0978;12926 P003.0979;13711 P003.0980;13758 P003.0981;14263 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02089 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-411965) 16777216, degreeTerms% "02089 1;02091 -1;05862 -1;06708 -1;08688 -1;09207 -1;08737 -1;09248 -1;12038 -1;12157 -1;12793 -1;12926 -1;13508 -1;13711 -1;13555 -1;13758 -1;13987 -1;14263 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02091 P003.0966;05862 P003.0995;06708 P003.0971;08688 P003.0985;09207 P003.0972;08737 P003.0992;09248 P003.0973;12038 R003.1126;12157 P003.0974;12793 P003.0996;12926 P003.0979;13508 P003.0989;13711 P003.0980;13555 P003.0994;13758 P003.0981;13987 P003.0990;14263 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02089 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-455225) 33554432, degreeTerms% "02089 1;02098 -1;05223 -1;06434 -1;08688 -1;09207 -1;07480 -1;08937 -1;12038 -1;12157 -1;09807 -1;12594 -1;13508 -1;13711 -1;10977 -1;13395 -1;13987 -1;14263 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02098 P003.0966;05223 P003.0983;06434 P003.0968;07480 R003.1127;08937 P003.0970;08688 P003.0985;09207 P003.0972;12038 R003.1126;12157 P003.0974;09807 P003.0987;12594 P003.0976;10977 P003.0988;13395 P003.0978;13508 P003.0989;13711 P003.0980;13987 P003.0990;14263 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02089 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1081107) 67108864, degreeTerms% "02089 1;02094 -1;05286 -1;06483 -1;08737 -1;09248 -1;07480 -1;08937 -1;12038 -1;12157 -1;09828 -1;12615 -1;13555 -1;13758 -1;10977 -1;13395 -1;13987 -1;14263 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02094 P003.0966;05286 P003.0991;06483 P003.0969;07480 R003.1127;08937 P003.0970;08737 P003.0992;09248 P003.0973;12038 R003.1126;12157 P003.0974;09828 P003.0993;12615 P003.1002;10977 P003.0988;13395 P003.0978;13555 P003.0994;13758 P003.0981;13987 P003.0990;14263 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02089 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-261029) 16777216, degreeTerms% "02089 1;02090 -1;08604 -1;12391 -1;12793 -1;12926 -1;09807 -1;12594 -1;13508 -1;13711 -1;09828 -1;12615 -1;13555 -1;13758 -1;10977 -1;13395 -1;13987 -1;14263 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02090 P003.0966;08604 P003.0997;12391 P003.0975;09807 P003.0987;12594 P003.0976;09828 P003.0993;12615 P003.1002;10977 P003.0988;13395 P003.0978;12793 P003.0996;12926 P003.0979;13508 P003.0989;13711 P003.0980;13555 P003.0994;13758 P003.0981;13987 P003.0990;14263 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05857 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-89395) 67108864, degreeTerms% "05857 1;05863 -1;16472 -1;17244 -1;18519 -1;19341 -1;18527 -1;19348 -1;22585 -1;23175 -1;22334 -1;24341 -1;26169 -1;26859 -1;26186 -1;26868 -1;30341 -1;30795 -1;24289 -1;24357 -1;26757 -1;26889 -1;26762 -1;26894 -1;30771 -1;30823 -1;31337 -1;31371 -1;31451 -1;31506 -1;31457 -1;31511 -1;31580 -1;31622 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05863 R003.1128;16472 R003.1129;17244 R003.1130;18519 R003.1131;19341 R003.1132;18527 R003.1133;19348 R003.1134;22585 R003.1135;23175 R003.1136;22334 R003.1137;24341 R003.1138;26169 R003.1139;26859 R003.1140;26186 R003.1141;26868 R003.1142;30341 R003.1143;30795 R003.1144;24289 R003.1145;24357 R003.1146;26757 R003.1147;26889 R003.1148;26762 R003.1149;26894 R003.1150;30771 R003.1151;30823 R003.1152;31337 R003.1153;31371 R003.1154;31451 R003.1155;31506 R003.1156;31457 R003.1157;31511 R003.1158;31580 R003.1159;31622 R003.1160"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05857 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-148011) 16777216, degreeTerms% "05857 1;05862 -1;16481 -1;17244 -1;18545 -1;19341 -1;18549 -1;19348 -1;22602 -1;23175 -1;24275 -1;24341 -1;26727 -1;26859 -1;26736 -1;26868 -1;30755 -1;30795 -1;22355 -1;24357 -1;26199 -1;26889 -1;26208 -1;26894 -1;30362 -1;30823 -1;31345 -1;31371 -1;31466 -1;31506 -1;31469 -1;31511 -1;31588 -1;31622 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05862 R003.1128;16481 R003.1161;17244 R003.1130;18545 R003.1162;19341 R003.1132;18549 R003.1163;19348 R003.1134;22602 R003.1164;23175 R003.1136;24275 R003.1165;24341 R003.1138;26727 R003.1166;26859 R003.1140;26736 R003.1167;26868 R003.1142;30755 R003.1168;30795 R003.1144;22355 R003.1169;24357 R003.1146;26199 R003.1170;26889 R003.1148;26208 R003.1171;26894 R003.1150;30362 R003.1172;30823 R003.1152;31345 R003.1173;31371 R003.1154;31466 R003.1174;31506 R003.1156;31469 R003.1175;31511 R003.1158;31588 R003.1176;31622 R003.1160"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05857 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-365265) 33554432, degreeTerms% "05857 1;05861 -1;17944 -1;18519 -1;18545 -1;19341 -1;22489 -1;22585 -1;22602 -1;23175 -1;25987 -1;26169 -1;26727 -1;26859 -1;30308 -1;30341 -1;30755 -1;30795 -1;26008 -1;26757 -1;26199 -1;26889 -1;30319 -1;30771 -1;30362 -1;30823 -1;31397 -1;31451 -1;31466 -1;31506 -1;31536 -1;31580 -1;31588 -1;31622 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05861 R003.1128;17944 R003.1177;18519 R003.1131;18545 R003.1162;19341 R003.1132;22489 R003.1178;22585 R003.1135;22602 R003.1164;23175 R003.1136;25987 R003.1179;26169 R003.1139;26727 R003.1166;26859 R003.1140;30308 R003.1180;30341 R003.1143;30755 R003.1168;30795 R003.1144;26008 R003.1181;26757 R003.1147;26199 R003.1170;26889 R003.1148;30319 R003.1182;30771 R003.1151;30362 R003.1172;30823 R003.1152;31397 R003.1183;31451 R003.1155;31466 R003.1174;31506 R003.1156;31536 R003.1184;31580 R003.1159;31588 R003.1176;31622 R003.1160"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05857 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-50533) 4194304, degreeTerms% "05857 1;05860 -1;17952 -1;18527 -1;18549 -1;19348 -1;22489 -1;22585 -1;22602 -1;23175 -1;25995 -1;26186 -1;26736 -1;26868 -1;30308 -1;30341 -1;30755 -1;30795 -1;26019 -1;26762 -1;26208 -1;26894 -1;30319 -1;30771 -1;30362 -1;30823 -1;31402 -1;31457 -1;31469 -1;31511 -1;31536 -1;31580 -1;31588 -1;31622 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05860 R003.1128;17952 R003.1185;18527 R003.1133;18549 R003.1163;19348 R003.1134;22489 R003.1178;22585 R003.1135;22602 R003.1164;23175 R003.1136;25995 R003.1186;26186 R003.1141;26736 R003.1167;26868 R003.1142;30308 R003.1180;30341 R003.1143;30755 R003.1168;30795 R003.1144;26019 R003.1187;26762 R003.1149;26208 R003.1171;26894 R003.1150;30319 R003.1182;30771 R003.1151;30362 R003.1172;30823 R003.1152;31402 R003.1188;31457 R003.1157;31469 R003.1175;31511 R003.1158;31536 R003.1184;31580 R003.1159;31588 R003.1176;31622 R003.1160"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05857 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-916037) 33554432, degreeTerms% "05857 1;05859 -1;21910 -1;22334 -1;24275 -1;24341 -1;25987 -1;26169 -1;26727 -1;26859 -1;25995 -1;26186 -1;26736 -1;26868 -1;30308 -1;30341 -1;30755 -1;30795 -1;31305 -1;31337 -1;31345 -1;31371 -1;31397 -1;31451 -1;31466 -1;31506 -1;31402 -1;31457 -1;31469 -1;31511 -1;31536 -1;31580 -1;31588 -1;31622 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05859 R003.1128;21910 R003.1189;22334 R003.1137;24275 R003.1165;24341 R003.1138;25987 R003.1179;26169 R003.1139;26727 R003.1166;26859 R003.1140;25995 R003.1186;26186 R003.1141;26736 R003.1167;26868 R003.1142;30308 R003.1180;30341 R003.1143;30755 R003.1168;30795 R003.1144;31305 R003.1190;31337 R003.1153;31345 R003.1173;31371 R003.1154;31397 R003.1183;31451 R003.1155;31466 R003.1174;31506 R003.1156;31402 R003.1188;31457 R003.1157;31469 R003.1175;31511 R003.1158;31536 R003.1184;31580 R003.1159;31588 R003.1176;31622 R003.1160"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows06368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05857 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (237155) 67108864, degreeTerms% "05857 1;05858 -1;21925 -1;24289 -1;22355 -1;24357 -1;26008 -1;26757 -1;26199 -1;26889 -1;26019 -1;26762 -1;26208 -1;26894 -1;30319 -1;30771 -1;30362 -1;30823 -1;31305 -1;31337 -1;31345 -1;31371 -1;31397 -1;31451 -1;31466 -1;31506 -1;31402 -1;31457 -1;31469 -1;31511 -1;31536 -1;31580 -1;31588 -1;31622 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05858 R003.1128;21925 R003.1191;24289 R003.1145;22355 R003.1169;24357 R003.1146;26008 R003.1181;26757 R003.1147;26199 R003.1170;26889 R003.1148;26019 R003.1187;26762 R003.1149;26208 R003.1171;26894 R003.1150;30319 R003.1182;30771 R003.1151;30362 R003.1172;30823 R003.1152;31305 R003.1190;31337 R003.1153;31345 R003.1173;31371 R003.1154;31397 R003.1183;31451 R003.1155;31466 R003.1174;31506 R003.1156;31402 R003.1188;31457 R003.1157;31469 R003.1175;31511 R003.1158;31536 R003.1184;31580 R003.1159;31588 R003.1176;31622 R003.1160"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02152 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4299475) 67108864, degreeTerms% "02152 1;02162 -1;04599 -1;06745 -1;06553 -2;09275 -2;09004 -1;12183 -1;12337 -1;12932 -1;12712 -2;13772 -2;13445 -1;14284 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02162 P003.0966;04599 P003.0967;06553 P003.0968;06553 P003.0969;09004 P003.0970;06745 P003.0971;09275 P003.0972;09275 P003.0973;12183 P003.0974;12337 P003.0975;12712 P003.0999;12712 P003.0977;13445 P003.1000;12932 P003.0979;13772 P003.0980;13772 P003.0981;14284 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02152 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-6432075) 67108864, degreeTerms% "02152 1;02154 -1;05868 -1;06745 -1;08765 -2;09275 -2;12064 -1;12183 -1;12799 -1;12932 -1;13569 -2;13772 -2;14008 -1;14284 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02154 P003.0966;05868 P003.0995;06745 P003.0971;08765 P003.0985;09275 P003.0972;08765 P003.0992;09275 P003.0973;12064 R003.1126;12183 P003.0974;12799 P003.0996;12932 P003.0979;13569 P003.0989;13772 P003.0980;13569 P003.0994;13772 P003.0981;14008 P003.0990;14284 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02152 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-184037) 67108864, degreeTerms% "02152 1;02157 -1;05391 -1;06553 -1;08765 -1;09275 -1;07560 -1;09004 -1;12064 -1;12183 -1;10031 -1;12712 -1;13569 -1;13772 -1;11066 -1;13445 -1;14008 -1;14284 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02157 P003.1001;05391 P003.0983;06553 P003.0968;07560 R003.1127;09004 P003.0970;08765 P003.0985;09275 P003.0972;12064 R003.1126;12183 P003.0974;10031 P003.0987;12712 P003.0999;11066 P003.0988;13445 P003.1000;13569 P003.0989;13772 P003.0980;14008 P003.0990;14284 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-184037) 67108864, degreeTerms% "02152 1;02157 -1;05391 -1;06553 -1;08765 -1;09275 -1;07560 -1;09004 -1;12064 -1;12183 -1;10031 -1;12712 -1;13569 -1;13772 -1;11066 -1;13445 -1;14008 -1;14284 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02152 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1704811) 67108864, degreeTerms% "02152 1;02153 -1;08540 -1;12337 -1;12799 -1;12932 -1;10031 -2;12712 -2;13569 -2;13772 -2;11066 -1;13445 -1;14008 -1;14284 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02153 P003.0966;08540 P003.0997;12337 P003.0975;10031 P003.0987;12712 P003.0999;10031 P003.0993;12712 P003.0977;11066 P003.0988;13445 P003.1000;12799 P003.0996;12932 P003.0979;13569 P003.0989;13772 P003.0980;13569 P003.0994;13772 P003.0981;14008 P003.0990;14284 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05864 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-961521) 33554432, degreeTerms% "05864 1;05869 -1;16473 -1;17250 -1;18536 -2;19350 -2;22594 -1;23177 -1;22341 -1;24342 -1;26188 -2;26869 -2;30342 -1;30796 -1;24281 -1;24358 -1;26763 -2;26895 -2;30772 -1;30824 -1;31338 -1;31372 -1;31458 -2;31512 -2;31581 -1;31623 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05869 R003.1128;16473 R003.1129;17250 R003.1130;18536 R003.1131;19350 R003.1132;18536 R003.1133;19350 R003.1134;22594 R003.1135;23177 R003.1136;22341 R003.1137;24342 R003.1138;26188 R003.1139;26869 R003.1140;26188 R003.1141;26869 R003.1142;30342 R003.1143;30796 R003.1144;24281 R003.1145;24358 R003.1146;26763 R003.1147;26895 R003.1148;26763 R003.1149;26895 R003.1150;30772 R003.1151;30824 R003.1152;31338 R003.1153;31372 R003.1154;31458 R003.1155;31512 R003.1156;31458 R003.1157;31512 R003.1158;31581 R003.1159;31623 R003.1160"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05864 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-656579) 8388608, degreeTerms% "05864 1;05868 -1;16482 -1;17250 -1;18551 -2;19350 -2;22605 -1;23177 -1;24276 -1;24342 -1;26737 -2;26869 -2;30756 -1;30796 -1;22346 -1;24358 -1;26201 -2;26895 -2;30363 -1;30824 -1;31346 -1;31372 -1;31470 -2;31512 -2;31589 -1;31623 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05868 R003.1128;16482 R003.1161;17250 R003.1130;18551 R003.1162;19350 R003.1132;18551 R003.1163;19350 R003.1134;22605 R003.1164;23177 R003.1136;24276 R003.1165;24342 R003.1138;26737 R003.1166;26869 R003.1140;26737 R003.1167;26869 R003.1142;30756 R003.1168;30796 R003.1144;22346 R003.1169;24358 R003.1146;26201 R003.1170;26895 R003.1148;26201 R003.1171;26895 R003.1150;30363 R003.1172;30824 R003.1152;31346 R003.1173;31372 R003.1154;31470 R003.1174;31512 R003.1156;31470 R003.1175;31512 R003.1158;31589 R003.1176;31623 R003.1160"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05864 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (390051) 67108864, degreeTerms% "05864 1;05867 -1;17961 -1;18536 -1;18551 -1;19350 -1;22492 -1;22594 -1;22605 -1;23177 -1;25999 -1;26188 -1;26737 -1;26869 -1;30309 -1;30342 -1;30756 -1;30796 -1;26021 -1;26763 -1;26201 -1;26895 -1;30320 -1;30772 -1;30363 -1;30824 -1;31403 -1;31458 -1;31470 -1;31512 -1;31537 -1;31581 -1;31589 -1;31623 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05867 R003.1192;17961 R003.1177;18536 R003.1131;18551 R003.1162;19350 R003.1132;22492 R003.1178;22594 R003.1135;22605 R003.1164;23177 R003.1136;25999 R003.1179;26188 R003.1139;26737 R003.1166;26869 R003.1140;30309 R003.1180;30342 R003.1143;30756 R003.1168;30796 R003.1144;26021 R003.1181;26763 R003.1147;26201 R003.1170;26895 R003.1148;30320 R003.1182;30772 R003.1151;30363 R003.1172;30824 R003.1152;31403 R003.1183;31458 R003.1155;31470 R003.1174;31512 R003.1156;31537 R003.1184;31581 R003.1159;31589 R003.1176;31623 R003.1160"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (390051) 67108864, degreeTerms% "05864 1;05867 -1;17961 -1;18536 -1;18551 -1;19350 -1;22492 -1;22594 -1;22605 -1;23177 -1;25999 -1;26188 -1;26737 -1;26869 -1;30309 -1;30342 -1;30756 -1;30796 -1;26021 -1;26763 -1;26201 -1;26895 -1;30320 -1;30772 -1;30363 -1;30824 -1;31403 -1;31458 -1;31470 -1;31512 -1;31537 -1;31581 -1;31589 -1;31623 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05864 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2044699) 33554432, degreeTerms% "05864 1;05866 -1;21911 -1;22341 -1;24276 -1;24342 -1;25999 -2;26188 -2;26737 -2;26869 -2;30309 -1;30342 -1;30756 -1;30796 -1;31306 -1;31338 -1;31346 -1;31372 -1;31403 -2;31458 -2;31470 -2;31512 -2;31537 -1;31581 -1;31589 -1;31623 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05866 R003.1128;21911 R003.1189;22341 R003.1137;24276 R003.1165;24342 R003.1138;25999 R003.1179;26188 R003.1139;26737 R003.1166;26869 R003.1140;25999 R003.1186;26188 R003.1141;26737 R003.1167;26869 R003.1142;30309 R003.1180;30342 R003.1143;30756 R003.1168;30796 R003.1144;31306 R003.1190;31338 R003.1153;31346 R003.1173;31372 R003.1154;31403 R003.1183;31458 R003.1155;31470 R003.1174;31512 R003.1156;31403 R003.1188;31458 R003.1157;31470 R003.1175;31512 R003.1158;31537 R003.1184;31581 R003.1159;31589 R003.1176;31623 R003.1160"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05864 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-464523) 67108864, degreeTerms% "05864 1;05865 -1;21916 -1;24281 -1;22346 -1;24358 -1;26021 -2;26763 -2;26201 -2;26895 -2;30320 -1;30772 -1;30363 -1;30824 -1;31306 -1;31338 -1;31346 -1;31372 -1;31403 -2;31458 -2;31470 -2;31512 -2;31537 -1;31581 -1;31589 -1;31623 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05865 R003.1128;21916 R003.1191;24281 R003.1145;22346 R003.1169;24358 R003.1146;26021 R003.1181;26763 R003.1147;26201 R003.1170;26895 R003.1148;26021 R003.1187;26763 R003.1149;26201 R003.1171;26895 R003.1150;30320 R003.1182;30772 R003.1151;30363 R003.1172;30824 R003.1152;31306 R003.1190;31338 R003.1153;31346 R003.1173;31372 R003.1154;31403 R003.1183;31458 R003.1155;31470 R003.1174;31512 R003.1156;31403 R003.1188;31458 R003.1157;31470 R003.1175;31512 R003.1158;31537 R003.1184;31581 R003.1159;31589 R003.1176;31623 R003.1160"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05870 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2671047) 67108864, degreeTerms% "05870 1;05873 -1;16476 -1;17251 -1;18539 -2;19351 -2;22596 -1;23178 -1;22342 -1;24345 -2;26190 -2;26873 -4;30346 -1;30801 -2;24277 -1;26741 -2;30759 -1;31340 -1;31373 -1;31461 -2;31513 -2;31583 -1;31624 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05873 R003.1193;16476 R003.1129;17251 R003.1130;18539 R003.1131;19351 R003.1132;18539 R003.1133;19351 R003.1134;22596 R003.1135;23178 R003.1136;22342 R003.1137;24345 R003.1138;26190 R003.1139;26873 R003.1140;26190 R003.1141;26873 R003.1142;30346 R003.1143;30801 R003.1144;24277 R003.1145;24345 R003.1146;26741 R003.1147;26873 R003.1148;26741 R003.1149;26873 R003.1150;30759 R003.1151;30801 R003.1152;31340 R003.1153;31373 R003.1154;31461 R003.1155;31513 R003.1156;31461 R003.1157;31513 R003.1158;31583 R003.1159;31624 R003.1160"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05870 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2671047) 67108864, degreeTerms% "05870 1;05873 -1;16476 -1;17251 -1;18539 -2;19351 -2;22596 -1;23178 -1;24277 -1;24345 -2;26741 -2;26873 -4;30759 -1;30801 -2;22342 -1;26190 -2;30346 -1;31340 -1;31373 -1;31461 -2;31513 -2;31583 -1;31624 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05873 R003.1193;16476 R003.1129;17251 R003.1130;18539 R003.1131;19351 R003.1132;18539 R003.1133;19351 R003.1134;22596 R003.1135;23178 R003.1136;22342 R003.1137;24345 R003.1138;26190 R003.1139;26873 R003.1140;26190 R003.1141;26873 R003.1142;30346 R003.1143;30801 R003.1144;24277 R003.1145;24345 R003.1146;26741 R003.1147;26873 R003.1148;26741 R003.1149;26873 R003.1150;30759 R003.1151;30801 R003.1152;31340 R003.1153;31373 R003.1154;31461 R003.1155;31513 R003.1156;31461 R003.1157;31513 R003.1158;31583 R003.1159;31624 R003.1160"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05870 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4221325) 67108864, degreeTerms% "05870 1;05872 -1;17962 -1;18539 -2;19351 -1;22493 -1;22596 -2;23178 -1;26003 -2;26190 -2;26741 -2;26873 -2;30311 -2;30346 -2;30759 -2;30801 -2;31404 -1;31461 -2;31513 -1;31538 -1;31583 -2;31624 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05872 R003.1194;17962 R003.1177;18539 R003.1131;18539 R003.1162;19351 R003.1132;22493 R003.1178;22596 R003.1135;22596 R003.1164;23178 R003.1136;26003 R003.1179;26190 R003.1139;26741 R003.1166;26873 R003.1140;30311 R003.1180;30346 R003.1143;30759 R003.1168;30801 R003.1144;26003 R003.1181;26741 R003.1147;26190 R003.1170;26873 R003.1148;30311 R003.1182;30759 R003.1151;30346 R003.1172;30801 R003.1152;31404 R003.1183;31461 R003.1155;31461 R003.1174;31513 R003.1156;31538 R003.1184;31583 R003.1159;31583 R003.1176;31624 R003.1160"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-4221325) 67108864, degreeTerms% "05870 1;05872 -1;17962 -1;18539 -2;19351 -1;22493 -1;22596 -2;23178 -1;26003 -2;26190 -2;26741 -2;26873 -2;30311 -2;30346 -2;30759 -2;30801 -2;31404 -1;31461 -2;31513 -1;31538 -1;31583 -2;31624 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows06384
end
