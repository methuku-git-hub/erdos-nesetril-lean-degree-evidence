module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R003
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P015
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P023
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05421 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1184257) 16777216, degreeTerms% "05421 1;05424 -1;17977 -1;18219 -1;18964 -1;19101 -1;22147 -1;22329 -1;22887 -1;22967 -1;24633 -1;25671 -1;26063 -1;26173 -1;26071 -1;26181 -1;26985 -1;27023 -1;27445 -1;27520 -1;27758 -1;27824 -1;28435 -1;28490 -1;29084 -1;29150 -1;29662 -1;29684 -1;29735 -1;29801 -1;29740 -1;29806 -1;29847 -1;29893 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05424 P003.1112;17977 R003.1074;18219 R003.1022;18964 R003.1052;19101 R003.1023;22147 R003.1067;22329 R003.1024;22887 R003.1053;22967 R003.1025;24633 R003.1075;25671 R003.1030;26063 R003.1056;26173 R003.1031;26071 R003.1069;26181 R003.1032;26985 R003.1057;27023 R003.1033;27445 R003.1083;27520 R003.1038;27758 R003.1060;27824 R003.1039;28435 R003.1071;28490 R003.1040;29084 R003.1061;29150 R003.1041;29662 R003.1077;29684 R003.1046;29735 R003.1064;29801 R003.1047;29740 R003.1073;29806 R003.1048;29847 R003.1065;29893 R003.1049"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05421 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-331059) 2097152, degreeTerms% "05421 1;05423 -1;17980 -1;18226 -1;22154 -1;22336 -1;18969 -1;19116 -1;22893 -1;22975 -1;24633 -1;25671 -1;26063 -1;26173 -1;26071 -1;26181 -1;26985 -1;27023 -1;27450 -1;27528 -1;28443 -1;28498 -1;27767 -1;27833 -1;29093 -1;29159 -1;29662 -1;29684 -1;29735 -1;29801 -1;29740 -1;29806 -1;29847 -1;29893 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05423 P003.1112;17980 R003.1078;18226 R003.1026;22154 R003.1054;22336 R003.1027;18969 R003.1068;19116 R003.1028;22893 R003.1055;22975 R003.1029;24633 R003.1075;25671 R003.1030;26063 R003.1056;26173 R003.1031;26071 R003.1069;26181 R003.1032;26985 R003.1057;27023 R003.1033;27450 R003.1079;27528 R003.1042;28443 R003.1062;28498 R003.1043;27767 R003.1072;27833 R003.1044;29093 R003.1063;29159 R003.1045;29662 R003.1077;29684 R003.1046;29735 R003.1064;29801 R003.1047;29740 R003.1073;29806 R003.1048;29847 R003.1065;29893 R003.1049"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05421 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (428111) 33554432, degreeTerms% "05421 1;05422 -1;24463 -1;24545 -1;24857 -1;24896 -1;24858 -1;24904 -1;27291 -1;27311 -1;27445 -1;27520 -1;27758 -1;27824 -1;28435 -1;28490 -1;29084 -1;29150 -1;27450 -1;27528 -1;28443 -1;28498 -1;27767 -1;27833 -1;29093 -1;29159 -1;29662 -1;29684 -1;29735 -1;29801 -1;29740 -1;29806 -1;29847 -1;29893 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05422 P003.1112;24463 R003.1080;24545 R003.1034;24857 R003.1085;24896 R003.1035;24858 R003.1070;24904 R003.1036;27291 R003.1086;27311 R003.1037;27445 R003.1083;27520 R003.1038;27758 R003.1060;27824 R003.1039;28435 R003.1071;28490 R003.1040;29084 R003.1061;29150 R003.1041;27450 R003.1079;27528 R003.1042;28443 R003.1062;28498 R003.1043;27767 R003.1072;27833 R003.1044;29093 R003.1063;29159 R003.1045;29662 R003.1077;29684 R003.1046;29735 R003.1064;29801 R003.1047;29740 R003.1073;29806 R003.1048;29847 R003.1065;29893 R003.1049"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02546 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1067345) 8388608, degreeTerms% "02546 1;02550 -1;05434 -1;07580 -1;07586 -1;10325 -1;09533 -1;10324 -1;12772 -1;13537 -1;09566 -1;12805 -1;10338 -1;13543 -1;12776 -1;13540 -1;13595 -1;14647 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02550 P003.1128;05434 P003.1129;07580 P003.1113;09533 P003.1130;10324 P003.1115;07586 P003.1131;10325 P003.1117;12772 P003.1152;13537 P003.1119;09566 P003.1133;12805 P003.1121;12776 P003.1134;13540 P003.1150;10338 P003.1135;13543 P003.1125;13595 P003.1136;14647 P003.1127"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02546 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-510021) 67108864, degreeTerms% "02546 1;02551 -1;05433 -1;07580 -1;09531 -1;10325 -1;07584 -1;10324 -1;12771 -1;13537 -1;09563 -1;12805 -1;12778 -1;13543 -1;10335 -1;13540 -1;13593 -1;14647 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02551 P003.1128;05433 P003.1112;07580 P003.1113;07584 P003.1149;10324 P003.1115;09531 P003.1116;10325 P003.1117;12771 P003.1118;13537 P003.1119;09563 P003.1120;12805 P003.1121;10335 P003.1122;13540 P003.1150;12778 P003.1124;13543 P003.1125;13593 P003.1126;14647 P003.1127"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02546 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (324511) 8388608, degreeTerms% "02546 1;02548 -1;05440 -1;07586 -1;09531 -1;10325 -1;09550 -1;12772 -1;12771 -1;13537 -1;07620 -1;10338 -1;12778 -1;13543 -1;10407 -1;13595 -1;13593 -1;14647 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02548 P003.1128;05440 P003.1145;09531 P003.1116;07586 P003.1131;10325 P003.1117;09550 P003.1151;12771 P003.1118;12772 P003.1152;13537 P003.1119;07620 P003.1146;12778 P003.1124;10338 P003.1135;13543 P003.1125;10407 P003.1147;13593 P003.1126;13595 P003.1136;14647 P003.1127"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02546 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2273945) 33554432, degreeTerms% "02546 1;02549 -1;05438 -1;09533 -1;07584 -1;10324 -1;09550 -1;12772 -1;12771 -1;13537 -1;07618 -1;12776 -1;10335 -1;13540 -1;10407 -1;13595 -1;13593 -1;14647 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02549 P003.1128;05438 P003.1137;07584 P003.1149;09533 P003.1130;10324 P003.1115;09550 P003.1151;12771 P003.1118;12772 P003.1152;13537 P003.1119;07618 P003.1139;10335 P003.1122;12776 P003.1134;13540 P003.1150;10407 P003.1147;13593 P003.1126;13595 P003.1136;14647 P003.1127"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02546 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (3803257) 33554432, degreeTerms% "02546 1;02547 -1;05487 -1;09566 -1;09563 -1;12805 -1;07620 -1;10338 -1;12778 -1;13543 -1;07618 -1;12776 -1;10335 -1;13540 -1;10407 -1;13595 -1;13593 -1;14647 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02547 P003.1128;05487 P003.1153;09563 P003.1120;09566 P003.1133;12805 P003.1121;07618 P003.1139;10335 P003.1122;12776 P003.1134;13540 P003.1150;07620 P003.1146;12778 P003.1124;10338 P003.1135;13543 P003.1125;10407 P003.1147;13593 P003.1126;13595 P003.1136;14647 P003.1127"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05428 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (785499) 33554432, degreeTerms% "05428 1;05434 -1;16336 -1;17114 -1;17120 -1;18718 -1;18222 -1;19103 -1;22330 -1;22969 -1;18229 -1;22337 -1;19118 -1;22977 -1;25675 -1;26175 -1;26183 -1;27028 -1;24551 -1;24899 -1;24912 -1;27315 -1;27522 -1;27827 -1;28494 -1;29155 -1;27535 -1;28502 -1;27842 -1;29164 -1;29688 -1;29802 -1;29807 -1;29894 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05434 P003.1112;16336 R003.1018;17114 R003.1019;17120 R003.1020;18718 R003.1021;18222 R003.1022;19103 R003.1023;22330 R003.1024;22969 R003.1025;18229 R003.1026;22337 R003.1027;19118 R003.1028;22977 R003.1029;25675 R003.1030;26175 R003.1031;26183 R003.1032;27028 R003.1033;24551 R003.1034;24899 R003.1035;24912 R003.1036;27315 R003.1037;27522 R003.1038;27827 R003.1039;28494 R003.1040;29155 R003.1041;27535 R003.1042;28502 R003.1043;27842 R003.1044;29164 R003.1045;29688 R003.1046;29802 R003.1047;29807 R003.1048;29894 R003.1049"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05428 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1272795) 16777216, degreeTerms% "05428 1;05433 -1;16899 -1;17114 -1;18615 -1;18718 -1;18965 -1;19103 -1;22888 -1;22969 -1;22155 -1;22337 -1;22894 -1;22977 -1;26065 -1;26175 -1;26990 -1;27028 -1;24860 -1;24899 -1;27293 -1;27315 -1;27761 -1;27827 -1;29089 -1;29155 -1;28447 -1;28502 -1;29098 -1;29164 -1;29736 -1;29802 -1;29848 -1;29894 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05433 P003.1112;16899 R003.1050;17114 R003.1019;18615 R003.1051;18718 R003.1021;18965 R003.1052;19103 R003.1023;22888 R003.1053;22969 R003.1025;22155 R003.1054;22337 R003.1027;22894 R003.1055;22977 R003.1029;26065 R003.1056;26175 R003.1031;26990 R003.1057;27028 R003.1033;24860 R003.1058;24899 R003.1035;27293 R003.1059;27315 R003.1037;27761 R003.1060;27827 R003.1039;29089 R003.1061;29155 R003.1041;28447 R003.1062;28502 R003.1043;29098 R003.1063;29164 R003.1045;29736 R003.1064;29802 R003.1047;29848 R003.1065;29894 R003.1049"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05428 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1088681) 33554432, degreeTerms% "05428 1;05432 -1;16900 -1;17120 -1;18615 -1;18718 -1;22148 -1;22330 -1;22888 -1;22969 -1;18970 -1;19118 -1;22894 -1;22977 -1;26073 -1;26183 -1;26990 -1;27028 -1;24861 -1;24912 -1;27293 -1;27315 -1;28439 -1;28494 -1;29089 -1;29155 -1;27769 -1;27842 -1;29098 -1;29164 -1;29741 -1;29807 -1;29848 -1;29894 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05432 P003.1112;16900 R003.1087;17120 R003.1020;18615 R003.1051;18718 R003.1021;22148 R003.1067;22330 R003.1024;22888 R003.1053;22969 R003.1025;18970 R003.1068;19118 R003.1028;22894 R003.1055;22977 R003.1029;26073 R003.1069;26183 R003.1032;26990 R003.1057;27028 R003.1033;24861 R003.1088;24912 R003.1036;27293 R003.1059;27315 R003.1037;28439 R003.1071;28494 R003.1040;29089 R003.1061;29155 R003.1041;27769 R003.1089;27842 R003.1044;29098 R003.1063;29164 R003.1045;29741 R003.1073;29807 R003.1048;29848 R003.1065;29894 R003.1049"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05428 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1787225) 8388608, degreeTerms% "05428 1;05431 -1;17978 -1;18222 -1;18965 -1;19103 -1;22148 -1;22330 -1;22888 -1;22969 -1;24634 -1;25675 -1;26065 -1;26175 -1;26073 -1;26183 -1;26990 -1;27028 -1;27447 -1;27522 -1;27761 -1;27827 -1;28439 -1;28494 -1;29089 -1;29155 -1;29666 -1;29688 -1;29736 -1;29802 -1;29741 -1;29807 -1;29848 -1;29894 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05431 P003.1112;17978 R003.1074;18222 R003.1022;18965 R003.1052;19103 R003.1023;22148 R003.1067;22330 R003.1024;22888 R003.1053;22969 R003.1025;24634 R003.1075;25675 R003.1030;26065 R003.1056;26175 R003.1031;26073 R003.1069;26183 R003.1032;26990 R003.1057;27028 R003.1033;27447 R003.1083;27522 R003.1038;27761 R003.1060;27827 R003.1039;28439 R003.1071;28494 R003.1040;29089 R003.1061;29155 R003.1041;29666 R003.1077;29688 R003.1046;29736 R003.1064;29802 R003.1047;29741 R003.1073;29807 R003.1048;29848 R003.1065;29894 R003.1049"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05428 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-5352999) 33554432, degreeTerms% "05428 1;05430 -1;17983 -1;18229 -1;22155 -1;22337 -1;18970 -1;19118 -1;22894 -1;22977 -1;24634 -1;25675 -1;26065 -1;26175 -1;26073 -1;26183 -1;26990 -1;27028 -1;27457 -1;27535 -1;28447 -1;28502 -1;27769 -1;27842 -1;29098 -1;29164 -1;29666 -1;29688 -1;29736 -1;29802 -1;29741 -1;29807 -1;29848 -1;29894 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05430 P003.1112;17983 R003.1078;18229 R003.1026;22155 R003.1054;22337 R003.1027;18970 R003.1068;19118 R003.1028;22894 R003.1055;22977 R003.1029;24634 R003.1075;25675 R003.1030;26065 R003.1056;26175 R003.1031;26073 R003.1069;26183 R003.1032;26990 R003.1057;27028 R003.1033;27457 R003.1079;27535 R003.1042;28447 R003.1062;28502 R003.1043;27769 R003.1089;27842 R003.1044;29098 R003.1063;29164 R003.1045;29666 R003.1077;29688 R003.1046;29736 R003.1064;29802 R003.1047;29741 R003.1073;29807 R003.1048;29848 R003.1065;29894 R003.1049"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05428 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (4311773) 67108864, degreeTerms% "05428 1;05429 -1;24469 -1;24551 -1;24860 -1;24899 -1;24861 -1;24912 -1;27293 -1;27315 -1;27447 -1;27522 -1;27761 -1;27827 -1;28439 -1;28494 -1;29089 -1;29155 -1;27457 -1;27535 -1;28447 -1;28502 -1;27769 -1;27842 -1;29098 -1;29164 -1;29666 -1;29688 -1;29736 -1;29802 -1;29741 -1;29807 -1;29848 -1;29894 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05429 P003.1112;24469 R003.1080;24551 R003.1034;24860 R003.1058;24899 R003.1035;24861 R003.1088;24912 R003.1036;27293 R003.1059;27315 R003.1037;27447 R003.1083;27522 R003.1038;27761 R003.1060;27827 R003.1039;28439 R003.1071;28494 R003.1040;29089 R003.1061;29155 R003.1041;27457 R003.1079;27535 R003.1042;28447 R003.1062;28502 R003.1043;27769 R003.1089;27842 R003.1044;29098 R003.1063;29164 R003.1045;29666 R003.1077;29688 R003.1046;29736 R003.1064;29802 R003.1047;29741 R003.1073;29807 R003.1048;29848 R003.1065;29894 R003.1049"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02542 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3568957) 67108864, degreeTerms% "02542 1;02544 -1;05441 -1;07587 -1;07622 -1;10339 -1;09532 -1;10323 -1;12779 -1;13544 -1;09552 -1;12770 -1;10409 -1;13598 -1;12769 -1;13535 -1;13594 -1;14646 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02544 P003.1128;05441 P003.1145;09532 P003.1116;07587 P003.1131;10323 P003.1117;09552 P003.1151;12769 P003.1118;12770 P003.1152;13535 P003.1119;07622 P003.1146;12779 P003.1124;10339 P003.1135;13544 P003.1125;10409 P003.1147;13594 P003.1126;13598 P003.1136;14646 P003.1127"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02542 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (7059553) 67108864, degreeTerms% "02542 1;02548 -1;05432 -1;07587 -1;09564 -1;10339 -1;07579 -1;10323 -1;12803 -1;13544 -1;09530 -1;12770 -1;12774 -1;13598 -1;10321 -1;13535 -1;13539 -1;14646 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02548 P003.1128;05432 P003.1129;07579 P003.1113;09530 P003.1130;10321 P003.1115;07587 P003.1131;10323 P003.1117;12770 P003.1152;13535 P003.1119;09564 P003.1133;12803 P003.1121;12774 P003.1134;13539 P003.1150;10339 P003.1135;13544 P003.1125;13598 P003.1136;14646 P003.1127"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02542 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (2681275) 33554432, degreeTerms% "02542 1;02543 -1;05488 -1;07622 -1;09564 -1;10339 -1;09562 -1;12779 -1;12803 -1;13544 -1;07619 -1;10409 -1;12774 -1;13598 -1;10334 -1;13594 -1;13539 -1;14646 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02543 P003.1128;05488 P003.1153;09562 P003.1120;09564 P003.1133;12803 P003.1121;07619 P003.1139;10334 P003.1122;12774 P003.1134;13539 P003.1150;07622 P003.1146;12779 P003.1124;10339 P003.1135;13544 P003.1125;10409 P003.1147;13594 P003.1126;13598 P003.1136;14646 P003.1127"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02542 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1413209) 8388608, degreeTerms% "02542 1;02549 -1;05431 -1;09532 -1;07579 -1;10323 -1;09562 -1;12779 -1;12803 -1;13544 -1;07583 -1;12769 -1;10321 -1;13535 -1;10334 -1;13594 -1;13539 -1;14646 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02549 P003.1148;05431 P003.1112;07579 P003.1113;07583 P003.1149;10321 P003.1115;09532 P003.1116;10323 P003.1117;12769 P003.1118;13535 P003.1119;09562 P003.1120;12803 P003.1121;10334 P003.1122;13539 P003.1150;12779 P003.1124;13544 P003.1125;13594 P003.1126;14646 P003.1127"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02542 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1155719) 33554432, degreeTerms% "02542 1;02545 -1;05437 -1;09552 -1;09530 -1;12770 -1;07619 -1;10409 -1;12774 -1;13598 -1;07583 -1;12769 -1;10321 -1;13535 -1;10334 -1;13594 -1;13539 -1;14646 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02545 P003.1128;05437 P003.1137;07583 P003.1149;09530 P003.1130;10321 P003.1115;09552 P003.1151;12769 P003.1118;12770 P003.1152;13535 P003.1119;07619 P003.1139;10334 P003.1122;12774 P003.1134;13539 P003.1150;10409 P003.1147;13594 P003.1126;13598 P003.1136;14646 P003.1127"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05435 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1194745) 67108864, degreeTerms% "05435 1;05441 -1;16337 -1;17115 -1;17123 -1;18720 -1;18223 -1;19104 -1;22331 -1;22970 -1;18227 -1;22339 -1;19121 -1;22981 -1;25674 -1;26176 -1;26187 -1;27029 -1;24552 -1;24900 -1;24915 -1;27316 -1;27523 -1;27828 -1;28495 -1;29156 -1;27539 -1;28504 -1;27846 -1;29166 -1;29689 -1;29803 -1;29809 -1;29895 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05441 P003.1112;16337 R003.1018;17115 R003.1019;17123 R003.1020;18720 R003.1021;18223 R003.1022;19104 R003.1023;22331 R003.1024;22970 R003.1025;18227 R003.1026;22339 R003.1027;19121 R003.1028;22981 R003.1029;25674 R003.1030;26176 R003.1031;26187 R003.1032;27029 R003.1033;24552 R003.1034;24900 R003.1035;24915 R003.1036;27316 R003.1037;27523 R003.1038;27828 R003.1039;28495 R003.1040;29156 R003.1041;27539 R003.1042;28504 R003.1043;27846 R003.1044;29166 R003.1045;29689 R003.1046;29803 R003.1047;29809 R003.1048;29895 R003.1049"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05435 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-27929) 16777216, degreeTerms% "05435 1;05440 -1;16900 -1;17115 -1;18617 -1;18720 -1;18966 -1;19104 -1;22889 -1;22970 -1;22157 -1;22339 -1;22897 -1;22981 -1;26066 -1;26176 -1;26991 -1;27029 -1;24861 -1;24900 -1;27294 -1;27316 -1;27762 -1;27828 -1;29090 -1;29156 -1;28449 -1;28504 -1;29100 -1;29166 -1;29737 -1;29803 -1;29849 -1;29895 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05440 P003.1112;16900 R003.1050;17115 R003.1019;18617 R003.1051;18720 R003.1021;18966 R003.1052;19104 R003.1023;22889 R003.1053;22970 R003.1025;22157 R003.1054;22339 R003.1027;22897 R003.1055;22981 R003.1029;26066 R003.1056;26176 R003.1031;26991 R003.1057;27029 R003.1033;24861 R003.1058;24900 R003.1035;27294 R003.1059;27316 R003.1037;27762 R003.1060;27828 R003.1039;29090 R003.1061;29156 R003.1041;28449 R003.1062;28504 R003.1043;29100 R003.1063;29166 R003.1045;29737 R003.1064;29803 R003.1047;29849 R003.1065;29895 R003.1049"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05435 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1441873) 33554432, degreeTerms% "05435 1;05439 -1;16907 -1;17123 -1;18617 -1;18720 -1;22149 -1;22331 -1;22889 -1;22970 -1;18972 -1;19121 -1;22897 -1;22981 -1;26077 -1;26187 -1;26991 -1;27029 -1;24866 -1;24915 -1;27294 -1;27316 -1;28440 -1;28495 -1;29090 -1;29156 -1;27777 -1;27846 -1;29100 -1;29166 -1;29743 -1;29809 -1;29849 -1;29895 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05439 P003.1112;16907 R003.1066;17123 R003.1020;18617 R003.1051;18720 R003.1021;22149 R003.1067;22331 R003.1024;22889 R003.1053;22970 R003.1025;18972 R003.1068;19121 R003.1028;22897 R003.1055;22981 R003.1029;26077 R003.1069;26187 R003.1032;26991 R003.1057;27029 R003.1033;24866 R003.1070;24915 R003.1036;27294 R003.1059;27316 R003.1037;28440 R003.1071;28495 R003.1040;29090 R003.1061;29156 R003.1041;27777 R003.1072;27846 R003.1044;29100 R003.1063;29166 R003.1045;29743 R003.1073;29809 R003.1048;29849 R003.1065;29895 R003.1049"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05435 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-14838971) 67108864, degreeTerms% "05435 1;05438 -1;17978 -1;18223 -1;18966 -1;19104 -1;22149 -1;22331 -1;22889 -1;22970 -1;24631 -1;25674 -1;26066 -1;26176 -1;26077 -1;26187 -1;26991 -1;27029 -1;27447 -1;27523 -1;27762 -1;27828 -1;28440 -1;28495 -1;29090 -1;29156 -1;29667 -1;29689 -1;29737 -1;29803 -1;29743 -1;29809 -1;29849 -1;29895 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05438 P003.1112;17978 R003.1090;18223 R003.1022;18966 R003.1052;19104 R003.1023;22149 R003.1067;22331 R003.1024;22889 R003.1053;22970 R003.1025;24631 R003.1075;25674 R003.1030;26066 R003.1056;26176 R003.1031;26077 R003.1069;26187 R003.1032;26991 R003.1057;27029 R003.1033;27447 R003.1076;27523 R003.1038;27762 R003.1060;27828 R003.1039;28440 R003.1071;28495 R003.1040;29090 R003.1061;29156 R003.1041;29667 R003.1077;29689 R003.1046;29737 R003.1064;29803 R003.1047;29743 R003.1073;29809 R003.1048;29849 R003.1065;29895 R003.1049"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05435 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-10432687) 67108864, degreeTerms% "05435 1;05437 -1;17981 -1;18227 -1;22157 -1;22339 -1;18972 -1;19121 -1;22897 -1;22981 -1;24631 -1;25674 -1;26066 -1;26176 -1;26077 -1;26187 -1;26991 -1;27029 -1;27460 -1;27539 -1;28449 -1;28504 -1;27777 -1;27846 -1;29100 -1;29166 -1;29667 -1;29689 -1;29737 -1;29803 -1;29743 -1;29809 -1;29849 -1;29895 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05437 P003.1112;17981 R003.1078;18227 R003.1026;22157 R003.1054;22339 R003.1027;18972 R003.1068;19121 R003.1028;22897 R003.1055;22981 R003.1029;24631 R003.1075;25674 R003.1030;26066 R003.1056;26176 R003.1031;26077 R003.1069;26187 R003.1032;26991 R003.1057;27029 R003.1033;27460 R003.1091;27539 R003.1042;28449 R003.1062;28504 R003.1043;27777 R003.1072;27846 R003.1044;29100 R003.1063;29166 R003.1045;29667 R003.1077;29689 R003.1046;29737 R003.1064;29803 R003.1047;29743 R003.1073;29809 R003.1048;29849 R003.1065;29895 R003.1049"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05435 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3397097) 33554432, degreeTerms% "05435 1;05436 -1;24470 -1;24552 -1;24861 -1;24900 -1;24866 -1;24915 -1;27294 -1;27316 -1;27447 -1;27523 -1;27762 -1;27828 -1;28440 -1;28495 -1;29090 -1;29156 -1;27460 -1;27539 -1;28449 -1;28504 -1;27777 -1;27846 -1;29100 -1;29166 -1;29667 -1;29689 -1;29737 -1;29803 -1;29743 -1;29809 -1;29849 -1;29895 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05436 P003.1112;24470 R003.1080;24552 R003.1034;24861 R003.1058;24900 R003.1035;24866 R003.1070;24915 R003.1036;27294 R003.1059;27316 R003.1037;27447 R003.1076;27523 R003.1038;27762 R003.1060;27828 R003.1039;28440 R003.1071;28495 R003.1040;29090 R003.1061;29156 R003.1041;27460 R003.1091;27539 R003.1042;28449 R003.1062;28504 R003.1043;27777 R003.1072;27846 R003.1044;29100 R003.1063;29166 R003.1045;29667 R003.1077;29689 R003.1046;29737 R003.1064;29803 R003.1047;29743 R003.1073;29809 R003.1048;29849 R003.1065;29895 R003.1049"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02527 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3660417) 33554432, degreeTerms% "02527 1;02528 -1;05448 -1;07593 -1;07611 -1;10353 -1;09518 -1;10370 -1;12784 -1;13565 -1;09573 -1;12811 -1;10351 -1;13577 -1;12762 -1;13528 -1;13562 -1;14640 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02528 P003.1128;05448 P003.1153;09518 P003.1120;09573 P003.1143;12762 P003.1121;07593 R003.1092;10370 P003.1122;12811 P003.1144;13528 P003.1123;07611 P003.1146;12784 P003.1124;10351 P003.1135;13562 P003.1125;10353 P003.1147;13565 P003.1141;13577 P003.1136;14640 P003.1127"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02527 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1053377) 33554432, degreeTerms% "02527 1;02531 -1;05475 -1;07593 -1;09571 -1;10353 -1;07573 -1;10370 -1;12760 -1;13565 -1;09609 -1;12811 -1;12810 -1;13577 -1;10315 -1;13528 -1;13527 -1;14640 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02531 P003.1128;05475 P003.1137;07573 P003.1114;09609 P003.1130;10315 P003.1115;09571 P003.1138;12760 P003.1118;12810 P003.1132;13527 P003.1119;07593 R003.1092;10370 P003.1122;12811 P003.1144;13528 P003.1123;10353 P003.1147;13565 P003.1141;13577 P003.1136;14640 P003.1127"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02527 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1240039) 67108864, degreeTerms% "02527 1;02529 -1;05446 -1;07611 -1;09571 -1;10353 -1;09515 -1;12784 -1;12760 -1;13565 -1;07591 -1;10351 -1;12810 -1;13577 -1;10367 -1;13562 -1;13527 -1;14640 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02529 P003.1128;05446 P003.1145;09515 P003.1116;07591 P003.1131;10367 P003.1117;09571 P003.1138;12760 P003.1118;12810 P003.1132;13527 P003.1119;07611 P003.1146;12784 P003.1124;10351 P003.1135;13562 P003.1125;10353 P003.1147;13565 P003.1141;13577 P003.1136;14640 P003.1127"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02527 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1379811) 16777216, degreeTerms% "02527 1;02536 -1;05418 -1;09518 -1;07573 -1;10370 -1;09515 -1;12784 -1;12760 -1;13565 -1;07572 -1;12762 -1;10315 -1;13528 -1;10367 -1;13562 -1;13527 -1;14640 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02536 P003.1128;05418 P003.1112;07572 P003.1113;07573 P003.1114;10315 P003.1115;09515 P003.1116;10367 P003.1117;12760 P003.1118;13527 P003.1119;09518 P003.1120;12762 P003.1121;10370 P003.1122;13528 P003.1123;12784 P003.1124;13562 P003.1125;13565 P003.1141;14640 P003.1127"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02527 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-7997575) 67108864, degreeTerms% "02527 1;02532 -1;05473 -1;09573 -1;09609 -1;12811 -1;07591 -1;10351 -1;12810 -1;13577 -1;07572 -1;12762 -1;10315 -1;13528 -1;10367 -1;13562 -1;13527 -1;14640 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02532 P003.1142;05473 P003.1129;07572 P003.1113;09609 P003.1130;10315 P003.1115;07591 P003.1131;10367 P003.1117;12810 P003.1132;13527 P003.1119;09573 P003.1143;12762 P003.1121;12811 P003.1144;13528 P003.1123;10351 P003.1135;13562 P003.1125;13577 P003.1136;14640 P003.1127"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05442 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (829999) 67108864, degreeTerms% "05442 1;05448 -1;16338 -1;17116 -1;17121 -1;18722 -1;18220 -1;19106 -1;22332 -1;22973 -1;18230 -1;22338 -1;19119 -1;22978 -1;25673 -1;26179 -1;26184 -1;27030 -1;24553 -1;24902 -1;24913 -1;27317 -1;27526 -1;27831 -1;28496 -1;29157 -1;27536 -1;28503 -1;27843 -1;29165 -1;29690 -1;29804 -1;29808 -1;29896 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05448 P003.1112;16338 R003.1018;17116 R003.1019;17121 R003.1020;18722 R003.1021;18220 R003.1022;19106 R003.1023;22332 R003.1024;22973 R003.1025;18230 R003.1026;22338 R003.1027;19119 R003.1028;22978 R003.1029;25673 R003.1030;26179 R003.1031;26184 R003.1032;27030 R003.1033;24553 R003.1034;24902 R003.1035;24913 R003.1036;27317 R003.1037;27526 R003.1038;27831 R003.1039;28496 R003.1040;29157 R003.1041;27536 R003.1042;28503 R003.1043;27843 R003.1044;29165 R003.1045;29690 R003.1046;29804 R003.1047;29808 R003.1048;29896 R003.1049"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05442 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1365331) 33554432, degreeTerms% "05442 1;05447 -1;16902 -1;17116 -1;18619 -1;18722 -1;18967 -1;19106 -1;22891 -1;22973 -1;22156 -1;22338 -1;22895 -1;22978 -1;26069 -1;26179 -1;26992 -1;27030 -1;24863 -1;24902 -1;27295 -1;27317 -1;27765 -1;27831 -1;29091 -1;29157 -1;28448 -1;28503 -1;29099 -1;29165 -1;29738 -1;29804 -1;29850 -1;29896 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05447 P003.1112;16902 R003.1050;17116 R003.1019;18619 R003.1051;18722 R003.1021;18967 R003.1052;19106 R003.1023;22891 R003.1053;22973 R003.1025;22156 R003.1054;22338 R003.1027;22895 R003.1055;22978 R003.1029;26069 R003.1056;26179 R003.1031;26992 R003.1057;27030 R003.1033;24863 R003.1058;24902 R003.1035;27295 R003.1059;27317 R003.1037;27765 R003.1060;27831 R003.1039;29091 R003.1061;29157 R003.1041;28448 R003.1062;28503 R003.1043;29099 R003.1063;29165 R003.1045;29738 R003.1064;29804 R003.1047;29850 R003.1065;29896 R003.1049"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows05712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05442 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (585423) 67108864, degreeTerms% "05442 1;05446 -1;16905 -1;17121 -1;18619 -1;18722 -1;22150 -1;22332 -1;22891 -1;22973 -1;18971 -1;19119 -1;22895 -1;22978 -1;26074 -1;26184 -1;26992 -1;27030 -1;24865 -1;24913 -1;27295 -1;27317 -1;28441 -1;28496 -1;29091 -1;29157 -1;27774 -1;27843 -1;29099 -1;29165 -1;29742 -1;29808 -1;29850 -1;29896 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05446 P003.1112;16905 R003.1066;17121 R003.1020;18619 R003.1051;18722 R003.1021;22150 R003.1067;22332 R003.1024;22891 R003.1053;22973 R003.1025;18971 R003.1068;19119 R003.1028;22895 R003.1055;22978 R003.1029;26074 R003.1069;26184 R003.1032;26992 R003.1057;27030 R003.1033;24865 R003.1070;24913 R003.1036;27295 R003.1059;27317 R003.1037;28441 R003.1071;28496 R003.1040;29091 R003.1061;29157 R003.1041;27774 R003.1072;27843 R003.1044;29099 R003.1063;29165 R003.1045;29742 R003.1073;29808 R003.1048;29850 R003.1065;29896 R003.1049"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05442 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-14216499) 67108864, degreeTerms% "05442 1;05445 -1;17976 -1;18220 -1;18967 -1;19106 -1;22150 -1;22332 -1;22891 -1;22973 -1;24628 -1;25673 -1;26069 -1;26179 -1;26074 -1;26184 -1;26992 -1;27030 -1;27446 -1;27526 -1;27765 -1;27831 -1;28441 -1;28496 -1;29091 -1;29157 -1;29668 -1;29690 -1;29738 -1;29804 -1;29742 -1;29808 -1;29850 -1;29896 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05445 P003.1112;17976 R003.1090;18220 R003.1022;18967 R003.1052;19106 R003.1023;22150 R003.1067;22332 R003.1024;22891 R003.1053;22973 R003.1025;24628 R003.1075;25673 R003.1030;26069 R003.1056;26179 R003.1031;26074 R003.1069;26184 R003.1032;26992 R003.1057;27030 R003.1033;27446 R003.1076;27526 R003.1038;27765 R003.1060;27831 R003.1039;28441 R003.1071;28496 R003.1040;29091 R003.1061;29157 R003.1041;29668 R003.1077;29690 R003.1046;29738 R003.1064;29804 R003.1047;29742 R003.1073;29808 R003.1048;29850 R003.1065;29896 R003.1049"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05442 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2337619) 16777216, degreeTerms% "05442 1;05444 -1;17984 -1;18230 -1;22156 -1;22338 -1;18971 -1;19119 -1;22895 -1;22978 -1;24628 -1;25673 -1;26069 -1;26179 -1;26074 -1;26184 -1;26992 -1;27030 -1;27458 -1;27536 -1;28448 -1;28503 -1;27774 -1;27843 -1;29099 -1;29165 -1;29668 -1;29690 -1;29738 -1;29804 -1;29742 -1;29808 -1;29850 -1;29896 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05444 P003.1112;17984 R003.1078;18230 R003.1026;22156 R003.1054;22338 R003.1027;18971 R003.1068;19119 R003.1028;22895 R003.1055;22978 R003.1029;24628 R003.1075;25673 R003.1030;26069 R003.1056;26179 R003.1031;26074 R003.1069;26184 R003.1032;26992 R003.1057;27030 R003.1033;27458 R003.1079;27536 R003.1042;28448 R003.1062;28503 R003.1043;27774 R003.1072;27843 R003.1044;29099 R003.1063;29165 R003.1045;29668 R003.1077;29690 R003.1046;29738 R003.1064;29804 R003.1047;29742 R003.1073;29808 R003.1048;29850 R003.1065;29896 R003.1049"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05442 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2456691) 67108864, degreeTerms% "05442 1;05443 -1;24471 -1;24553 -1;24863 -1;24902 -1;24865 -1;24913 -1;27295 -1;27317 -1;27446 -1;27526 -1;27765 -1;27831 -1;28441 -1;28496 -1;29091 -1;29157 -1;27458 -1;27536 -1;28448 -1;28503 -1;27774 -1;27843 -1;29099 -1;29165 -1;29668 -1;29690 -1;29738 -1;29804 -1;29742 -1;29808 -1;29850 -1;29896 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05443 P003.1112;24471 R003.1080;24553 R003.1034;24863 R003.1058;24902 R003.1035;24865 R003.1070;24913 R003.1036;27295 R003.1059;27317 R003.1037;27446 R003.1076;27526 R003.1038;27765 R003.1060;27831 R003.1039;28441 R003.1071;28496 R003.1040;29091 R003.1061;29157 R003.1041;27458 R003.1079;27536 R003.1042;28448 R003.1062;28503 R003.1043;27774 R003.1072;27843 R003.1044;29099 R003.1063;29165 R003.1045;29668 R003.1077;29690 R003.1046;29738 R003.1064;29804 R003.1047;29742 R003.1073;29808 R003.1048;29850 R003.1065;29896 R003.1049"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05449 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4183227) 33554432, degreeTerms% "05449 1;05453 -1;16339 -1;17124 -2;18723 -1;18237 -2;19122 -2;22341 -2;22982 -2;25682 -1;26188 -2;27031 -1;24543 -1;24903 -2;27318 -1;27527 -2;27832 -2;28505 -2;29167 -2;29691 -1;29810 -2;29897 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05453 P003.1112;16339 R003.1018;17124 R003.1019;17124 R003.1020;18723 R003.1021;18237 R003.1022;19122 R003.1023;22341 R003.1024;22982 R003.1025;18237 R003.1026;22341 R003.1027;19122 R003.1028;22982 R003.1029;25682 R003.1030;26188 R003.1031;26188 R003.1032;27031 R003.1033;24543 R003.1034;24903 R003.1035;24903 R003.1036;27318 R003.1037;27527 R003.1038;27832 R003.1039;28505 R003.1040;29167 R003.1041;27527 R003.1042;28505 R003.1043;27832 R003.1044;29167 R003.1045;29691 R003.1046;29810 R003.1047;29810 R003.1048;29897 R003.1049"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05449 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (64163) 4194304, degreeTerms% "05449 1;05452 -1;16908 -1;17124 -1;18620 -1;18723 -1;18973 -1;19122 -1;22898 -2;22982 -2;22160 -1;22341 -1;26078 -1;26188 -1;26993 -1;27031 -1;24856 -1;24903 -1;27290 -1;27318 -1;27766 -1;27832 -1;29101 -2;29167 -2;28450 -1;28505 -1;29744 -1;29810 -1;29851 -1;29897 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05452 R003.1081;16908 R003.1050;17124 R003.1019;18620 R003.1051;18723 R003.1021;18973 R003.1052;19122 R003.1023;22898 R003.1053;22982 R003.1025;22160 R003.1054;22341 R003.1027;22898 R003.1055;22982 R003.1029;26078 R003.1056;26188 R003.1031;26993 R003.1057;27031 R003.1033;24856 R003.1085;24903 R003.1035;27290 R003.1086;27318 R003.1037;27766 R003.1060;27832 R003.1039;29101 R003.1061;29167 R003.1041;28450 R003.1062;28505 R003.1043;29101 R003.1063;29167 R003.1045;29744 R003.1064;29810 R003.1047;29851 R003.1065;29897 R003.1049"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05449 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (64163) 4194304, degreeTerms% "05449 1;05452 -1;16908 -1;17124 -1;18620 -1;18723 -1;22160 -1;22341 -1;22898 -2;22982 -2;18973 -1;19122 -1;26078 -1;26188 -1;26993 -1;27031 -1;24856 -1;24903 -1;27290 -1;27318 -1;28450 -1;28505 -1;29101 -2;29167 -2;27766 -1;27832 -1;29744 -1;29810 -1;29851 -1;29897 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05452 R003.1081;16908 R003.1050;17124 R003.1019;18620 R003.1051;18723 R003.1021;18973 R003.1052;19122 R003.1023;22898 R003.1053;22982 R003.1025;22160 R003.1054;22341 R003.1027;22898 R003.1055;22982 R003.1029;26078 R003.1056;26188 R003.1031;26993 R003.1057;27031 R003.1033;24856 R003.1085;24903 R003.1035;27290 R003.1086;27318 R003.1037;27766 R003.1060;27832 R003.1039;29101 R003.1061;29167 R003.1041;28450 R003.1062;28505 R003.1043;29101 R003.1063;29167 R003.1045;29744 R003.1064;29810 R003.1047;29851 R003.1065;29897 R003.1049"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05449 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4978879) 67108864, degreeTerms% "05449 1;05451 -1;17985 -1;18237 -1;18973 -1;19122 -1;22160 -1;22341 -1;22898 -1;22982 -1;24645 -1;25682 -1;26078 -2;26188 -2;26993 -1;27031 -1;27449 -1;27527 -1;27766 -1;27832 -1;28450 -1;28505 -1;29101 -1;29167 -1;29669 -1;29691 -1;29744 -2;29810 -2;29851 -1;29897 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05451 R003.1081;17985 R003.1074;18237 R003.1022;18973 R003.1052;19122 R003.1023;22160 R003.1067;22341 R003.1024;22898 R003.1053;22982 R003.1025;24645 R003.1075;25682 R003.1030;26078 R003.1056;26188 R003.1031;26078 R003.1069;26188 R003.1032;26993 R003.1057;27031 R003.1033;27449 R003.1083;27527 R003.1038;27766 R003.1060;27832 R003.1039;28450 R003.1071;28505 R003.1040;29101 R003.1061;29167 R003.1041;29669 R003.1077;29691 R003.1046;29744 R003.1064;29810 R003.1047;29744 R003.1073;29810 R003.1048;29851 R003.1065;29897 R003.1049"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05449 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4978879) 67108864, degreeTerms% "05449 1;05451 -1;17985 -1;18237 -1;22160 -1;22341 -1;18973 -1;19122 -1;22898 -1;22982 -1;24645 -1;25682 -1;26078 -2;26188 -2;26993 -1;27031 -1;27449 -1;27527 -1;28450 -1;28505 -1;27766 -1;27832 -1;29101 -1;29167 -1;29669 -1;29691 -1;29744 -2;29810 -2;29851 -1;29897 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05451 R003.1081;17985 R003.1074;18237 R003.1022;18973 R003.1052;19122 R003.1023;22160 R003.1067;22341 R003.1024;22898 R003.1053;22982 R003.1025;24645 R003.1075;25682 R003.1030;26078 R003.1056;26188 R003.1031;26078 R003.1069;26188 R003.1032;26993 R003.1057;27031 R003.1033;27449 R003.1083;27527 R003.1038;27766 R003.1060;27832 R003.1039;28450 R003.1071;28505 R003.1040;29101 R003.1061;29167 R003.1041;29669 R003.1077;29691 R003.1046;29744 R003.1064;29810 R003.1047;29744 R003.1073;29810 R003.1048;29851 R003.1065;29897 R003.1049"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05449 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2469135) 67108864, degreeTerms% "05449 1;05450 -1;24462 -1;24543 -1;24856 -2;24903 -2;27290 -1;27318 -1;27449 -2;27527 -2;27766 -2;27832 -2;28450 -2;28505 -2;29101 -2;29167 -2;29669 -1;29691 -1;29744 -2;29810 -2;29851 -1;29897 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05450 P003.1112;24462 R003.1080;24543 R003.1034;24856 R003.1085;24903 R003.1035;24856 R003.1070;24903 R003.1036;27290 R003.1086;27318 R003.1037;27449 R003.1083;27527 R003.1038;27766 R003.1060;27832 R003.1039;28450 R003.1071;28505 R003.1040;29101 R003.1061;29167 R003.1041;27449 R003.1079;27527 R003.1042;28450 R003.1062;28505 R003.1043;27766 R003.1072;27832 R003.1044;29101 R003.1063;29167 R003.1045;29669 R003.1077;29691 R003.1046;29744 R003.1064;29810 R003.1047;29744 R003.1073;29810 R003.1048;29851 R003.1065;29897 R003.1049"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05454 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-13025117) 67108864, degreeTerms% "05454 1;05458 -1;16341 -1;17125 -2;18724 -1;18240 -2;19124 -2;22342 -2;22984 -2;25685 -1;26190 -2;27034 -1;24546 -1;24906 -2;27321 -1;27529 -2;27835 -2;28509 -2;29172 -2;29693 -1;29811 -2;29898 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05458 P003.1112;16341 R003.1018;17125 R003.1019;17125 R003.1020;18724 R003.1021;18240 R003.1022;19124 R003.1023;22342 R003.1024;22984 R003.1025;18240 R003.1026;22342 R003.1027;19124 R003.1028;22984 R003.1029;25685 R003.1030;26190 R003.1031;26190 R003.1032;27034 R003.1033;24546 R003.1034;24906 R003.1035;24906 R003.1036;27321 R003.1037;27529 R003.1038;27835 R003.1039;28509 R003.1040;29172 R003.1041;27529 R003.1042;28509 R003.1043;27835 R003.1044;29172 R003.1045;29693 R003.1046;29811 R003.1047;29811 R003.1048;29898 R003.1049"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05454 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-654027) 16777216, degreeTerms% "05454 1;05457 -1;16901 -1;17125 -1;18621 -1;18724 -1;18974 -1;19124 -1;22899 -2;22984 -2;22161 -1;22342 -1;26080 -1;26190 -1;26996 -1;27034 -1;24859 -1;24906 -1;27292 -1;27321 -1;27768 -1;27835 -1;29106 -2;29172 -2;28454 -1;28509 -1;29745 -1;29811 -1;29852 -1;29898 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05457 R003.1081;16901 R003.1093;17125 R003.1019;18621 R003.1051;18724 R003.1021;18974 R003.1052;19124 R003.1023;22899 R003.1053;22984 R003.1025;22161 R003.1054;22342 R003.1027;22899 R003.1055;22984 R003.1029;26080 R003.1056;26190 R003.1031;26996 R003.1057;27034 R003.1033;24859 R003.1085;24906 R003.1035;27292 R003.1086;27321 R003.1037;27768 R003.1060;27835 R003.1039;29106 R003.1061;29172 R003.1041;28454 R003.1062;28509 R003.1043;29106 R003.1063;29172 R003.1045;29745 R003.1064;29811 R003.1047;29852 R003.1065;29898 R003.1049"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05454 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-654027) 16777216, degreeTerms% "05454 1;05457 -1;16901 -1;17125 -1;18621 -1;18724 -1;22161 -1;22342 -1;22899 -2;22984 -2;18974 -1;19124 -1;26080 -1;26190 -1;26996 -1;27034 -1;24859 -1;24906 -1;27292 -1;27321 -1;28454 -1;28509 -1;29106 -2;29172 -2;27768 -1;27835 -1;29745 -1;29811 -1;29852 -1;29898 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05457 R003.1081;16901 R003.1093;17125 R003.1019;18621 R003.1051;18724 R003.1021;18974 R003.1052;19124 R003.1023;22899 R003.1053;22984 R003.1025;22161 R003.1054;22342 R003.1027;22899 R003.1055;22984 R003.1029;26080 R003.1056;26190 R003.1031;26996 R003.1057;27034 R003.1033;24859 R003.1085;24906 R003.1035;27292 R003.1086;27321 R003.1037;27768 R003.1060;27835 R003.1039;29106 R003.1061;29172 R003.1041;28454 R003.1062;28509 R003.1043;29106 R003.1063;29172 R003.1045;29745 R003.1064;29811 R003.1047;29852 R003.1065;29898 R003.1049"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05454 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-21976631) 67108864, degreeTerms% "05454 1;05456 -1;17987 -1;18240 -1;18974 -1;19124 -1;22161 -1;22342 -1;22899 -1;22984 -1;24646 -1;25685 -1;26080 -2;26190 -2;26996 -1;27034 -1;27451 -1;27529 -1;27768 -1;27835 -1;28454 -1;28509 -1;29106 -1;29172 -1;29671 -1;29693 -1;29745 -2;29811 -2;29852 -1;29898 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05456 R003.1081;17987 R003.1074;18240 R003.1022;18974 R003.1052;19124 R003.1023;22161 R003.1067;22342 R003.1024;22899 R003.1053;22984 R003.1025;24646 R003.1075;25685 R003.1030;26080 R003.1056;26190 R003.1031;26080 R003.1069;26190 R003.1032;26996 R003.1057;27034 R003.1033;27451 R003.1083;27529 R003.1038;27768 R003.1060;27835 R003.1039;28454 R003.1071;28509 R003.1040;29106 R003.1061;29172 R003.1041;29671 R003.1077;29693 R003.1046;29745 R003.1064;29811 R003.1047;29745 R003.1073;29811 R003.1048;29852 R003.1065;29898 R003.1049"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05454 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-21976631) 67108864, degreeTerms% "05454 1;05456 -1;17987 -1;18240 -1;22161 -1;22342 -1;18974 -1;19124 -1;22899 -1;22984 -1;24646 -1;25685 -1;26080 -2;26190 -2;26996 -1;27034 -1;27451 -1;27529 -1;28454 -1;28509 -1;27768 -1;27835 -1;29106 -1;29172 -1;29671 -1;29693 -1;29745 -2;29811 -2;29852 -1;29898 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05456 R003.1081;17987 R003.1074;18240 R003.1022;18974 R003.1052;19124 R003.1023;22161 R003.1067;22342 R003.1024;22899 R003.1053;22984 R003.1025;24646 R003.1075;25685 R003.1030;26080 R003.1056;26190 R003.1031;26080 R003.1069;26190 R003.1032;26996 R003.1057;27034 R003.1033;27451 R003.1083;27529 R003.1038;27768 R003.1060;27835 R003.1039;28454 R003.1071;28509 R003.1040;29106 R003.1061;29172 R003.1041;29671 R003.1077;29693 R003.1046;29745 R003.1064;29811 R003.1047;29745 R003.1073;29811 R003.1048;29852 R003.1065;29898 R003.1049"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05454 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (5450201) 33554432, degreeTerms% "05454 1;05455 -1;24464 -1;24546 -1;24859 -2;24906 -2;27292 -1;27321 -1;27451 -2;27529 -2;27768 -2;27835 -2;28454 -2;28509 -2;29106 -2;29172 -2;29671 -1;29693 -1;29745 -2;29811 -2;29852 -1;29898 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05455 P003.1112;24464 R003.1080;24546 R003.1034;24859 R003.1085;24906 R003.1035;24859 R003.1070;24906 R003.1036;27292 R003.1086;27321 R003.1037;27451 R003.1083;27529 R003.1038;27768 R003.1060;27835 R003.1039;28454 R003.1071;28509 R003.1040;29106 R003.1061;29172 R003.1041;27451 R003.1079;27529 R003.1042;28454 R003.1062;28509 R003.1043;27768 R003.1072;27835 R003.1044;29106 R003.1063;29172 R003.1045;29671 R003.1077;29693 R003.1046;29745 R003.1064;29811 R003.1047;29745 R003.1073;29811 R003.1048;29852 R003.1065;29898 R003.1049"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows05728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05744

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05459 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-9867231) 67108864, degreeTerms% "05459 1;05465 -1;16342 -1;17126 -1;17127 -1;18726 -1;18241 -1;19125 -1;22343 -1;22985 -1;18238 -1;22344 -1;19127 -1;22988 -1;25684 -1;26191 -1;26194 -1;27035 -1;24547 -1;24907 -1;24909 -1;27322 -1;27530 -1;27836 -1;28510 -1;29173 -1;27533 -1;28511 -1;27839 -1;29174 -1;29694 -1;29812 -1;29813 -1;29899 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05465 P003.1112;16342 R003.1018;17126 R003.1019;17127 R003.1020;18726 R003.1021;18241 R003.1022;19125 R003.1023;22343 R003.1024;22985 R003.1025;18238 R003.1026;22344 R003.1027;19127 R003.1028;22988 R003.1029;25684 R003.1094;26191 R003.1031;26194 R003.1032;27035 R003.1033;24547 R003.1034;24907 R003.1035;24909 R003.1036;27322 R003.1037;27530 R003.1038;27836 R003.1039;28510 R003.1040;29173 R003.1041;27533 R003.1042;28511 R003.1043;27839 R003.1044;29174 R003.1045;29694 R003.1046;29812 R003.1047;29813 R003.1048;29899 R003.1049"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05459 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (330829) 33554432, degreeTerms% "05459 1;05464 -1;16906 -1;17126 -1;18623 -1;18726 -1;18975 -1;19125 -1;22900 -1;22985 -1;22163 -1;22344 -1;22902 -1;22988 -1;26081 -1;26191 -1;26997 -1;27035 -1;24861 -1;24907 -1;27294 -1;27322 -1;27769 -1;27836 -1;29107 -1;29173 -1;28456 -1;28511 -1;29108 -1;29174 -1;29746 -1;29812 -1;29853 -1;29899 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05464 P003.1112;16906 R003.1093;17126 R003.1019;18623 R003.1051;18726 R003.1021;18975 R003.1052;19125 R003.1023;22900 R003.1053;22985 R003.1025;22163 R003.1054;22344 R003.1027;22902 R003.1055;22988 R003.1029;26081 R003.1056;26191 R003.1031;26997 R003.1057;27035 R003.1033;24861 R003.1085;24907 R003.1035;27294 R003.1086;27322 R003.1037;27769 R003.1060;27836 R003.1039;29107 R003.1061;29173 R003.1041;28456 R003.1062;28511 R003.1043;29108 R003.1063;29174 R003.1045;29746 R003.1064;29812 R003.1047;29853 R003.1065;29899 R003.1049"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05459 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1604403) 67108864, degreeTerms% "05459 1;05463 -1;16910 -1;17127 -1;18623 -1;18726 -1;22162 -1;22343 -1;22900 -1;22985 -1;18976 -1;19127 -1;22902 -1;22988 -1;26084 -1;26194 -1;26997 -1;27035 -1;24862 -1;24909 -1;27294 -1;27322 -1;28455 -1;28510 -1;29107 -1;29173 -1;27772 -1;27839 -1;29108 -1;29174 -1;29747 -1;29813 -1;29853 -1;29899 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05463 P003.1112;16910 R003.1066;17127 R003.1020;18623 R003.1051;18726 R003.1021;22162 R003.1067;22343 R003.1024;22900 R003.1053;22985 R003.1025;18976 R003.1068;19127 R003.1028;22902 R003.1055;22988 R003.1029;26084 R003.1069;26194 R003.1032;26997 R003.1057;27035 R003.1033;24862 R003.1070;24909 R003.1036;27294 R003.1086;27322 R003.1037;28455 R003.1071;28510 R003.1040;29107 R003.1061;29173 R003.1041;27772 R003.1072;27839 R003.1044;29108 R003.1063;29174 R003.1045;29747 R003.1073;29813 R003.1048;29853 R003.1065;29899 R003.1049"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05459 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-15813751) 67108864, degreeTerms% "05459 1;05462 -1;17988 -1;18241 -1;18975 -1;19125 -1;22162 -1;22343 -1;22900 -1;22985 -1;24639 -1;25684 -1;26081 -1;26191 -1;26084 -1;26194 -1;26997 -1;27035 -1;27452 -1;27530 -1;27769 -1;27836 -1;28455 -1;28510 -1;29107 -1;29173 -1;29672 -1;29694 -1;29746 -1;29812 -1;29747 -1;29813 -1;29853 -1;29899 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05462 P003.1112;17988 R003.1074;18241 R003.1022;18975 R003.1052;19125 R003.1023;22162 R003.1067;22343 R003.1024;22900 R003.1053;22985 R003.1025;24639 R003.1095;25684 R003.1094;26081 R003.1056;26191 R003.1031;26084 R003.1069;26194 R003.1032;26997 R003.1057;27035 R003.1033;27452 R003.1083;27530 R003.1038;27769 R003.1060;27836 R003.1039;28455 R003.1071;28510 R003.1040;29107 R003.1061;29173 R003.1041;29672 R003.1077;29694 R003.1046;29746 R003.1064;29812 R003.1047;29747 R003.1073;29813 R003.1048;29853 R003.1065;29899 R003.1049"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05459 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1281757) 8388608, degreeTerms% "05459 1;05461 -1;17982 -1;18238 -1;22163 -1;22344 -1;18976 -1;19127 -1;22902 -1;22988 -1;24639 -1;25684 -1;26081 -1;26191 -1;26084 -1;26194 -1;26997 -1;27035 -1;27455 -1;27533 -1;28456 -1;28511 -1;27772 -1;27839 -1;29108 -1;29174 -1;29672 -1;29694 -1;29746 -1;29812 -1;29747 -1;29813 -1;29853 -1;29899 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05461 P003.1112;17982 R003.1096;18238 R003.1026;22163 R003.1054;22344 R003.1027;18976 R003.1068;19127 R003.1028;22902 R003.1055;22988 R003.1029;24639 R003.1095;25684 R003.1094;26081 R003.1056;26191 R003.1031;26084 R003.1069;26194 R003.1032;26997 R003.1057;27035 R003.1033;27455 R003.1079;27533 R003.1042;28456 R003.1062;28511 R003.1043;27772 R003.1072;27839 R003.1044;29108 R003.1063;29174 R003.1045;29672 R003.1077;29694 R003.1046;29746 R003.1064;29812 R003.1047;29747 R003.1073;29813 R003.1048;29853 R003.1065;29899 R003.1049"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05459 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-982131) 33554432, degreeTerms% "05459 1;05460 -1;24465 -1;24547 -1;24861 -1;24907 -1;24862 -1;24909 -1;27294 -1;27322 -1;27452 -1;27530 -1;27769 -1;27836 -1;28455 -1;28510 -1;29107 -1;29173 -1;27455 -1;27533 -1;28456 -1;28511 -1;27772 -1;27839 -1;29108 -1;29174 -1;29672 -1;29694 -1;29746 -1;29812 -1;29747 -1;29813 -1;29853 -1;29899 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05460 P003.1112;24465 R003.1080;24547 R003.1034;24861 R003.1085;24907 R003.1035;24862 R003.1070;24909 R003.1036;27294 R003.1086;27322 R003.1037;27452 R003.1083;27530 R003.1038;27769 R003.1060;27836 R003.1039;28455 R003.1071;28510 R003.1040;29107 R003.1061;29173 R003.1041;27455 R003.1079;27533 R003.1042;28456 R003.1062;28511 R003.1043;27772 R003.1072;27839 R003.1044;29108 R003.1063;29174 R003.1045;29672 R003.1077;29694 R003.1046;29746 R003.1064;29812 R003.1047;29747 R003.1073;29813 R003.1048;29853 R003.1065;29899 R003.1049"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02521 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1486641) 67108864, degreeTerms% "02521 1;02524 -1;05470 -1;07568 -2;10358 -1;09606 -2;10312 -2;12799 -2;13524 -2;12820 -1;13569 -2;14637 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02524 P003.1128;05470 P003.1129;07568 P003.1113;09606 P003.1130;10312 P003.1115;07568 P003.1131;10358 P003.1117;12799 P003.1132;13524 P003.1119;09606 P003.1133;12799 P003.1121;12820 R003.1097;13569 P003.1123;10312 P003.1135;13524 P003.1125;13569 P003.1136;14637 P003.1127"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02521 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (389681) 67108864, degreeTerms% "02521 1;02523 -1;05414 -1;07568 -1;09511 -1;10358 -1;07598 -1;10312 -1;12751 -2;13524 -2;09537 -1;12799 -1;10401 -1;13569 -1;13619 -1;14637 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02523 P003.1111;05414 P003.1112;07568 P003.1113;07598 P003.1114;10312 P003.1115;09511 P003.1116;10358 P003.1117;12751 P003.1118;13524 P003.1119;09537 P003.1120;12799 P003.1121;10401 P003.1122;13569 P003.1123;12751 P003.1124;13524 P003.1125;13619 P003.1126;14637 P003.1127"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02521 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (389681) 67108864, degreeTerms% "02521 1;02523 -1;05414 -1;07568 -1;09511 -1;10358 -1;09537 -1;12799 -1;12751 -2;13524 -2;07598 -1;10312 -1;10401 -1;13569 -1;13619 -1;14637 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02523 P003.1111;05414 P003.1112;07568 P003.1113;07598 P003.1114;10312 P003.1115;09511 P003.1116;10358 P003.1117;12751 P003.1118;13524 P003.1119;09537 P003.1120;12799 P003.1121;10401 P003.1122;13569 P003.1123;12751 P003.1124;13524 P003.1125;13619 P003.1126;14637 P003.1127"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02521 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (104827) 16777216, degreeTerms% "02521 1;02522 -1;05481 -1;09606 -1;07598 -1;10312 -1;09537 -1;12799 -1;12751 -1;13524 -1;07624 -1;12820 -1;10401 -2;13569 -2;13619 -1;14637 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02522 P003.1111;05481 P003.1137;07598 P003.1114;09606 P003.1130;10312 P003.1115;09537 P003.1138;12751 P003.1118;12799 P003.1132;13524 P003.1119;07624 R003.1098;10401 P003.1122;12820 R003.1097;13569 P003.1123;10401 P003.1140;13619 P003.1126;13569 P003.1136;14637 P003.1127"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02521 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (104827) 16777216, degreeTerms% "02521 1;02522 -1;05481 -1;09606 -1;09537 -1;12799 -1;07598 -1;10312 -1;12751 -1;13524 -1;07624 -1;12820 -1;10401 -2;13569 -2;13619 -1;14637 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02522 P003.1111;05481 P003.1137;07598 P003.1114;09606 P003.1130;10312 P003.1115;09537 P003.1138;12751 P003.1118;12799 P003.1132;13524 P003.1119;07624 R003.1098;10401 P003.1122;12820 R003.1097;13569 P003.1123;10401 P003.1140;13619 P003.1126;13569 P003.1136;14637 P003.1127"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05466 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3334699) 67108864, degreeTerms% "05466 1;05470 -1;16343 -1;17128 -2;18727 -1;18249 -2;19133 -2;22346 -2;22995 -2;25694 -1;26201 -2;27048 -1;24555 -1;24921 -2;27332 -1;27540 -2;27853 -2;28527 -2;29197 -2;29695 -1;29814 -2;29900 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05470 P003.1112;16343 R003.1018;17128 R003.1019;17128 R003.1020;18727 R003.1021;18249 R003.1022;19133 R003.1023;22346 R003.1024;22995 R003.1025;18249 R003.1026;22346 R003.1027;19133 R003.1028;22995 R003.1029;25694 R003.1030;26201 R003.1031;26201 R003.1032;27048 R003.1033;24555 R003.1034;24921 R003.1035;24921 R003.1036;27332 R003.1037;27540 R003.1038;27853 R003.1039;28527 R003.1040;29197 R003.1041;27540 R003.1042;28527 R003.1043;27853 R003.1044;29197 R003.1045;29695 R003.1046;29814 R003.1047;29814 R003.1048;29900 R003.1049"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05466 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-587685) 16777216, degreeTerms% "05466 1;05469 -1;16896 -1;17128 -1;18624 -1;18727 -1;18977 -1;19133 -1;22903 -2;22995 -2;22166 -1;22346 -1;26091 -1;26201 -1;27010 -1;27048 -1;24856 -1;24921 -1;27296 -1;27332 -1;27766 -1;27853 -1;29131 -2;29197 -2;28472 -1;28527 -1;29748 -1;29814 -1;29854 -1;29900 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05469 R003.1081;16896 R003.1093;17128 R003.1019;18624 R003.1051;18727 R003.1021;18977 R003.1052;19133 R003.1023;22903 R003.1053;22995 R003.1025;22166 R003.1054;22346 R003.1027;22903 R003.1055;22995 R003.1029;26091 R003.1056;26201 R003.1031;27010 R003.1057;27048 R003.1033;24856 R003.1099;24921 R003.1035;27296 R003.1086;27332 R003.1037;27766 R003.1100;27853 R003.1039;29131 R003.1061;29197 R003.1041;28472 R003.1062;28527 R003.1043;29131 R003.1063;29197 R003.1045;29748 R003.1064;29814 R003.1047;29854 R003.1065;29900 R003.1049"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05466 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-587685) 16777216, degreeTerms% "05466 1;05469 -1;16896 -1;17128 -1;18624 -1;18727 -1;22166 -1;22346 -1;22903 -2;22995 -2;18977 -1;19133 -1;26091 -1;26201 -1;27010 -1;27048 -1;24856 -1;24921 -1;27296 -1;27332 -1;28472 -1;28527 -1;29131 -2;29197 -2;27766 -1;27853 -1;29748 -1;29814 -1;29854 -1;29900 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05469 R003.1081;16896 R003.1093;17128 R003.1019;18624 R003.1051;18727 R003.1021;18977 R003.1052;19133 R003.1023;22903 R003.1053;22995 R003.1025;22166 R003.1054;22346 R003.1027;22903 R003.1055;22995 R003.1029;26091 R003.1056;26201 R003.1031;27010 R003.1057;27048 R003.1033;24856 R003.1099;24921 R003.1035;27296 R003.1086;27332 R003.1037;27766 R003.1100;27853 R003.1039;29131 R003.1061;29197 R003.1041;28472 R003.1062;28527 R003.1043;29131 R003.1063;29197 R003.1045;29748 R003.1064;29814 R003.1047;29854 R003.1065;29900 R003.1049"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05466 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-5463745) 67108864, degreeTerms% "05466 1;05468 -1;17989 -1;18249 -1;18977 -1;19133 -1;22166 -1;22346 -1;22903 -1;22995 -1;24647 -1;25694 -1;26091 -2;26201 -2;27010 -1;27048 -1;27461 -1;27540 -1;27766 -1;27853 -1;28472 -1;28527 -1;29131 -1;29197 -1;29673 -1;29695 -1;29748 -2;29814 -2;29854 -1;29900 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05468 R003.1081;17989 R003.1074;18249 R003.1022;18977 R003.1052;19133 R003.1023;22166 R003.1067;22346 R003.1024;22903 R003.1053;22995 R003.1025;24647 R003.1075;25694 R003.1030;26091 R003.1056;26201 R003.1031;26091 R003.1069;26201 R003.1032;27010 R003.1057;27048 R003.1033;27461 R003.1083;27540 R003.1038;27766 R003.1100;27853 R003.1039;28472 R003.1071;28527 R003.1040;29131 R003.1061;29197 R003.1041;29673 R003.1077;29695 R003.1046;29748 R003.1064;29814 R003.1047;29748 R003.1073;29814 R003.1048;29854 R003.1065;29900 R003.1049"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05466 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-5463745) 67108864, degreeTerms% "05466 1;05468 -1;17989 -1;18249 -1;22166 -1;22346 -1;18977 -1;19133 -1;22903 -1;22995 -1;24647 -1;25694 -1;26091 -2;26201 -2;27010 -1;27048 -1;27461 -1;27540 -1;28472 -1;28527 -1;27766 -1;27853 -1;29131 -1;29197 -1;29673 -1;29695 -1;29748 -2;29814 -2;29854 -1;29900 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05468 R003.1081;17989 R003.1074;18249 R003.1022;18977 R003.1052;19133 R003.1023;22166 R003.1067;22346 R003.1024;22903 R003.1053;22995 R003.1025;24647 R003.1075;25694 R003.1030;26091 R003.1056;26201 R003.1031;26091 R003.1069;26201 R003.1032;27010 R003.1057;27048 R003.1033;27461 R003.1083;27540 R003.1038;27766 R003.1100;27853 R003.1039;28472 R003.1071;28527 R003.1040;29131 R003.1061;29197 R003.1041;29673 R003.1077;29695 R003.1046;29748 R003.1064;29814 R003.1047;29748 R003.1073;29814 R003.1048;29854 R003.1065;29900 R003.1049"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05744
end
