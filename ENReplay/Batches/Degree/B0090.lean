module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701
public import ENReplay.Keys.P013
public import ENReplay.Keys.P016
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P024
public import ENReplay.Keys.P027

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05760

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05466 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-411843) 4194304, degreeTerms% "05466 1;05467 -1;24473 -1;24555 -1;24856 -2;24921 -2;27296 -1;27332 -1;27461 -2;27540 -2;27766 -2;27853 -2;28472 -2;28527 -2;29131 -2;29197 -2;29673 -1;29695 -1;29748 -2;29814 -2;29854 -1;29900 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05467 P003.1112;24473 R003.1080;24555 R003.1034;24856 R003.1099;24921 R003.1035;24856 R003.1088;24921 R003.1036;27296 R003.1086;27332 R003.1037;27461 R003.1083;27540 R003.1038;27766 R003.1100;27853 R003.1039;28472 R003.1071;28527 R003.1040;29131 R003.1061;29197 R003.1041;27461 R003.1079;27540 R003.1042;28472 R003.1062;28527 R003.1043;27766 R003.1089;27853 R003.1044;29131 R003.1063;29197 R003.1045;29673 R003.1077;29695 R003.1046;29748 R003.1064;29814 R003.1047;29748 R003.1073;29814 R003.1048;29854 R003.1065;29900 R003.1049"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02530 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-460109) 16777216, degreeTerms% "02530 1;02533 -1;05477 -1;07575 -1;07592 -1;10372 -1;09611 -1;10317 -1;12809 -1;13531 -1;09572 -1;12763 -1;10352 -1;13564 -1;12808 -1;13529 -1;13575 -1;14641 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02533 P003.1128;05477 P003.1137;07575 P003.1114;09611 P003.1130;10317 P003.1115;09572 P003.1138;12763 P003.1118;12808 R003.1101;13529 P003.1119;07592 R003.1092;10372 P003.1122;12809 P003.1144;13531 P003.1123;10352 P003.1147;13564 P003.1141;13575 P003.1136;14641 P003.1127"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02530 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (706597) 16777216, degreeTerms% "02530 1;02537 -1;05419 -1;07575 -1;09517 -1;10372 -1;07574 -1;10317 -1;12764 -1;13531 -1;09516 -1;12763 -1;12781 -1;13564 -1;10368 -1;13529 -1;13560 -1;14641 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02537 P003.1128;05419 P003.1112;07574 P003.1113;07575 P003.1114;10317 P003.1115;09516 P003.1116;10368 P003.1117;12763 P003.1118;13529 P003.1119;09517 P003.1120;12764 P003.1121;10372 P003.1122;13531 P003.1123;12781 P003.1124;13560 P003.1125;13564 P003.1141;14641 P003.1127"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02530 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (44575) 2097152, degreeTerms% "02530 1;02531 -1;05447 -1;07592 -1;09517 -1;10372 -1;09570 -1;12809 -1;12764 -1;13531 -1;07610 -1;10352 -1;12781 -1;13564 -1;10348 -1;13575 -1;13560 -1;14641 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02531 P003.1128;05447 P003.1153;09517 P003.1120;09570 P003.1143;12764 P003.1121;07592 R003.1092;10372 P003.1122;12809 P003.1144;13531 P003.1123;07610 P003.1146;12781 P003.1124;10348 P003.1135;13560 P003.1125;10352 P003.1147;13564 P003.1141;13575 P003.1136;14641 P003.1127"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02530 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-11080267) 67108864, degreeTerms% "02530 1;02534 -1;05474 -1;09611 -1;07574 -1;10317 -1;09570 -1;12809 -1;12764 -1;13531 -1;07589 -1;12808 -1;10368 -1;13529 -1;10348 -1;13575 -1;13560 -1;14641 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02534 P003.1128;05474 P003.1129;07574 P003.1113;09611 P003.1130;10317 P003.1115;07589 R003.1102;10368 P003.1117;12808 R003.1101;13529 P003.1119;09570 P003.1143;12764 P003.1121;12809 P003.1144;13531 P003.1123;10348 P003.1135;13560 P003.1125;13575 P003.1136;14641 P003.1127"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02530 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-6549821) 67108864, degreeTerms% "02530 1;02532 -1;05444 -1;09572 -1;09516 -1;12763 -1;07610 -1;10352 -1;12781 -1;13564 -1;07589 -1;12808 -1;10368 -1;13529 -1;10348 -1;13575 -1;13560 -1;14641 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02532 P003.1128;05444 P003.1145;09516 P003.1116;07589 R003.1102;10368 P003.1117;09572 P003.1138;12763 P003.1118;12808 R003.1101;13529 P003.1119;07610 P003.1146;12781 P003.1124;10348 P003.1135;13560 P003.1125;10352 P003.1147;13564 P003.1141;13575 P003.1136;14641 P003.1127"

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
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05471 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (479) 8192, degreeTerms% "05471 1;05477 -1;16344 -1;17129 -1;17130 -1;18729 -1;18250 -1;19134 -1;22347 -1;22996 -1;18244 -1;22348 -1;19136 -1;22999 -1;25693 -1;26202 -1;26205 -1;27049 -1;24556 -1;24922 -1;24924 -1;27333 -1;27541 -1;27854 -1;28528 -1;29198 -1;27544 -1;28529 -1;27857 -1;29199 -1;29696 -1;29815 -1;29816 -1;29901 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05477 P003.1112;16344 R003.1018;17129 R003.1019;17130 R003.1020;18729 R003.1021;18250 R003.1022;19134 R003.1023;22347 R003.1024;22996 R003.1025;18244 R003.1026;22348 R003.1027;19136 R003.1028;22999 R003.1029;25693 R003.1094;26202 R003.1031;26205 R003.1032;27049 R003.1033;24556 R003.1034;24922 R003.1035;24924 R003.1036;27333 R003.1037;27541 R003.1038;27854 R003.1039;28528 R003.1040;29198 R003.1041;27544 R003.1042;28529 R003.1043;27857 R003.1044;29199 R003.1045;29696 R003.1046;29815 R003.1047;29816 R003.1048;29901 R003.1049"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05471 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (463091) 16777216, degreeTerms% "05471 1;05476 -1;16897 -1;17129 -1;18626 -1;18729 -1;18979 -1;19134 -1;22905 -1;22996 -1;22168 -1;22348 -1;22907 -1;22999 -1;26092 -1;26202 -1;27011 -1;27049 -1;24858 -1;24922 -1;27298 -1;27333 -1;27767 -1;27854 -1;29132 -1;29198 -1;28474 -1;28529 -1;29133 -1;29199 -1;29749 -1;29815 -1;29855 -1;29901 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05476 P003.1112;16897 R003.1093;17129 R003.1019;18626 R003.1051;18729 R003.1021;18979 R003.1052;19134 R003.1023;22905 R003.1053;22996 R003.1025;22168 R003.1054;22348 R003.1027;22907 R003.1055;22999 R003.1029;26092 R003.1056;26202 R003.1031;27011 R003.1057;27049 R003.1033;24858 R003.1099;24922 R003.1035;27298 R003.1086;27333 R003.1037;27767 R003.1100;27854 R003.1039;29132 R003.1061;29198 R003.1041;28474 R003.1062;28529 R003.1043;29133 R003.1063;29199 R003.1045;29749 R003.1064;29815 R003.1047;29855 R003.1065;29901 R003.1049"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05471 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2206203) 67108864, degreeTerms% "05471 1;05475 -1;16902 -1;17130 -1;18626 -1;18729 -1;22167 -1;22347 -1;22905 -1;22996 -1;18980 -1;19136 -1;22907 -1;22999 -1;26095 -1;26205 -1;27011 -1;27049 -1;24863 -1;24924 -1;27298 -1;27333 -1;28473 -1;28528 -1;29132 -1;29198 -1;27771 -1;27857 -1;29133 -1;29199 -1;29750 -1;29816 -1;29855 -1;29901 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05475 P003.1112;16902 R003.1087;17130 R003.1020;18626 R003.1051;18729 R003.1021;22167 R003.1067;22347 R003.1024;22905 R003.1053;22996 R003.1025;18980 R003.1068;19136 R003.1028;22907 R003.1055;22999 R003.1029;26095 R003.1069;26205 R003.1032;27011 R003.1057;27049 R003.1033;24863 R003.1088;24924 R003.1036;27298 R003.1086;27333 R003.1037;28473 R003.1071;28528 R003.1040;29132 R003.1061;29198 R003.1041;27771 R003.1089;27857 R003.1044;29133 R003.1063;29199 R003.1045;29750 R003.1073;29816 R003.1048;29855 R003.1065;29901 R003.1049"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05471 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3845165) 67108864, degreeTerms% "05471 1;05474 -1;17990 -1;18250 -1;18979 -1;19134 -1;22167 -1;22347 -1;22905 -1;22996 -1;24640 -1;25693 -1;26092 -1;26202 -1;26095 -1;26205 -1;27011 -1;27049 -1;27462 -1;27541 -1;27767 -1;27854 -1;28473 -1;28528 -1;29132 -1;29198 -1;29674 -1;29696 -1;29749 -1;29815 -1;29750 -1;29816 -1;29855 -1;29901 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05474 P003.1112;17990 R003.1074;18250 R003.1022;18979 R003.1052;19134 R003.1023;22167 R003.1067;22347 R003.1024;22905 R003.1053;22996 R003.1025;24640 R003.1095;25693 R003.1094;26092 R003.1056;26202 R003.1031;26095 R003.1069;26205 R003.1032;27011 R003.1057;27049 R003.1033;27462 R003.1076;27541 R003.1038;27767 R003.1100;27854 R003.1039;28473 R003.1071;28528 R003.1040;29132 R003.1061;29198 R003.1041;29674 R003.1077;29696 R003.1046;29749 R003.1064;29815 R003.1047;29750 R003.1073;29816 R003.1048;29855 R003.1065;29901 R003.1049"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05471 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-995619) 8388608, degreeTerms% "05471 1;05473 -1;17984 -1;18244 -1;22168 -1;22348 -1;18980 -1;19136 -1;22907 -1;22999 -1;24640 -1;25693 -1;26092 -1;26202 -1;26095 -1;26205 -1;27011 -1;27049 -1;27458 -1;27544 -1;28474 -1;28529 -1;27771 -1;27857 -1;29133 -1;29199 -1;29674 -1;29696 -1;29749 -1;29815 -1;29750 -1;29816 -1;29855 -1;29901 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05473 P003.1112;17984 R003.1096;18244 R003.1026;22168 R003.1054;22348 R003.1027;18980 R003.1068;19136 R003.1028;22907 R003.1055;22999 R003.1029;24640 R003.1095;25693 R003.1094;26092 R003.1056;26202 R003.1031;26095 R003.1069;26205 R003.1032;27011 R003.1057;27049 R003.1033;27458 R003.1091;27544 R003.1042;28474 R003.1062;28529 R003.1043;27771 R003.1089;27857 R003.1044;29133 R003.1063;29199 R003.1045;29674 R003.1077;29696 R003.1046;29749 R003.1064;29815 R003.1047;29750 R003.1073;29816 R003.1048;29855 R003.1065;29901 R003.1049"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05471 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (5216095) 67108864, degreeTerms% "05471 1;05472 -1;24474 -1;24556 -1;24858 -1;24922 -1;24863 -1;24924 -1;27298 -1;27333 -1;27462 -1;27541 -1;27767 -1;27854 -1;28473 -1;28528 -1;29132 -1;29198 -1;27458 -1;27544 -1;28474 -1;28529 -1;27771 -1;27857 -1;29133 -1;29199 -1;29674 -1;29696 -1;29749 -1;29815 -1;29750 -1;29816 -1;29855 -1;29901 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05472 P003.1112;24474 R003.1080;24556 R003.1034;24858 R003.1099;24922 R003.1035;24863 R003.1088;24924 R003.1036;27298 R003.1086;27333 R003.1037;27462 R003.1076;27541 R003.1038;27767 R003.1100;27854 R003.1039;28473 R003.1071;28528 R003.1040;29132 R003.1061;29198 R003.1041;27458 R003.1091;27544 R003.1042;28474 R003.1062;28529 R003.1043;27771 R003.1089;27857 R003.1044;29133 R003.1063;29199 R003.1045;29674 R003.1077;29696 R003.1046;29749 R003.1064;29815 R003.1047;29750 R003.1073;29816 R003.1048;29855 R003.1065;29901 R003.1049"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02514 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2416539) 67108864, degreeTerms% "02514 1;02515 -1;05484 -1;07599 -1;07626 -1;10405 -1;09605 -1;10311 -1;12821 -1;13571 -1;09539 -1;12750 -1;10403 -1;13622 -1;12798 -1;13522 -1;13568 -1;14635 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02515 P003.1128;05484 R003.1017;09539 P003.1120;09605 P003.1133;12798 R003.1103;07626 P003.1139;10403 P003.1122;12821 P003.1134;13568 P003.1123;07599 P003.1146;12750 P003.1124;10311 P003.1135;13522 P003.1125;10405 P003.1140;13622 P003.1126;13571 P003.1136;14635 P003.1127"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02514 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (910875) 16777216, degreeTerms% "02514 1;02517 -1;05413 -1;07599 -1;09538 -1;10405 -1;07567 -1;10311 -1;12800 -1;13571 -1;09510 -1;12750 -1;12747 -1;13622 -1;10355 -1;13522 -1;13520 -1;14635 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02517 P003.1128;05413 P003.1145;09510 P003.1116;07567 P003.1131;10355 P003.1117;09538 P003.1138;12747 P003.1118;12800 P003.1132;13520 P003.1119;07599 P003.1146;12750 P003.1124;10311 P003.1135;13522 P003.1125;10405 P003.1140;13622 P003.1126;13571 P003.1136;14635 P003.1127"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02514 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (486779) 33554432, degreeTerms% "02514 1;02519 -1;05482 -1;07626 -1;09538 -1;10405 -1;09602 -1;12821 -1;12800 -1;13571 -1;07597 -1;10403 -1;12747 -1;13622 -1;10308 -1;13568 -1;13520 -1;14635 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02519 P003.1128;05482 P003.1137;07597 P003.1114;09602 P003.1130;10308 P003.1115;09538 P003.1138;12747 P003.1118;12800 P003.1132;13520 P003.1119;07626 P003.1139;10403 P003.1122;12821 P003.1134;13568 P003.1123;10405 P003.1140;13622 P003.1126;13571 P003.1136;14635 P003.1127"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02514 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3109649) 33554432, degreeTerms% "02514 1;02522 -1;05468 -1;09605 -1;07567 -1;10311 -1;09602 -1;12821 -1;12800 -1;13571 -1;07565 -1;12798 -1;10355 -1;13522 -1;10308 -1;13568 -1;13520 -1;14635 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02522 P003.1128;05468 P003.1129;07565 R003.1104;09602 P003.1130;10308 P003.1115;07567 P003.1131;10355 P003.1117;12800 P003.1132;13520 P003.1119;09605 P003.1133;12798 R003.1103;12821 P003.1134;13568 P003.1123;10311 P003.1135;13522 P003.1125;13571 P003.1136;14635 P003.1127"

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

end EN.Certificate.ReplayDegreeRows.Rows05760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05776

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02514 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-143079) 2097152, degreeTerms% "02514 1;02520 -1;05411 -1;09539 -1;09510 -1;12750 -1;07597 -1;10403 -1;12747 -1;13622 -1;07565 -1;12798 -1;10355 -1;13522 -1;10308 -1;13568 -1;13520 -1;14635 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02520 P003.1111;05411 P003.1112;07565 R003.1104;07597 P003.1114;10308 P003.1115;09510 P003.1116;10355 P003.1117;12747 P003.1118;13520 P003.1119;09539 P003.1120;12798 R003.1103;10403 P003.1122;13568 P003.1123;12750 P003.1124;13522 P003.1125;13622 P003.1126;14635 P003.1127"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05478 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1376053) 33554432, degreeTerms% "05478 1;05484 -1;16345 -1;17131 -1;17134 -1;18734 -1;18251 -1;19137 -1;22350 -1;23000 -1;18242 -1;22353 -1;19142 -1;23009 -1;25691 -1;26206 -1;26215 -1;27050 -1;24558 -1;24925 -1;24930 -1;27334 -1;27545 -1;27858 -1;28530 -1;29200 -1;27554 -1;28532 -1;27867 -1;29202 -1;29697 -1;29817 -1;29819 -1;29902 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05484 P003.1112;16345 R003.1018;17131 R003.1019;17134 R003.1020;18734 R003.1021;18251 R003.1022;19137 R003.1023;22350 R003.1024;23000 R003.1025;18242 R003.1026;22353 R003.1027;19142 R003.1028;23009 R003.1029;25691 R003.1094;26206 R003.1031;26215 R003.1032;27050 R003.1033;24558 R003.1034;24925 R003.1035;24930 R003.1036;27334 R003.1037;27545 R003.1038;27858 R003.1039;28530 R003.1040;29200 R003.1041;27554 R003.1042;28532 R003.1043;27867 R003.1044;29202 R003.1045;29697 R003.1046;29817 R003.1047;29819 R003.1048;29902 R003.1049"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05478 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (29305) 67108864, degreeTerms% "05478 1;05483 -1;16903 -1;17131 -1;18631 -1;18734 -1;18982 -1;19137 -1;22909 -1;23000 -1;22175 -1;22353 -1;22914 -1;23009 -1;26096 -1;26206 -1;27012 -1;27050 -1;24864 -1;24925 -1;27300 -1;27334 -1;27773 -1;27858 -1;29134 -1;29200 -1;28477 -1;28532 -1;29136 -1;29202 -1;29751 -1;29817 -1;29856 -1;29902 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05483 P003.1112;16903 R003.1093;17131 R003.1019;18631 R003.1051;18734 R003.1021;18982 R003.1052;19137 R003.1023;22909 R003.1053;23000 R003.1025;22175 R003.1054;22353 R003.1027;22914 R003.1055;23009 R003.1029;26096 R003.1056;26206 R003.1031;27012 R003.1057;27050 R003.1033;24864 R003.1099;24925 R003.1035;27300 R003.1086;27334 R003.1037;27773 R003.1100;27858 R003.1039;29134 R003.1061;29200 R003.1041;28477 R003.1062;28532 R003.1043;29136 R003.1063;29202 R003.1045;29751 R003.1064;29817 R003.1047;29856 R003.1065;29902 R003.1049"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05478 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1146395) 33554432, degreeTerms% "05478 1;05482 -1;16911 -1;17134 -1;18631 -1;18734 -1;22171 -1;22350 -1;22909 -1;23000 -1;18984 -1;19142 -1;22914 -1;23009 -1;26105 -1;26215 -1;27012 -1;27050 -1;24867 -1;24930 -1;27300 -1;27334 -1;28475 -1;28530 -1;29134 -1;29200 -1;27780 -1;27867 -1;29136 -1;29202 -1;29753 -1;29819 -1;29856 -1;29902 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05482 P003.1112;16911 R003.1066;17134 R003.1020;18631 R003.1051;18734 R003.1021;22171 R003.1067;22350 R003.1024;22909 R003.1053;23000 R003.1025;18984 R003.1068;19142 R003.1028;22914 R003.1055;23009 R003.1029;26105 R003.1069;26215 R003.1032;27012 R003.1057;27050 R003.1033;24867 R003.1070;24930 R003.1036;27300 R003.1086;27334 R003.1037;28475 R003.1071;28530 R003.1040;29134 R003.1061;29200 R003.1041;27780 R003.1089;27867 R003.1044;29136 R003.1063;29202 R003.1045;29753 R003.1073;29819 R003.1048;29856 R003.1065;29902 R003.1049"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05478 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5935569) 33554432, degreeTerms% "05478 1;05481 -1;17989 -1;18251 -1;18982 -1;19137 -1;22171 -1;22350 -1;22909 -1;23000 -1;24635 -1;25691 -1;26096 -1;26206 -1;26105 -1;26215 -1;27012 -1;27050 -1;27461 -1;27545 -1;27773 -1;27858 -1;28475 -1;28530 -1;29134 -1;29200 -1;29675 -1;29697 -1;29751 -1;29817 -1;29753 -1;29819 -1;29856 -1;29902 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05481 P003.1112;17989 R003.1090;18251 R003.1022;18982 R003.1052;19137 R003.1023;22171 R003.1067;22350 R003.1024;22909 R003.1053;23000 R003.1025;24635 R003.1095;25691 R003.1094;26096 R003.1056;26206 R003.1031;26105 R003.1069;26215 R003.1032;27012 R003.1057;27050 R003.1033;27461 R003.1076;27545 R003.1038;27773 R003.1100;27858 R003.1039;28475 R003.1071;28530 R003.1040;29134 R003.1061;29200 R003.1041;29675 R003.1077;29697 R003.1046;29751 R003.1064;29817 R003.1047;29753 R003.1073;29819 R003.1048;29856 R003.1065;29902 R003.1049"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05478 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1147009) 67108864, degreeTerms% "05478 1;05480 -1;17979 -1;18242 -1;22175 -1;22353 -1;18984 -1;19142 -1;22914 -1;23009 -1;24635 -1;25691 -1;26096 -1;26206 -1;26105 -1;26215 -1;27012 -1;27050 -1;27456 -1;27554 -1;28477 -1;28532 -1;27780 -1;27867 -1;29136 -1;29202 -1;29675 -1;29697 -1;29751 -1;29817 -1;29753 -1;29819 -1;29856 -1;29902 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05480 P003.1112;17979 R003.1096;18242 R003.1026;22175 R003.1054;22353 R003.1027;18984 R003.1068;19142 R003.1028;22914 R003.1055;23009 R003.1029;24635 R003.1095;25691 R003.1094;26096 R003.1056;26206 R003.1031;26105 R003.1069;26215 R003.1032;27012 R003.1057;27050 R003.1033;27456 R003.1091;27554 R003.1042;28477 R003.1062;28532 R003.1043;27780 R003.1089;27867 R003.1044;29136 R003.1063;29202 R003.1045;29675 R003.1077;29697 R003.1046;29751 R003.1064;29817 R003.1047;29753 R003.1073;29819 R003.1048;29856 R003.1065;29902 R003.1049"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05478 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (3037021) 67108864, degreeTerms% "05478 1;05479 -1;24476 -1;24558 -1;24864 -1;24925 -1;24867 -1;24930 -1;27300 -1;27334 -1;27461 -1;27545 -1;27773 -1;27858 -1;28475 -1;28530 -1;29134 -1;29200 -1;27456 -1;27554 -1;28477 -1;28532 -1;27780 -1;27867 -1;29136 -1;29202 -1;29675 -1;29697 -1;29751 -1;29817 -1;29753 -1;29819 -1;29856 -1;29902 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05479 P003.1112;24476 R003.1080;24558 R003.1034;24864 R003.1099;24925 R003.1035;24867 R003.1070;24930 R003.1036;27300 R003.1086;27334 R003.1037;27461 R003.1076;27545 R003.1038;27773 R003.1100;27858 R003.1039;28475 R003.1071;28530 R003.1040;29134 R003.1061;29200 R003.1041;27456 R003.1091;27554 R003.1042;28477 R003.1062;28532 R003.1043;27780 R003.1089;27867 R003.1044;29136 R003.1063;29202 R003.1045;29675 R003.1077;29697 R003.1046;29751 R003.1064;29817 R003.1047;29753 R003.1073;29819 R003.1048;29856 R003.1065;29902 R003.1049"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02540 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2997781) 67108864, degreeTerms% "02540 1;02541 -1;05489 -1;07621 -2;10410 -1;09565 -2;10337 -2;12777 -2;13597 -2;12804 -1;13541 -2;14645 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02541 P003.1128;05489 P003.1153;09565 P003.1120;09565 P003.1133;12804 R003.1103;07621 P003.1139;10337 P003.1122;12777 P003.1134;13541 P003.1150;07621 P003.1146;12777 P003.1124;10337 P003.1135;13541 P003.1125;10410 P003.1147;13597 P003.1126;13597 P003.1136;14645 P003.1127"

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
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02540 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (896683) 33554432, degreeTerms% "02540 1;02543 -1;05439 -1;07621 -1;09551 -1;10410 -1;07585 -1;10337 -1;12767 -2;13597 -2;09529 -1;12777 -1;10320 -1;13541 -1;13534 -1;14645 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02543 P003.1148;05439 P003.1137;07585 P003.1149;09529 P003.1130;10320 P003.1115;09551 P003.1151;12767 P003.1118;12767 P003.1152;13534 P003.1119;07621 P003.1139;10337 P003.1122;12777 P003.1134;13541 P003.1150;10410 P003.1147;13597 P003.1126;13597 P003.1136;14645 P003.1127"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02540 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (896683) 33554432, degreeTerms% "02540 1;02543 -1;05439 -1;07621 -1;09551 -1;10410 -1;09529 -1;12777 -1;12767 -2;13597 -2;07585 -1;10337 -1;10320 -1;13541 -1;13534 -1;14645 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02543 P003.1148;05439 P003.1137;07585 P003.1149;09529 P003.1130;10320 P003.1115;09551 P003.1151;12767 P003.1118;12767 P003.1152;13534 P003.1119;07621 P003.1139;10337 P003.1122;12777 P003.1134;13541 P003.1150;10410 P003.1147;13597 P003.1126;13597 P003.1136;14645 P003.1127"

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
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02540 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-9083511) 67108864, degreeTerms% "02540 1;02547 -1;05430 -1;09565 -1;07585 -1;10337 -1;09529 -1;12777 -1;12767 -1;13597 -1;07578 -1;12804 -1;10320 -2;13541 -2;13534 -1;14645 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02547 P003.1148;05430 P003.1112;07578 R003.1104;07585 P003.1149;10320 P003.1115;09529 P003.1116;10320 P003.1117;12767 P003.1118;13534 P003.1119;09565 P003.1120;12804 R003.1103;10337 P003.1122;13541 P003.1150;12777 P003.1124;13541 P003.1125;13597 P003.1126;14645 P003.1127"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02540 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-9083511) 67108864, degreeTerms% "02540 1;02547 -1;05430 -1;09565 -1;09529 -1;12777 -1;07585 -1;10337 -1;12767 -1;13597 -1;07578 -1;12804 -1;10320 -2;13541 -2;13534 -1;14645 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02547 P003.1148;05430 P003.1112;07578 R003.1104;07585 P003.1149;10320 P003.1115;09529 P003.1116;10320 P003.1117;12767 P003.1118;13534 P003.1119;09565 P003.1120;12804 R003.1103;10337 P003.1122;13541 P003.1150;12777 P003.1124;13541 P003.1125;13597 P003.1126;14645 P003.1127"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05485 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (886777) 16777216, degreeTerms% "05485 1;05489 -1;16346 -1;17133 -2;18735 -1;18245 -2;19139 -2;22351 -2;23003 -2;25692 -1;26209 -2;27051 -1;24559 -1;24927 -2;27335 -1;27548 -2;27861 -2;28531 -2;29201 -2;29698 -1;29818 -2;29903 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05489 P003.1112;16346 R003.1018;17133 R003.1019;17133 R003.1020;18735 R003.1021;18245 R003.1022;19139 R003.1023;22351 R003.1024;23003 R003.1025;18245 R003.1026;22351 R003.1027;19139 R003.1028;23003 R003.1029;25692 R003.1030;26209 R003.1031;26209 R003.1032;27051 R003.1033;24559 R003.1034;24927 R003.1035;24927 R003.1036;27335 R003.1037;27548 R003.1038;27861 R003.1039;28531 R003.1040;29201 R003.1041;27548 R003.1042;28531 R003.1043;27861 R003.1044;29201 R003.1045;29698 R003.1046;29818 R003.1047;29818 R003.1048;29903 R003.1049"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05485 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-53533) 16777216, degreeTerms% "05485 1;05488 -1;16907 -1;17133 -1;18632 -1;18735 -1;18983 -1;19139 -1;22911 -2;23003 -2;22172 -1;22351 -1;26099 -1;26209 -1;27013 -1;27051 -1;24866 -1;24927 -1;27301 -1;27335 -1;27776 -1;27861 -1;29135 -2;29201 -2;28476 -1;28531 -1;29752 -1;29818 -1;29857 -1;29903 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05488 R003.1081;16907 R003.1093;17133 R003.1019;18632 R003.1051;18735 R003.1021;18983 R003.1052;19139 R003.1023;22911 R003.1053;23003 R003.1025;22172 R003.1054;22351 R003.1027;22911 R003.1055;23003 R003.1029;26099 R003.1056;26209 R003.1031;27013 R003.1057;27051 R003.1033;24866 R003.1105;24927 R003.1035;27301 R003.1086;27335 R003.1037;27776 R003.1100;27861 R003.1039;29135 R003.1061;29201 R003.1041;28476 R003.1062;28531 R003.1043;29135 R003.1063;29201 R003.1045;29752 R003.1064;29818 R003.1047;29857 R003.1065;29903 R003.1049"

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
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05485 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-53533) 16777216, degreeTerms% "05485 1;05488 -1;16907 -1;17133 -1;18632 -1;18735 -1;22172 -1;22351 -1;22911 -2;23003 -2;18983 -1;19139 -1;26099 -1;26209 -1;27013 -1;27051 -1;24866 -1;24927 -1;27301 -1;27335 -1;28476 -1;28531 -1;29135 -2;29201 -2;27776 -1;27861 -1;29752 -1;29818 -1;29857 -1;29903 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05488 R003.1081;16907 R003.1093;17133 R003.1019;18632 R003.1051;18735 R003.1021;18983 R003.1052;19139 R003.1023;22911 R003.1053;23003 R003.1025;22172 R003.1054;22351 R003.1027;22911 R003.1055;23003 R003.1029;26099 R003.1056;26209 R003.1031;27013 R003.1057;27051 R003.1033;24866 R003.1105;24927 R003.1035;27301 R003.1086;27335 R003.1037;27776 R003.1100;27861 R003.1039;29135 R003.1061;29201 R003.1041;28476 R003.1062;28531 R003.1043;29135 R003.1063;29201 R003.1045;29752 R003.1064;29818 R003.1047;29857 R003.1065;29903 R003.1049"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05485 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-4265753) 16777216, degreeTerms% "05485 1;05487 -1;17983 -1;18245 -1;18983 -1;19139 -1;22172 -1;22351 -1;22911 -1;23003 -1;24637 -1;25692 -1;26099 -2;26209 -2;27013 -1;27051 -1;27457 -1;27548 -1;27776 -1;27861 -1;28476 -1;28531 -1;29135 -1;29201 -1;29676 -1;29698 -1;29752 -2;29818 -2;29857 -1;29903 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05487 R003.1081;17983 R003.1090;18245 R003.1022;18983 R003.1052;19139 R003.1023;22172 R003.1067;22351 R003.1024;22911 R003.1053;23003 R003.1025;24637 R003.1075;25692 R003.1030;26099 R003.1056;26209 R003.1031;26099 R003.1069;26209 R003.1032;27013 R003.1057;27051 R003.1033;27457 R003.1076;27548 R003.1038;27776 R003.1100;27861 R003.1039;28476 R003.1071;28531 R003.1040;29135 R003.1061;29201 R003.1041;29676 R003.1077;29698 R003.1046;29752 R003.1064;29818 R003.1047;29752 R003.1073;29818 R003.1048;29857 R003.1065;29903 R003.1049"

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

end EN.Certificate.ReplayDegreeRows.Rows05776
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05485 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4265753) 16777216, degreeTerms% "05485 1;05487 -1;17983 -1;18245 -1;22172 -1;22351 -1;18983 -1;19139 -1;22911 -1;23003 -1;24637 -1;25692 -1;26099 -2;26209 -2;27013 -1;27051 -1;27457 -1;27548 -1;28476 -1;28531 -1;27776 -1;27861 -1;29135 -1;29201 -1;29676 -1;29698 -1;29752 -2;29818 -2;29857 -1;29903 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05487 R003.1081;17983 R003.1090;18245 R003.1022;18983 R003.1052;19139 R003.1023;22172 R003.1067;22351 R003.1024;22911 R003.1053;23003 R003.1025;24637 R003.1075;25692 R003.1030;26099 R003.1056;26209 R003.1031;26099 R003.1069;26209 R003.1032;27013 R003.1057;27051 R003.1033;27457 R003.1076;27548 R003.1038;27776 R003.1100;27861 R003.1039;28476 R003.1071;28531 R003.1040;29135 R003.1061;29201 R003.1041;29676 R003.1077;29698 R003.1046;29752 R003.1064;29818 R003.1047;29752 R003.1073;29818 R003.1048;29857 R003.1065;29903 R003.1049"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05485 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-7953615) 33554432, degreeTerms% "05485 1;05486 -1;24477 -1;24559 -1;24866 -2;24927 -2;27301 -1;27335 -1;27457 -2;27548 -2;27776 -2;27861 -2;28476 -2;28531 -2;29135 -2;29201 -2;29676 -1;29698 -1;29752 -2;29818 -2;29857 -1;29903 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05486 P003.1112;24477 R003.1080;24559 R003.1034;24866 R003.1105;24927 R003.1035;24866 R003.1106;24927 R003.1036;27301 R003.1086;27335 R003.1037;27457 R003.1076;27548 R003.1038;27776 R003.1100;27861 R003.1039;28476 R003.1071;28531 R003.1040;29135 R003.1061;29201 R003.1041;27457 R003.1091;27548 R003.1042;28476 R003.1062;28531 R003.1043;27776 R003.1089;27861 R003.1044;29135 R003.1063;29201 R003.1045;29676 R003.1077;29698 R003.1046;29752 R003.1064;29818 R003.1047;29752 R003.1073;29818 R003.1048;29857 R003.1065;29903 R003.1049"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02559 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2300335) 67108864, degreeTerms% "02559 1;02563 -1;05496 -1;07630 -1;07716 -1;10417 -1;09618 -1;10416 -1;12835 -1;13627 -1;09861 -1;13033 -1;11121 -1;13832 -1;13462 -1;13830 -1;14726 -1;15048 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02563 P000.0000;05496 P000.0029;07630 P000.0026;09618 P000.0030;10416 P000.0028;07716 P000.0003;10417 P000.0004;12835 P000.0007;13627 P000.0008;09861 P000.0019;13033 P000.0020;13462 P000.0023;13830 P000.0024;11121 P000.0011;13832 P000.0012;14726 P000.0015;15048 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02559 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1868533) 67108864, degreeTerms% "02559 1;02564 -1;05495 -1;07630 -1;09617 -1;10417 -1;07714 -1;10416 -1;12834 -1;13627 -1;09858 -1;13033 -1;13464 -1;13832 -1;11118 -1;13830 -1;14723 -1;15048 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02564 P000.0000;05495 P000.0025;07630 P000.0026;07714 P000.0027;10416 P000.0028;09617 P003.1154;10417 P000.0004;12834 P000.0006;13627 P000.0008;09858 P000.0018;13033 P000.0020;11118 P000.0022;13830 P000.0024;13464 P000.0045;13832 P000.0012;14723 P000.0014;15048 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02559 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (27997) 33554432, degreeTerms% "02559 1;02561 -1;06338 -1;07716 -1;09617 -1;10417 -1;12520 -1;12835 -1;12834 -1;13627 -1;10378 -1;11121 -1;13464 -1;13832 -1;14652 -1;14726 -1;14723 -1;15048 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02561 P000.0000;06338 P000.0001;09617 P003.1154;07716 P000.0003;10417 P000.0004;12520 P000.0005;12834 P000.0006;12835 P000.0007;13627 P000.0008;10378 P000.0009;13464 P000.0045;11121 P000.0011;13832 P000.0012;14652 P003.1155;14723 P000.0014;14726 P000.0015;15048 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02559 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2628139) 67108864, degreeTerms% "02559 1;02562 -1;06337 -1;09618 -1;07714 -1;10416 -1;12520 -1;12835 -1;12834 -1;13627 -1;10376 -1;13462 -1;11118 -1;13830 -1;14652 -1;14726 -1;14723 -1;15048 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02562 P000.0000;06337 P000.0032;07714 P000.0027;09618 P000.0030;10416 P000.0028;12520 P000.0005;12834 P000.0006;12835 P000.0007;13627 P000.0008;10376 P000.0021;11118 P000.0022;13462 P000.0023;13830 P000.0024;14652 P003.1155;14723 P000.0014;14726 P000.0015;15048 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02559 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-235047) 33554432, degreeTerms% "02559 1;02560 -1;08299 -1;09861 -1;09858 -1;13033 -1;10378 -1;11121 -1;13464 -1;13832 -1;10376 -1;13462 -1;11118 -1;13830 -1;14652 -1;14726 -1;14723 -1;15048 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02560 P000.0000;08299 P000.0017;09858 P000.0018;09861 P000.0019;13033 P000.0020;10376 P000.0021;11118 P000.0022;13462 P000.0023;13830 P000.0024;10378 P000.0009;13464 P000.0045;11121 P000.0011;13832 P000.0012;14652 P003.1155;14723 P000.0014;14726 P000.0015;15048 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05490 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1689259) 67108864, degreeTerms% "05490 1;05496 -1;16347 -1;17135 -1;17166 -1;18736 -1;18252 -1;19143 -1;22357 -1;23010 -1;18307 -1;22396 -1;19266 -1;23076 -1;25695 -1;26216 -1;26327 -1;27130 -1;24562 -1;24931 -1;24986 -1;27336 -1;27555 -1;27868 -1;28599 -1;29281 -1;27645 -1;28720 -1;27976 -1;29425 -1;29765 -1;29950 -1;30031 -1;30208 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05496 P000.0025;16347 P000.0301;17135 P000.0302;17166 P000.0303;18736 P000.0304;18252 R003.1107;19143 P000.0306;22357 P000.0307;23010 P000.0308;18307 P000.0309;22396 P000.0310;19266 P000.0311;23076 P000.0312;25695 P000.0313;26216 P000.0314;26327 P000.0315;27130 P000.0316;24562 P000.0317;24931 P000.0318;24986 P000.0319;27336 P001.0320;27555 P001.0321;27868 P001.0322;28599 P001.0323;29281 P001.0324;27645 P001.0325;28720 P001.0326;27976 P001.0327;29425 P001.0328;29765 P001.0329;29950 P001.0330;30031 P001.0331;30208 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05490 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (496643) 67108864, degreeTerms% "05490 1;05495 -1;16912 -1;17135 -1;18633 -1;18736 -1;18986 -1;19143 -1;22916 -1;23010 -1;22226 -1;22396 -1;22955 -1;23076 -1;26106 -1;26216 -1;27052 -1;27130 -1;24869 -1;24931 -1;27302 -1;27336 -1;27782 -1;27868 -1;29203 -1;29281 -1;28654 -1;28720 -1;29347 -1;29425 -1;29904 -1;29950 -1;30117 -1;30208 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05495 P000.0025;16912 P001.0365;17135 P000.0302;18633 P001.0334;18736 P000.0304;18986 P001.0335;19143 P000.0306;22916 P001.0336;23010 P000.0308;22226 P001.0337;22396 P000.0310;22955 P001.0338;23076 P000.0312;26106 P001.0339;26216 P000.0314;27052 P001.0340;27130 P000.0316;24869 P001.0366;24931 P000.0318;27302 P001.0342;27336 P001.0320;27782 R003.1108;27868 P001.0322;29203 P001.0344;29281 P001.0324;28654 P001.0345;28720 P001.0326;29347 P001.0346;29425 P001.0328;29904 P001.0347;29950 P001.0330;30117 P001.0348;30208 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05490 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-143983) 33554432, degreeTerms% "05490 1;05494 -1;16933 -1;17166 -1;18633 -1;18736 -1;22181 -1;22357 -1;22916 -1;23010 -1;19107 -1;19266 -1;22955 -1;23076 -1;26282 -1;26327 -1;27052 -1;27130 -1;24886 -1;24986 -1;27302 -1;27336 -1;28533 -1;28599 -1;29203 -1;29281 -1;27934 -1;27976 -1;29347 -1;29425 -1;29988 -1;30031 -1;30117 -1;30208 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05494 P000.0025;16933 P001.0349;17166 P000.0303;18633 P001.0334;18736 P000.0304;22181 P001.0350;22357 P000.0307;22916 P001.0336;23010 P000.0308;19107 P001.0351;19266 P000.0311;22955 P001.0338;23076 P000.0312;26282 R003.1109;26327 P000.0315;27052 P001.0340;27130 P000.0316;24886 P001.0353;24986 P000.0319;27302 P001.0342;27336 P001.0320;28533 P001.0354;28599 P001.0323;29203 P001.0344;29281 P001.0324;27934 R003.1110;27976 P001.0327;29347 P001.0346;29425 P001.0328;29988 P001.0356;30031 P001.0331;30117 P001.0348;30208 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05490 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1504549) 67108864, degreeTerms% "05490 1;05493 -1;18027 -1;18252 -1;18986 -1;19143 -1;22181 -1;22357 -1;22916 -1;23010 -1;25647 -1;25695 -1;26106 -1;26216 -1;26282 -1;26327 -1;27052 -1;27130 -1;27465 -1;27555 -1;27782 -1;27868 -1;28533 -1;28599 -1;29203 -1;29281 -1;29699 -1;29765 -1;29904 -1;29950 -1;29988 -1;30031 -1;30117 -1;30208 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05493 P000.0025;18027 P001.0357;18252 R003.1107;18986 P001.0335;19143 P000.0306;22181 P001.0350;22357 P000.0307;22916 P001.0336;23010 P000.0308;25647 R003.1111;25695 P000.0313;26106 P001.0339;26216 P000.0314;26282 R003.1109;26327 P000.0315;27052 P001.0340;27130 P000.0316;27465 P001.0359;27555 P001.0321;27782 R003.1108;27868 P001.0322;28533 P001.0354;28599 P001.0323;29203 P001.0344;29281 P001.0324;29699 P001.0360;29765 P001.0329;29904 P001.0347;29950 P001.0330;29988 P001.0356;30031 P001.0331;30117 P001.0348;30208 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05490 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (681175) 67108864, degreeTerms% "05490 1;05492 -1;18091 -1;18307 -1;22226 -1;22396 -1;19107 -1;19266 -1;22955 -1;23076 -1;25647 -1;25695 -1;26106 -1;26216 -1;26282 -1;26327 -1;27052 -1;27130 -1;27610 -1;27645 -1;28654 -1;28720 -1;27934 -1;27976 -1;29347 -1;29425 -1;29699 -1;29765 -1;29904 -1;29950 -1;29988 -1;30031 -1;30117 -1;30208 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05492 P000.0025;18091 P001.0361;18307 P000.0309;22226 P001.0337;22396 P000.0310;19107 P001.0351;19266 P000.0311;22955 P001.0338;23076 P000.0312;25647 R003.1111;25695 P000.0313;26106 P001.0339;26216 P000.0314;26282 R003.1109;26327 P000.0315;27052 P001.0340;27130 P000.0316;27610 R003.1112;27645 P001.0325;28654 P001.0345;28720 P001.0326;27934 R003.1110;27976 P001.0327;29347 P001.0346;29425 P001.0328;29699 P001.0360;29765 P001.0329;29904 P001.0347;29950 P001.0330;29988 P001.0356;30031 P001.0331;30117 P001.0348;30208 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05490 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-70941) 16777216, degreeTerms% "05490 1;05491 -1;24480 -1;24562 -1;24869 -1;24931 -1;24886 -1;24986 -1;27302 -1;27336 -1;27465 -1;27555 -1;27782 -1;27868 -1;28533 -1;28599 -1;29203 -1;29281 -1;27610 -1;27645 -1;28654 -1;28720 -1;27934 -1;27976 -1;29347 -1;29425 -1;29699 -1;29765 -1;29904 -1;29950 -1;29988 -1;30031 -1;30117 -1;30208 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05491 P000.0025;24480 P001.0363;24562 P000.0317;24869 P001.0366;24931 P000.0318;24886 P001.0353;24986 P000.0319;27302 P001.0342;27336 P001.0320;27465 P001.0359;27555 P001.0321;27782 R003.1108;27868 P001.0322;28533 P001.0354;28599 P001.0323;29203 P001.0344;29281 P001.0324;27610 R003.1112;27645 P001.0325;28654 P001.0345;28720 P001.0326;27934 R003.1110;27976 P001.0327;29347 P001.0346;29425 P001.0328;29699 P001.0360;29765 P001.0329;29904 P001.0347;29950 P001.0330;29988 P001.0356;30031 P001.0331;30117 P001.0348;30208 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02580 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-426811) 16777216, degreeTerms% "02580 1;02585 -1;05503 -1;07636 -1;07729 -1;10431 -1;09623 -1;10444 -1;12842 -1;13641 -1;09868 -1;13046 -1;11134 -1;13852 -1;13482 -1;13857 -1;14740 -1;15055 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02585 P000.0000;05503 P000.0025;07636 P000.0026;07729 P000.0027;10431 P000.0028;09623 P003.1154;10444 P000.0004;12842 P000.0006;13641 P000.0008;09868 P000.0018;13046 P000.0020;11134 P000.0022;13852 P000.0024;13482 P000.0045;13857 P000.0012;14740 P000.0014;15055 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02580 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (2625) 16777216, degreeTerms% "02580 1;02584 -1;05523 -1;07636 -1;09643 -1;10431 -1;07733 -1;10444 -1;12853 -1;13641 -1;09893 -1;13046 -1;13478 -1;13852 -1;11138 -1;13857 -1;14762 -1;15055 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02584 P000.0000;05523 P000.0029;07636 P000.0026;09643 P000.0030;10431 P000.0028;07733 P000.0003;10444 P000.0004;12853 P000.0007;13641 P000.0008;09893 P000.0019;13046 P000.0020;13478 P000.0023;13852 P000.0024;11138 P000.0011;13857 P000.0012;14762 P000.0015;15055 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02580 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-966145) 33554432, degreeTerms% "02580 1;02583 -1;06352 -1;07729 -1;09643 -1;10431 -1;12527 -1;12842 -1;12853 -1;13641 -1;10385 -1;11134 -1;13478 -1;13852 -1;14665 -1;14740 -1;14762 -1;15055 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02583 P000.0000;06352 P000.0032;07729 P000.0027;09643 P000.0030;10431 P000.0028;12527 P000.0005;12842 P000.0006;12853 P000.0007;13641 P000.0008;10385 P000.0021;11134 P000.0022;13478 P000.0023;13852 P000.0024;14665 P003.1155;14740 P000.0014;14762 P000.0015;15055 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05808

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02580 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3028647) 67108864, degreeTerms% "02580 1;02582 -1;06232 -1;09623 -1;07733 -1;10444 -1;12527 -1;12842 -1;12853 -1;13641 -1;10296 -1;13482 -1;11138 -1;13857 -1;14665 -1;14740 -1;14762 -1;15055 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02582 P000.0000;06232 P000.0001;09623 P003.1154;07733 P000.0003;10444 P000.0004;12527 P000.0005;12842 P000.0006;12853 P000.0007;13641 P000.0008;10296 P000.0009;13482 P000.0045;11138 P000.0011;13857 P000.0012;14665 P003.1155;14740 P000.0014;14762 P000.0015;15055 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02580 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2404845) 67108864, degreeTerms% "02580 1;02581 -1;08306 -1;09868 -1;09893 -1;13046 -1;10385 -1;11134 -1;13478 -1;13852 -1;10296 -1;13482 -1;11138 -1;13857 -1;14665 -1;14740 -1;14762 -1;15055 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02581 P000.0000;08306 P000.0017;09868 P000.0018;09893 P000.0019;13046 P000.0020;10385 P000.0021;11134 P000.0022;13478 P000.0023;13852 P000.0024;10296 P000.0009;13482 P000.0045;11138 P000.0011;13857 P000.0012;14665 P003.1155;14740 P000.0014;14762 P000.0015;15055 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05497 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-891027) 67108864, degreeTerms% "05497 1;05503 -1;16348 -1;17136 -1;17168 -1;18738 -1;18253 -1;19144 -1;22358 -1;23012 -1;18308 -1;22398 -1;19268 -1;23079 -1;25696 -1;26218 -1;26329 -1;27131 -1;24564 -1;24933 -1;24990 -1;27338 -1;27557 -1;27870 -1;28600 -1;29282 -1;27647 -1;28722 -1;27978 -1;29427 -1;29766 -1;29951 -1;30033 -1;30209 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05503 P000.0025;16348 P000.0301;17136 P000.0302;17168 P000.0303;18738 P000.0304;18253 R003.1107;19144 P000.0306;22358 P000.0307;23012 P000.0308;18308 P000.0309;22398 P000.0310;19268 P000.0311;23079 P000.0312;25696 P000.0313;26218 P000.0314;26329 P000.0315;27131 P000.0316;24564 P000.0317;24933 P000.0318;24990 P000.0319;27338 P001.0320;27557 P001.0321;27870 P001.0322;28600 P001.0323;29282 P001.0324;27647 P001.0325;28722 P001.0326;27978 P001.0327;29427 P001.0328;29766 P001.0329;29951 P001.0330;30033 P001.0331;30209 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05497 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (95573) 33554432, degreeTerms% "05497 1;05502 -1;16913 -1;17136 -1;18634 -1;18738 -1;18987 -1;19144 -1;22917 -1;23012 -1;22228 -1;22398 -1;22957 -1;23079 -1;26107 -1;26218 -1;27053 -1;27131 -1;24870 -1;24933 -1;27303 -1;27338 -1;27783 -1;27870 -1;29204 -1;29282 -1;28656 -1;28722 -1;29349 -1;29427 -1;29905 -1;29951 -1;30118 -1;30209 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05502 P000.0025;16913 P001.0365;17136 P000.0302;18634 P001.0334;18738 P000.0304;18987 P001.0335;19144 P000.0306;22917 P001.0336;23012 P000.0308;22228 P001.0337;22398 P000.0310;22957 P001.0338;23079 P000.0312;26107 P001.0339;26218 P000.0314;27053 P001.0340;27131 P000.0316;24870 R003.1113;24933 P000.0318;27303 R003.1114;27338 P001.0320;27783 R003.1108;27870 P001.0322;29204 P001.0344;29282 P001.0324;28656 P001.0345;28722 P001.0326;29349 P001.0346;29427 P001.0328;29905 P001.0347;29951 P001.0330;30118 P001.0348;30209 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05497 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1830185) 33554432, degreeTerms% "05497 1;05501 -1;16935 -1;17168 -1;18634 -1;18738 -1;22182 -1;22358 -1;22917 -1;23012 -1;19108 -1;19268 -1;22957 -1;23079 -1;26284 -1;26329 -1;27053 -1;27131 -1;24889 -1;24990 -1;27303 -1;27338 -1;28534 -1;28600 -1;29204 -1;29282 -1;27936 -1;27978 -1;29349 -1;29427 -1;29990 -1;30033 -1;30118 -1;30209 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05501 P000.0025;16935 P001.0349;17168 P000.0303;18634 P001.0334;18738 P000.0304;22182 P001.0350;22358 P000.0307;22917 P001.0336;23012 P000.0308;19108 P001.0351;19268 P000.0311;22957 P001.0338;23079 P000.0312;26284 R003.1109;26329 P000.0315;27053 P001.0340;27131 P000.0316;24889 P001.0353;24990 P000.0319;27303 R003.1114;27338 P001.0320;28534 P001.0354;28600 P001.0323;29204 P001.0344;29282 P001.0324;27936 R003.1110;27978 P001.0327;29349 P001.0346;29427 P001.0328;29990 P001.0356;30033 P001.0331;30118 P001.0348;30209 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05497 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2447505) 67108864, degreeTerms% "05497 1;05500 -1;18020 -1;18253 -1;18987 -1;19144 -1;22182 -1;22358 -1;22917 -1;23012 -1;25642 -1;25696 -1;26107 -1;26218 -1;26284 -1;26329 -1;27053 -1;27131 -1;27466 -1;27557 -1;27783 -1;27870 -1;28534 -1;28600 -1;29204 -1;29282 -1;29700 -1;29766 -1;29905 -1;29951 -1;29990 -1;30033 -1;30118 -1;30209 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05500 P000.0025;18020 P001.0357;18253 R003.1107;18987 P001.0335;19144 P000.0306;22182 P001.0350;22358 P000.0307;22917 P001.0336;23012 P000.0308;25642 R003.1111;25696 P000.0313;26107 P001.0339;26218 P000.0314;26284 R003.1109;26329 P000.0315;27053 P001.0340;27131 P000.0316;27466 P001.0359;27557 P001.0321;27783 R003.1108;27870 P001.0322;28534 P001.0354;28600 P001.0323;29204 P001.0344;29282 P001.0324;29700 P001.0360;29766 P001.0329;29905 P001.0347;29951 P001.0330;29990 P001.0356;30033 P001.0331;30118 P001.0348;30209 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05497 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (52899) 67108864, degreeTerms% "05497 1;05499 -1;18092 -1;18308 -1;22228 -1;22398 -1;19108 -1;19268 -1;22957 -1;23079 -1;25642 -1;25696 -1;26107 -1;26218 -1;26284 -1;26329 -1;27053 -1;27131 -1;27612 -1;27647 -1;28656 -1;28722 -1;27936 -1;27978 -1;29349 -1;29427 -1;29700 -1;29766 -1;29905 -1;29951 -1;29990 -1;30033 -1;30118 -1;30209 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05499 P000.0025;18092 P001.0361;18308 P000.0309;22228 P001.0337;22398 P000.0310;19108 P001.0351;19268 P000.0311;22957 P001.0338;23079 P000.0312;25642 R003.1111;25696 P000.0313;26107 P001.0339;26218 P000.0314;26284 R003.1109;26329 P000.0315;27053 P001.0340;27131 P000.0316;27612 R003.1112;27647 P001.0325;28656 P001.0345;28722 P001.0326;27936 R003.1110;27978 P001.0327;29349 P001.0346;29427 P001.0328;29700 P001.0360;29766 P001.0329;29905 P001.0347;29951 P001.0330;29990 P001.0356;30033 P001.0331;30118 P001.0348;30209 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05497 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (3169) 67108864, degreeTerms% "05497 1;05498 -1;24482 -1;24564 -1;24870 -1;24933 -1;24889 -1;24990 -1;27303 -1;27338 -1;27466 -1;27557 -1;27783 -1;27870 -1;28534 -1;28600 -1;29204 -1;29282 -1;27612 -1;27647 -1;28656 -1;28722 -1;27936 -1;27978 -1;29349 -1;29427 -1;29700 -1;29766 -1;29905 -1;29951 -1;29990 -1;30033 -1;30118 -1;30209 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05498 P000.0025;24482 P001.0363;24564 P000.0317;24870 R003.1113;24933 P000.0318;24889 P001.0353;24990 P000.0319;27303 R003.1114;27338 P001.0320;27466 P001.0359;27557 P001.0321;27783 R003.1108;27870 P001.0322;28534 P001.0354;28600 P001.0323;29204 P001.0344;29282 P001.0324;27612 R003.1112;27647 P001.0325;28656 P001.0345;28722 P001.0326;27936 R003.1110;27978 P001.0327;29349 P001.0346;29427 P001.0328;29700 P001.0360;29766 P001.0329;29905 P001.0347;29951 P001.0330;29990 P001.0356;30033 P001.0331;30118 P001.0348;30209 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02601 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (840867) 67108864, degreeTerms% "02601 1;02606 -1;05510 -1;07643 -1;07722 -1;10438 -1;09637 -1;10458 -1;12848 -1;13648 -1;09812 -1;13040 -1;11088 -1;13845 -1;13509 -1;13885 -1;14733 -1;15062 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02606 P000.0000;05510 P000.0025;07643 P000.0026;07722 P000.0027;10438 P000.0028;09637 P003.1154;10458 P000.0004;12848 P000.0006;13648 P000.0008;09812 P000.0018;13040 P000.0020;11088 P000.0022;13845 P000.0024;13509 P000.0045;13885 P000.0012;14733 P000.0014;15062 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02601 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-13289) 16777216, degreeTerms% "02601 1;02605 -1;05530 -1;07643 -1;09650 -1;10438 -1;07746 -1;10458 -1;12859 -1;13648 -1;09879 -1;13040 -1;13471 -1;13845 -1;11159 -1;13885 -1;14776 -1;15062 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02605 P000.0000;05530 P000.0029;07643 P000.0026;09650 P000.0030;10438 P000.0028;07746 P000.0003;10458 P000.0004;12859 P000.0007;13648 P000.0008;09879 P000.0019;13040 P000.0020;13471 P000.0023;13845 P000.0024;11159 P000.0011;13885 P000.0012;14776 P000.0015;15062 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02601 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1159209) 67108864, degreeTerms% "02601 1;02604 -1;06345 -1;07722 -1;09650 -1;10438 -1;12534 -1;12848 -1;12859 -1;13648 -1;10364 -1;11088 -1;13471 -1;13845 -1;14658 -1;14733 -1;14776 -1;15062 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02604 P000.0000;06345 P000.0032;07722 P000.0027;09650 P000.0030;10438 P000.0028;12534 P000.0005;12848 P000.0006;12859 P000.0007;13648 P000.0008;10364 P000.0021;11088 P000.0022;13471 P000.0023;13845 P000.0024;14658 P000.0033;14733 P000.0014;14776 P000.0015;15062 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02601 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2602081) 67108864, degreeTerms% "02601 1;02603 -1;06358 -1;09637 -1;07746 -1;10458 -1;12534 -1;12848 -1;12859 -1;13648 -1;10389 -1;13509 -1;11159 -1;13885 -1;14658 -1;14733 -1;14776 -1;15062 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02603 P000.0000;06358 P000.0001;09637 P003.1154;07746 P000.0003;10458 P000.0004;12534 P000.0005;12848 P000.0006;12859 P000.0007;13648 P000.0008;10389 P000.0009;13509 P000.0045;11159 P000.0011;13885 P000.0012;14658 P000.0033;14733 P000.0014;14776 P000.0015;15062 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02601 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2664277) 67108864, degreeTerms% "02601 1;02602 -1;08251 -1;09812 -1;09879 -1;13040 -1;10364 -1;11088 -1;13471 -1;13845 -1;10389 -1;13509 -1;11159 -1;13885 -1;14658 -1;14733 -1;14776 -1;15062 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02602 P000.0000;08251 P000.0017;09812 P000.0018;09879 P000.0019;13040 P000.0020;10364 P000.0021;11088 P000.0022;13471 P000.0023;13845 P000.0024;10389 P000.0009;13509 P000.0045;11159 P000.0011;13885 P000.0012;14658 P000.0033;14733 P000.0014;14776 P000.0015;15062 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05504 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-181867) 67108864, degreeTerms% "05504 1;05510 -1;16349 -1;17137 -1;17167 -1;18739 -1;18255 -1;19146 -1;22359 -1;23013 -1;18299 -1;22397 -1;19260 -1;23078 -1;25698 -1;26219 -1;26328 -1;27132 -1;24565 -1;24935 -1;24989 -1;27340 -1;27559 -1;27872 -1;28601 -1;29283 -1;27646 -1;28721 -1;27977 -1;29426 -1;29767 -1;29952 -1;30032 -1;30210 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05510 P000.0025;16349 P000.0301;17137 P000.0302;17167 P000.0303;18739 P000.0304;18255 R003.1107;19146 P000.0306;22359 P000.0307;23013 P000.0308;18299 P000.0309;22397 P000.0310;19260 P000.0311;23078 P000.0312;25698 P000.0313;26219 P000.0314;26328 P000.0315;27132 P000.0316;24565 P000.0317;24935 P000.0318;24989 P000.0319;27340 P001.0320;27559 P001.0321;27872 P001.0322;28601 P001.0323;29283 P001.0324;27646 P001.0325;28721 P001.0326;27977 P001.0327;29426 P001.0328;29767 P001.0329;29952 P001.0330;30032 P001.0331;30210 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05504 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (237233) 33554432, degreeTerms% "05504 1;05509 -1;16914 -1;17137 -1;18635 -1;18739 -1;18988 -1;19146 -1;22918 -1;23013 -1;22227 -1;22397 -1;22956 -1;23078 -1;26108 -1;26219 -1;27054 -1;27132 -1;24871 -1;24935 -1;27304 -1;27340 -1;27785 -1;27872 -1;29205 -1;29283 -1;28655 -1;28721 -1;29348 -1;29426 -1;29906 -1;29952 -1;30119 -1;30210 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05509 P000.0025;16914 P001.0365;17137 P000.0302;18635 P001.0334;18739 P000.0304;18988 P001.0335;19146 P000.0306;22918 P001.0336;23013 P000.0308;22227 P001.0337;22397 P000.0310;22956 P001.0338;23078 P000.0312;26108 P001.0339;26219 P000.0314;27054 P001.0340;27132 P000.0316;24871 P001.0366;24935 P000.0318;27304 P001.0342;27340 P001.0320;27785 R003.1108;27872 P001.0322;29205 P001.0344;29283 P001.0324;28655 P001.0345;28721 P001.0326;29348 P001.0346;29426 P001.0328;29906 P001.0347;29952 P001.0330;30119 P001.0348;30210 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05504 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1704211) 67108864, degreeTerms% "05504 1;05508 -1;16934 -1;17167 -1;18635 -1;18739 -1;22183 -1;22359 -1;22918 -1;23013 -1;19099 -1;19260 -1;22956 -1;23078 -1;26283 -1;26328 -1;27054 -1;27132 -1;24888 -1;24989 -1;27304 -1;27340 -1;28535 -1;28601 -1;29205 -1;29283 -1;27935 -1;27977 -1;29348 -1;29426 -1;29989 -1;30032 -1;30119 -1;30210 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05508 P000.0025;16934 P001.0349;17167 P000.0303;18635 P001.0334;18739 P000.0304;22183 P001.0350;22359 P000.0307;22918 P001.0336;23013 P000.0308;19099 P001.0351;19260 P000.0311;22956 P001.0338;23078 P000.0312;26283 P001.0352;26328 P000.0315;27054 P001.0340;27132 P000.0316;24888 P001.0353;24989 P000.0319;27304 P001.0342;27340 P001.0320;28535 P001.0354;28601 P001.0323;29205 P001.0344;29283 P001.0324;27935 P001.0355;27977 P001.0327;29348 P001.0346;29426 P001.0328;29989 P001.0356;30032 P001.0331;30119 P001.0348;30210 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05808
end
