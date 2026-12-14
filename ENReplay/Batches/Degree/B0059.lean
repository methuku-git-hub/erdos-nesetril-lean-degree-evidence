module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P004
public import ENReplay.DegreeTransfer.P005
public import ENReplay.DegreeTransfer.R000
public import ENReplay.DegreeTransfer.R001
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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639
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
public import ENReplay.Keys.P031
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCompact.Counts2Part000
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P016
public import ENReplay.Keys.P019
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import ENReplay.Keys.P015

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03776

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02399 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-932779) 67108864, degreeTerms% "02399 1;02400 -1;12011 -1;12510 -1;13059 -2;13369 -2;14030 -1;14306 -1;13138 -1;13388 -1;14044 -2;14320 -2;14393 -1;14485 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02400 P003.1018;12011 P003.1053;12510 P003.1032;13059 P003.1044;13369 P003.1033;13059 P003.1061;13369 P003.1034;14030 P003.1045;14306 P003.1035;13138 P003.1071;13388 P003.1036;14044 P003.1046;14320 P003.1037;14044 P003.1052;14320 P003.1038;14393 R001.0378;14485 R001.0377"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04684 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-684529) 67108864, degreeTerms% "04684 1;04688 -1;16174 -1;16666 -2;17912 -1;16672 -1;17914 -2;21618 -1;21750 -2;22479 -4;23165 -2;22482 -2;23167 -4;23480 -2;23609 -1;23909 -2;24094 -1;23912 -1;24096 -2;24130 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04688 P003.1024;16174 R000.0309;16666 R000.0310;16666 R000.0311;17912 R000.0312;16672 R000.0313;17914 R000.0314;17914 R000.0315;21618 R000.0316;21750 R000.0317;22479 R000.0318;22479 R000.0319;23165 R001.0320;22482 R001.0321;23167 R001.0322;23167 R001.0323;23480 R001.0324;21750 R001.0325;22479 R001.0326;22479 R001.0327;23165 R001.0328;22482 R001.0329;23167 R001.0330;23167 R001.0331;23480 R001.0332;23609 R001.0333;23909 R001.0334;23909 R001.0335;24094 R001.0336;23912 R001.0337;24096 R001.0338;24096 R001.0339;24130 R001.0340"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04684 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-472547) 67108864, degreeTerms% "04684 1;04687 -1;16503 -1;16666 -1;17842 -1;17912 -1;17845 -1;17914 -1;21604 -1;21618 -1;22431 -2;22479 -2;23114 -2;23165 -2;23116 -2;23167 -2;23446 -2;23480 -2;23867 -1;23909 -1;24049 -1;24094 -1;24051 -1;24096 -1;24111 -1;24130 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04687 R001.0371;16503 R001.0341;16666 R000.0310;17842 R001.0342;17912 R000.0312;17845 R001.0343;17914 R000.0314;21604 R001.0344;21618 R000.0316;22431 R001.0345;22479 R000.0318;23114 R001.0346;23165 R001.0320;23116 R001.0347;23167 R001.0322;23446 R001.0348;23480 R001.0324;22431 R001.0349;22479 R001.0326;23114 R001.0350;23165 R001.0328;23116 R001.0351;23167 R001.0330;23446 R001.0352;23480 R001.0332;23867 R001.0353;23909 R001.0334;24049 R001.0354;24094 R001.0336;24051 R001.0355;24096 R001.0338;24111 R001.0356;24130 R001.0340"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-472547) 67108864, degreeTerms% "04684 1;04687 -1;16503 -1;16666 -1;17842 -1;17912 -1;17845 -1;17914 -1;21604 -1;21618 -1;22431 -2;22479 -2;23114 -2;23165 -2;23116 -2;23167 -2;23446 -2;23480 -2;23867 -1;23909 -1;24049 -1;24094 -1;24051 -1;24096 -1;24111 -1;24130 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04684 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-731855) 67108864, degreeTerms% "04684 1;04686 -1;16509 -1;16672 -1;17845 -2;17914 -2;21604 -1;21618 -1;22434 -2;22482 -2;23116 -4;23167 -4;23446 -2;23480 -2;23870 -1;23912 -1;24051 -2;24096 -2;24111 -1;24130 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04686 P003.1024;16509 R001.0372;16672 R000.0313;17845 R001.0343;17914 R000.0314;17845 R001.0359;17914 R000.0315;21604 R001.0344;21618 R000.0316;22434 R001.0368;22482 R001.0321;23116 R001.0347;23167 R001.0322;23116 R001.0361;23167 R001.0323;23446 R001.0348;23480 R001.0324;22434 R001.0373;22482 R001.0329;23116 R001.0351;23167 R001.0330;23116 R001.0363;23167 R001.0331;23446 R001.0352;23480 R001.0332;23870 R001.0370;23912 R001.0337;24051 R001.0355;24096 R001.0338;24051 R001.0365;24096 R001.0339;24111 R001.0356;24130 R001.0340"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04684 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (32383) 8388608, degreeTerms% "04684 1;04685 -1;21683 -1;21750 -1;22431 -2;22479 -2;23114 -1;23165 -1;22434 -1;22482 -1;23116 -2;23167 -2;23446 -1;23480 -1;23588 -1;23609 -1;23867 -2;23909 -2;24049 -1;24094 -1;23870 -1;23912 -1;24051 -2;24096 -2;24111 -1;24130 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04685 R001.0366;21683 R001.0367;21750 R000.0317;22431 R001.0345;22479 R000.0318;22431 R001.0360;22479 R000.0319;23114 R001.0346;23165 R001.0320;22434 R001.0368;22482 R001.0321;23116 R001.0347;23167 R001.0322;23116 R001.0361;23167 R001.0323;23446 R001.0348;23480 R001.0324;23588 R001.0369;23609 R001.0333;23867 R001.0353;23909 R001.0334;23867 R001.0364;23909 R001.0335;24049 R001.0354;24094 R001.0336;23870 R001.0370;23912 R001.0337;24051 R001.0355;24096 R001.0338;24051 R001.0365;24096 R001.0339;24111 R001.0356;24130 R001.0340"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (32383) 8388608, degreeTerms% "04684 1;04685 -1;21683 -1;21750 -1;22431 -2;22479 -2;23114 -1;23165 -1;22434 -1;22482 -1;23116 -2;23167 -2;23446 -1;23480 -1;23588 -1;23609 -1;23867 -2;23909 -2;24049 -1;24094 -1;23870 -1;23912 -1;24051 -2;24096 -2;24111 -1;24130 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00695 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1026403) 16777216, degreeTerms% "00695 1;00696 -1;02419 -1;03366 -1;03457 -2;03674 -2;03739 -1;03769 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00696 P001.0480;02419 P003.1056;03366 P003.1020;03457 P003.1014;03674 P003.1015;03457 P003.1023;03674 P003.1021;03739 P003.1016;03769 P003.1070"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00695 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-69321) 8388608, degreeTerms% "00695 1;00708 -1;02297 -1;03366 -1;03291 -2;03674 -2;03655 -1;03769 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00708 P001.0480;02297 P003.1018;03291 P000.0174;03291 P003.1019;03655 P000.0281;03366 P003.1020;03674 P003.1015;03674 P003.1021;03769 P003.1070"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00695 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-831011) 67108864, degreeTerms% "00695 1;00699 -1;02329 -1;03457 -1;03291 -1;03674 -1;03398 -1;03739 -1;03655 -1;03769 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00699 P003.1055;02329 P003.1012;03291 P000.0174;03398 P003.1013;03655 P000.0281;03457 P003.1014;03674 P003.1015;03739 P003.1016;03769 P003.1070"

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-831011) 67108864, degreeTerms% "00695 1;00699 -1;02329 -1;03457 -1;03291 -1;03674 -1;03398 -1;03739 -1;03655 -1;03769 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02415 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-486541) 16777216, degreeTerms% "02415 1;02419 -1;04693 -1;06978 -1;06992 -2;09467 -2;09486 -1;12281 -1;12515 -1;13375 -1;13382 -2;14313 -2;14326 -1;14490 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02419 P003.1018;04693 P003.1024;06978 P003.1025;06992 P003.1026;09467 P003.1027;06992 P003.1028;09467 P003.1029;09486 P003.1030;12281 P003.1031;12515 P003.1032;13375 P003.1033;13382 P003.1034;14313 P003.1035;13382 P003.1036;14313 P003.1037;14326 P003.1038;14490 R001.0377"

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
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02415 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-38753) 33554432, degreeTerms% "02415 1;02418 -1;05916 -1;06978 -1;09040 -2;09467 -2;12209 -1;12281 -1;13065 -1;13375 -1;14037 -2;14313 -2;14398 -1;14490 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02418 P003.1018;05916 P003.1060;06978 P003.1025;09040 P003.1041;09467 P003.1027;09040 P003.1042;09467 P003.1029;12209 P003.1043;12281 P003.1031;13065 P003.1044;13375 P003.1033;14037 P003.1045;14313 P003.1035;14037 P003.1046;14313 P003.1037;14398 R001.0378;14490 R001.0377"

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
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02415 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-296719) 33554432, degreeTerms% "02415 1;02417 -1;05946 -1;06992 -1;09040 -1;09467 -1;09067 -1;09486 -1;12209 -1;12281 -1;13102 -1;13382 -1;14037 -1;14313 -1;14050 -1;14326 -1;14398 -1;14490 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02417 P003.1048;05946 P003.1072;06992 P003.1026;09040 P003.1041;09467 P003.1027;09067 P003.1050;09486 P003.1030;12209 P003.1043;12281 P003.1031;13102 P003.1061;13382 P003.1034;14037 P003.1045;14313 P003.1035;14050 P003.1052;14326 P003.1038;14398 R001.0378;14490 R001.0377"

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-296719) 33554432, degreeTerms% "02415 1;02417 -1;05946 -1;06992 -1;09040 -1;09467 -1;09067 -1;09486 -1;12209 -1;12281 -1;13102 -1;13382 -1;14037 -1;14313 -1;14050 -1;14326 -1;14398 -1;14490 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02415 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-767149) 33554432, degreeTerms% "02415 1;02416 -1;12017 -1;12515 -1;13065 -1;13375 -1;13102 -2;13382 -2;14037 -2;14313 -2;14050 -1;14326 -1;14398 -1;14490 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02416 P003.1018;12017 P003.1053;12515 P003.1032;13065 P003.1044;13375 P003.1033;13102 P003.1061;13382 P003.1034;14037 P003.1045;14313 P003.1035;13102 P003.1071;13382 P003.1036;14037 P003.1046;14313 P003.1037;14050 P003.1052;14326 P003.1038;14398 R001.0378;14490 R001.0377"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03776
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04689 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1707271) 67108864, degreeTerms% "04689 1;04693 -1;16175 -1;16667 -1;16669 -2;17913 -2;17916 -1;21619 -1;21751 -2;22480 -2;22481 -4;23166 -4;23168 -2;23481 -2;23610 -1;23910 -1;23911 -2;24095 -2;24097 -1;24131 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04693 P003.1024;16175 R000.0309;16667 R000.0310;16669 R000.0311;17913 R000.0312;16669 R000.0313;17913 R000.0314;17916 R000.0315;21619 R000.0316;21751 R000.0317;22480 R000.0318;22481 R000.0319;23166 R001.0320;22481 R001.0321;23166 R001.0322;23168 R001.0323;23481 R001.0324;21751 R001.0325;22480 R001.0326;22481 R001.0327;23166 R001.0328;22481 R001.0329;23166 R001.0330;23168 R001.0331;23481 R001.0332;23610 R001.0333;23910 R001.0334;23911 R001.0335;24095 R001.0336;23911 R001.0337;24095 R001.0338;24097 R001.0339;24131 R001.0340"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04689 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (14599) 4194304, degreeTerms% "04689 1;04692 -1;16504 -1;16667 -1;17843 -2;17913 -2;21605 -1;21619 -1;22432 -2;22480 -2;23115 -4;23166 -4;23447 -2;23481 -2;23868 -1;23910 -1;24050 -2;24095 -2;24112 -1;24131 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04692 P003.1024;16504 R001.0341;16667 R000.0310;17843 R001.0342;17913 R000.0312;17843 R001.0343;17913 R000.0314;21605 R001.0344;21619 R000.0316;22432 R001.0345;22480 R000.0318;23115 R001.0346;23166 R001.0320;23115 R001.0347;23166 R001.0322;23447 R001.0348;23481 R001.0324;22432 R001.0349;22480 R001.0326;23115 R001.0350;23166 R001.0328;23115 R001.0351;23166 R001.0330;23447 R001.0352;23481 R001.0332;23868 R001.0353;23910 R001.0334;24050 R001.0354;24095 R001.0336;24050 R001.0355;24095 R001.0338;24112 R001.0356;24131 R001.0340"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04689 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-39923) 67108864, degreeTerms% "04689 1;04691 -1;16506 -1;16669 -1;17843 -1;17913 -1;17847 -1;17916 -1;21605 -1;21619 -1;22433 -2;22481 -2;23115 -2;23166 -2;23117 -2;23168 -2;23447 -2;23481 -2;23869 -1;23911 -1;24050 -1;24095 -1;24052 -1;24097 -1;24112 -1;24131 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04691 R001.0357;16506 R001.0358;16669 R000.0311;17843 R001.0342;17913 R000.0312;17847 R001.0359;17916 R000.0315;21605 R001.0344;21619 R000.0316;22433 R001.0360;22481 R000.0319;23115 R001.0346;23166 R001.0320;23117 R001.0361;23168 R001.0323;23447 R001.0348;23481 R001.0324;22433 R001.0362;22481 R001.0327;23115 R001.0350;23166 R001.0328;23117 R001.0363;23168 R001.0331;23447 R001.0352;23481 R001.0332;23869 R001.0364;23911 R001.0335;24050 R001.0354;24095 R001.0336;24052 R001.0365;24097 R001.0339;24112 R001.0356;24131 R001.0340"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-39923) 67108864, degreeTerms% "04689 1;04691 -1;16506 -1;16669 -1;17843 -1;17913 -1;17847 -1;17916 -1;21605 -1;21619 -1;22433 -2;22481 -2;23115 -2;23166 -2;23117 -2;23168 -2;23447 -2;23481 -2;23869 -1;23911 -1;24050 -1;24095 -1;24052 -1;24097 -1;24112 -1;24131 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04689 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-459045) 67108864, degreeTerms% "04689 1;04690 -1;21684 -1;21751 -1;22432 -1;22480 -1;22433 -2;22481 -2;23115 -2;23166 -2;23117 -1;23168 -1;23447 -1;23481 -1;23589 -1;23610 -1;23868 -1;23910 -1;23869 -2;23911 -2;24050 -2;24095 -2;24052 -1;24097 -1;24112 -1;24131 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04690 R001.0366;21684 R001.0367;21751 R000.0317;22432 R001.0345;22480 R000.0318;22433 R001.0360;22481 R000.0319;23115 R001.0346;23166 R001.0320;22433 R001.0368;22481 R001.0321;23115 R001.0347;23166 R001.0322;23117 R001.0361;23168 R001.0323;23447 R001.0348;23481 R001.0324;23589 R001.0369;23610 R001.0333;23868 R001.0353;23910 R001.0334;23869 R001.0364;23911 R001.0335;24050 R001.0354;24095 R001.0336;23869 R001.0370;23911 R001.0337;24050 R001.0355;24095 R001.0338;24052 R001.0365;24097 R001.0339;24112 R001.0356;24131 R001.0340"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-459045) 67108864, degreeTerms% "04689 1;04690 -1;21684 -1;21751 -1;22432 -1;22480 -1;22433 -2;22481 -2;23115 -2;23166 -2;23117 -1;23168 -1;23447 -1;23481 -1;23589 -1;23610 -1;23868 -1;23910 -1;23869 -2;23911 -2;24050 -2;24095 -2;24052 -1;24097 -1;24112 -1;24131 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00007 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2727333) 33554432, degreeTerms% "00007 1;00008 -1;00040 -1;00087 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00008 P001.0469;00040 P001.0470;00087 P001.0443"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00007 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3272373) 33554432, degreeTerms% "00007 1;00010 -1;00034 -1;00087 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00010 P001.0469;00034 P001.0442;00087 P001.0443"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00032 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-6768003) 67108864, degreeTerms% "00032 1;00041 -1;00131 -1;00296 -1;00415 -1;00599 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00041 P001.0442;00131 P001.0471;00296 P001.0445;00415 P001.0472;00599 P001.0447"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00032 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2320363) 33554432, degreeTerms% "00032 1;00035 -1;00178 -1;00296 -1;00487 -1;00599 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00035 P001.0442;00178 P001.0444;00296 P001.0445;00487 P001.0446;00599 P001.0447"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00032 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-936133) 16777216, degreeTerms% "00032 1;00033 -1;00242 -1;00415 -1;00487 -1;00599 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00033 P001.0442;00242 P001.0450;00415 P001.0472;00487 P001.0446;00599 P001.0447"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00236 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (5703047) 67108864, degreeTerms% "00236 1;00246 -1;00819 -1;01967 -1;01254 -1;02251 -1;01384 -1;02733 -1;02161 -1;03066 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00246 P001.0464;00819 P001.0452;01254 P001.0453;01384 P001.0454;02161 P001.0455;01967 P001.0456;02251 P001.0457;02733 P001.0458;03066 P001.0459"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00236 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3383303) 67108864, degreeTerms% "00236 1;00237 -1;01015 -1;01967 -1;01422 -1;02251 -1;02525 -1;02733 -1;02778 -1;03066 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00237 P001.0464;01015 P001.0474;01967 P001.0456;01422 P001.0466;02251 P001.0457;02525 P001.0473;02733 P001.0458;02778 P001.0463;03066 P001.0459"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00236 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3286239) 67108864, degreeTerms% "00236 1;00242 -1;00869 -1;01254 -1;01422 -1;02251 -1;01913 -1;02161 -1;02778 -1;03066 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00242 P001.0464;00869 P001.0465;01254 P001.0453;01913 P001.0461;02161 P001.0455;01422 P001.0466;02251 P001.0457;02778 P001.0463;03066 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00236 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-806859) 4194304, degreeTerms% "00236 1;00239 -1;01089 -1;01384 -1;02525 -1;02733 -1;01913 -1;02161 -1;02778 -1;03066 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00239 P001.0464;01089 P001.0460;01384 P001.0454;01913 P001.0461;02161 P001.0455;02525 P001.0473;02733 P001.0458;02778 P001.0463;03066 P001.0459"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00021 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3810611) 67108864, degreeTerms% "00021 1;00024 -1;00173 -1;00285 -1;00477 -1;00582 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00024 P001.0442;00173 P001.0444;00285 P001.0445;00477 P001.0446;00582 P001.0447"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03808

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00021 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-192285) 8388608, degreeTerms% "00021 1;00034 -1;00123 -1;00285 -1;00400 -1;00582 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00034 P001.0442;00123 P001.0448;00285 P001.0445;00400 P001.0449;00582 P001.0447"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00021 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2760943) 33554432, degreeTerms% "00021 1;00022 -1;00217 -1;00477 -1;00400 -1;00582 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00022 P001.0442;00217 P001.0450;00400 P001.0449;00477 P001.0446;00582 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00170 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (2179001) 67108864, degreeTerms% "00170 1;00175 -1;00761 -1;01116 -1;01841 -1;02040 -1;01288 -1;02044 -1;02636 -1;03027 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00175 P001.0464;00761 P002.0641;01116 P001.0453;01841 P002.0640;02040 P001.0455;01288 P001.0466;02044 P001.0457;02636 P001.0463;03027 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00170 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-512137) 67108864, degreeTerms% "00170 1;00178 -1;00758 -1;01116 -1;01285 -1;02040 -1;01844 -1;02044 -1;02628 -1;03027 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00178 P001.0451;00758 P001.0452;01116 P001.0453;01285 P001.0454;02040 P001.0455;01844 P001.0456;02044 P001.0457;02628 P001.0458;03027 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00170 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2898971) 67108864, degreeTerms% "00170 1;00172 -1;01010 -1;01841 -1;01285 -1;02040 -1;02520 -1;02636 -1;02628 -1;03027 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00172 P001.0464;01010 P001.0460;01285 P001.0454;01841 P002.0640;02040 P001.0455;02520 P001.0462;02628 P001.0458;02636 P001.0463;03027 P001.0459"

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00170 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1463553) 16777216, degreeTerms% "00170 1;00171 -1;01013 -1;01288 -1;01844 -1;02044 -1;02520 -1;02636 -1;02628 -1;03027 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00171 P001.0464;01013 P001.0468;01844 P001.0456;01288 P001.0466;02044 P001.0457;02520 P001.0462;02628 P001.0458;02636 P001.0463;03027 P001.0459"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01003 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1735243) 33554432, degreeTerms% "01003 1;01006 -1;04700 -1;05070 -1;05175 -1;05825 -1;07016 -1;08232 -1;08541 -1;08715 -1;07043 -1;08619 -1;08318 -1;08890 -1;09764 -1;09984 -1;10033 -1;10181 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01006 P001.0608;04700 P001.0633;05070 P001.0611;05175 P001.0626;05825 P001.0612;07016 P001.0634;08232 P001.0615;08541 P001.0628;08715 P001.0616;07043 P001.0635;08619 P001.0619;08318 P001.0630;08890 P001.0620;09764 P001.0636;09984 P001.0623;10033 P001.0632;10181 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01003 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (20451) 33554432, degreeTerms% "01003 1;01015 -1;03900 -1;05070 -1;04213 -1;05825 -1;05412 -1;08232 -1;06258 -1;08715 -1;06053 -1;08619 -1;06384 -1;08890 -1;09536 -1;09984 -1;09709 -1;10181 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01015 P001.0608;03900 P001.0609;04213 P001.0610;05070 P001.0611;05825 P001.0612;05412 P001.0613;06258 P001.0614;08232 P001.0615;08715 P001.0616;06053 P001.0617;06384 P001.0618;08619 P001.0619;08890 P001.0620;09536 P001.0621;09709 P001.0622;09984 P001.0623;10181 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01003 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (900125) 67108864, degreeTerms% "01003 1;01010 -1;03952 -1;05175 -1;04213 -1;05825 -1;05970 -1;08541 -1;06258 -1;08715 -1;05480 -1;08318 -1;06384 -1;08890 -1;09603 -1;10033 -1;09709 -1;10181 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01010 P001.0608;03952 P001.0625;04213 P001.0610;05175 P001.0626;05825 P001.0612;05970 P001.0627;06258 P001.0614;08541 P001.0628;08715 P001.0616;05480 P001.0629;06384 P001.0618;08318 P001.0630;08890 P001.0620;09603 P001.0631;09709 P001.0622;10033 P001.0632;10181 P001.0624"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01003 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (494041) 67108864, degreeTerms% "01003 1;01005 -1;04939 -1;07016 -1;05412 -1;08232 -1;05970 -1;08541 -1;06258 -1;08715 -1;09494 -1;09764 -1;09536 -1;09984 -1;09603 -1;10033 -1;09709 -1;10181 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01005 P001.0608;04939 P001.0637;05412 P001.0613;05970 P001.0627;06258 P001.0614;07016 P001.0634;08232 P001.0615;08541 P001.0628;08715 P001.0616;09494 P005.1611;09536 P001.0621;09603 P001.0631;09709 P001.0622;09764 P001.0636;09984 P001.0623;10033 P001.0632;10181 P001.0624"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01003 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3660787) 33554432, degreeTerms% "01003 1;01004 -1;04988 -1;07043 -1;06053 -1;08619 -1;05480 -1;08318 -1;06384 -1;08890 -1;09494 -1;09764 -1;09536 -1;09984 -1;09603 -1;10033 -1;09709 -1;10181 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01004 P001.0608;04988 P001.0639;06053 P001.0617;05480 P001.0629;06384 P001.0618;07043 P001.0635;08619 P001.0619;08318 P001.0630;08890 P001.0620;09494 P005.1611;09536 P001.0621;09603 P001.0631;09709 P001.0622;09764 P001.0636;09984 P001.0623;10033 P001.0632;10181 P001.0624"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00031 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1142761) 16777216, degreeTerms% "00031 1;00040 -1;00130 -1;00295 -1;00412 -1;00598 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00040 P001.0442;00130 P001.0448;00295 P001.0445;00412 P001.0449;00598 P001.0447"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00031 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-5716127) 67108864, degreeTerms% "00031 1;00034 -1;00177 -1;00295 -1;00486 -1;00598 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00034 P001.0442;00177 P001.0444;00295 P001.0445;00486 P001.0582;00598 P001.0447"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00031 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5784317) 33554432, degreeTerms% "00031 1;00032 -1;00236 -1;00412 -1;00486 -1;00598 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00032 P001.0442;00236 P001.0450;00412 P001.0449;00486 P001.0582;00598 P001.0447"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00120 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-843887) 33554432, degreeTerms% "00120 1;00131 -1;00731 -1;00884 -1;00949 -1;01528 -1;00945 -1;01527 -1;01624 -1;01780 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00131 P001.0448;00731 P001.0584;00884 P001.0585;00945 P001.0586;01527 P001.0587;00949 P001.0588;01528 P001.0589;01624 P001.0590;01780 P001.0591"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00120 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2910579) 33554432, degreeTerms% "00120 1;00124 -1;00757 -1;00884 -1;01280 -1;01528 -1;01279 -1;01527 -1;01699 -1;01780 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00124 P001.0448;00757 P001.0596;00884 P001.0585;01279 P001.0597;01527 P001.0587;01280 P001.0593;01528 P001.0589;01699 P001.0595;01780 P001.0591"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03824

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00120 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (148425) 16777216, degreeTerms% "00120 1;00121 -1;00814 -1;00949 -1;01280 -1;01528 -1;01376 -1;01624 -1;01699 -1;01780 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00121 P001.0448;00814 P001.0592;00949 P001.0588;01280 P001.0593;01528 P001.0589;01376 P001.0594;01624 P001.0590;01699 P001.0595;01780 P001.0591"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00120 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2481993) 67108864, degreeTerms% "00120 1;00122 -1;00806 -1;00945 -1;01279 -1;01527 -1;01376 -1;01624 -1;01699 -1;01780 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00122 P001.0448;00806 P001.0598;00945 P001.0586;01279 P001.0597;01527 P001.0587;01376 P001.0594;01624 P001.0590;01699 P001.0595;01780 P001.0591"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00805 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4335813) 67108864, degreeTerms% "00805 1;00819 -1;03813 -1;04786 -1;04025 -1;05307 -1;04100 -1;05583 -1;04598 -1;06510 -1;04817 -1;07157 -1;05340 -1;07530 -1;05617 -1;07680 -1;06551 -1;08043 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00819 P001.0452;03813 P001.0501;04025 P001.0502;04100 P001.0503;04598 P001.0504;04786 P001.0486;05307 P001.0488;05583 P001.0490;06510 P001.0492;04817 P001.0505;05340 P001.0506;05617 P001.0507;06551 P001.0508;07157 P001.0494;07530 P001.0496;07680 P001.0498;08043 P001.0500"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00805 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2186095) 67108864, degreeTerms% "00805 1;00807 -1;04699 -1;04786 -1;05015 -1;05307 -1;05412 -1;05583 -1;06258 -1;06510 -1;07039 -1;07157 -1;07440 -1;07530 -1;07596 -1;07680 -1;07843 -1;08043 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00807 P001.0452;04699 P001.0485;04786 P001.0486;05015 P001.0487;05307 P001.0488;05412 P001.0489;05583 P001.0490;06258 P001.0491;06510 P001.0492;07039 P001.0493;07157 P001.0494;07440 P001.0495;07530 P001.0496;07596 P001.0497;07680 P001.0498;07843 P001.0499;08043 P001.0500"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00805 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (663889) 33554432, degreeTerms% "00805 1;00814 -1;03884 -1;04025 -1;05015 -1;05307 -1;04516 -1;04598 -1;06258 -1;06510 -1;05045 -1;05340 -1;07440 -1;07530 -1;06299 -1;06551 -1;07843 -1;08043 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00814 P001.0452;03884 P001.0509;04025 P001.0502;04516 P001.0510;04598 P001.0504;05015 P001.0487;05307 P001.0488;06258 P001.0491;06510 P001.0492;05045 P001.0511;05340 P001.0506;06299 P001.0512;06551 P001.0508;07440 P001.0495;07530 P001.0496;07843 P001.0499;08043 P001.0500"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00805 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-346677) 16777216, degreeTerms% "00805 1;00810 -1;03924 -1;04100 -1;05412 -1;05583 -1;04516 -1;04598 -1;06258 -1;06510 -1;05450 -1;05617 -1;07596 -1;07680 -1;06299 -1;06551 -1;07843 -1;08043 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00810 P001.0452;03924 P001.0513;04100 P001.0503;04516 P001.0510;04598 P001.0504;05412 P001.0489;05583 P001.0490;06258 P001.0491;06510 P001.0492;05450 P001.0514;05617 P001.0507;06299 P001.0512;06551 P001.0508;07596 P001.0497;07680 P001.0498;07843 P001.0499;08043 P001.0500"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00805 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-382305) 4194304, degreeTerms% "00805 1;00806 -1;04728 -1;04817 -1;07039 -1;07157 -1;05045 -1;05340 -1;07440 -1;07530 -1;05450 -1;05617 -1;07596 -1;07680 -1;06299 -1;06551 -1;07843 -1;08043 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00806 P001.0452;04728 P001.0515;04817 P001.0505;05045 P001.0511;05340 P001.0506;05450 P001.0514;05617 P001.0507;06299 P001.0512;06551 P001.0508;07039 P001.0493;07157 P001.0494;07440 P001.0495;07530 P001.0496;07596 P001.0497;07680 P001.0498;07843 P001.0499;08043 P001.0500"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00167 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (973533) 16777216, degreeTerms% "00167 1;00173 -1;00760 -1;01114 -1;01287 -1;02043 -1;01839 -1;02038 -1;02635 -1;03025 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00173 P001.0464;00760 P001.0465;01114 P001.0453;01839 P001.0461;02038 P001.0455;01287 P001.0466;02043 P001.0457;02635 P001.0463;03025 P001.0459"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00167 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4644271) 67108864, degreeTerms% "00167 1;00177 -1;00756 -1;01114 -1;01843 -1;02043 -1;01278 -1;02038 -1;02623 -1;03025 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00177 P001.0451;00756 P001.0452;01114 P001.0453;01278 P001.0454;02038 P001.0455;01843 P001.0456;02043 P001.0457;02623 P001.0458;03025 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00167 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4306797) 33554432, degreeTerms% "00167 1;00168 -1;01012 -1;01287 -1;01843 -1;02043 -1;02516 -1;02635 -1;02623 -1;03025 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00168 P001.0464;01012 P001.0468;01843 P001.0456;01287 P001.0466;02043 P001.0457;02516 P001.0462;02623 P001.0458;02635 P001.0463;03025 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00167 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (5983851) 67108864, degreeTerms% "00167 1;00170 -1;01003 -1;01839 -1;01278 -1;02038 -1;02516 -1;02635 -1;02623 -1;03025 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00170 P001.0464;01003 P001.0460;01278 P001.0454;01839 P001.0461;02038 P001.0455;02516 P001.0462;02623 P001.0458;02635 P001.0463;03025 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00750 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3436151) 67108864, degreeTerms% "00750 1;00761 -1;03796 -1;03968 -1;04754 -1;05216 -1;04069 -1;04561 -1;05541 -1;06461 -1;04752 -1;05214 -1;07130 -1;07498 -1;05540 -1;06460 -1;07649 -1;08023 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00761 P001.0452;03796 P004.1366;03968 P001.0502;04069 P001.0503;04561 P001.0504;04752 P001.0486;05214 P001.0488;05540 P001.0490;06460 P001.0492;04754 R001.0380;05216 P001.0506;05541 P001.0507;06461 P001.0508;07130 P001.0494;07498 P001.0496;07649 P001.0498;08023 P001.0500"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00750 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (42315) 33554432, degreeTerms% "00750 1;00757 -1;03874 -1;03968 -1;04992 -1;05216 -1;04493 -1;04561 -1;06209 -1;06461 -1;04991 -1;05214 -1;07408 -1;07498 -1;06208 -1;06460 -1;07823 -1;08023 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00757 P001.0452;03874 P001.0509;03968 P001.0502;04493 P001.0510;04561 P001.0504;04991 P001.0487;05214 P001.0488;06208 P001.0491;06460 P001.0492;04992 P001.0511;05216 P001.0506;06209 P001.0512;06461 P001.0508;07408 P001.0495;07498 P001.0496;07823 P001.0499;08023 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00750 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1323) 262144, degreeTerms% "00750 1;00751 -1;04698 -1;04754 -1;04992 -1;05216 -1;05411 -1;05541 -1;06209 -1;06461 -1;07012 -1;07130 -1;07408 -1;07498 -1;07565 -1;07649 -1;07823 -1;08023 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00751 P001.0452;04698 P001.0515;04754 R001.0380;04992 P001.0511;05216 P001.0506;05411 P004.1303;05541 P001.0507;06209 P001.0512;06461 P001.0508;07012 P001.0493;07130 P001.0494;07408 P001.0495;07498 P001.0496;07565 P001.0497;07649 P001.0498;07823 P001.0499;08023 P001.0500"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00750 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (708587) 33554432, degreeTerms% "00750 1;00754 -1;03898 -1;04069 -1;04493 -1;04561 -1;05411 -1;05541 -1;06209 -1;06461 -1;05410 -1;05540 -1;06208 -1;06460 -1;07565 -1;07649 -1;07823 -1;08023 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00754 P001.0452;03898 P001.0513;04069 P001.0503;04493 P001.0510;04561 P001.0504;05410 P004.1302;05540 P001.0490;06208 P001.0491;06460 P001.0492;05411 P004.1303;05541 P001.0507;06209 P001.0512;06461 P001.0508;07565 P001.0497;07649 P001.0498;07823 P001.0499;08023 P001.0500"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00750 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2923213) 67108864, degreeTerms% "00750 1;00752 -1;04695 -1;04752 -1;04991 -1;05214 -1;07012 -1;07130 -1;07408 -1;07498 -1;05410 -1;05540 -1;06208 -1;06460 -1;07565 -1;07649 -1;07823 -1;08023 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00752 P001.0452;04695 P001.0522;04752 P001.0486;04991 P001.0487;05214 P001.0488;05410 P004.1302;05540 P001.0490;06208 P001.0491;06460 P001.0492;07012 P001.0493;07130 P001.0494;07408 P001.0495;07498 P001.0496;07565 P001.0497;07649 P001.0498;07823 P001.0499;08023 P001.0500"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03824
end
