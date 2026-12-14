module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10176
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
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
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import ENReplay.Keys.P010

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10176

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02150 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-52867) 2097152, degreeTerms% "02150 1;02153 -1;05865 -1;12797 -1;08762 -2;13567 -2;12063 -1;14007 -1;06742 -1;12930 -1;09273 -2;13770 -2;12182 -1;14283 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02153 B10176.0;05865 B10176.1;06742 B10176.2;08762 B10176.3;09273 B10176.4;08762 B10176.5;09273 B10176.6;12063 B10176.7;12182 B10176.8;12797 B10176.9;12930 B10176.10;13567 B10176.11;13770 B10176.12;13567 B10176.13;13770 B10176.14;14007 B10176.15;14283 B10176.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08538 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1214939) 33554432, degreeTerms% "08538 1;08543 -1;17767 -1;19505 -2;20931 -1;22678 -1;26718 -2;30748 -1;22885 -1;26983 -2;30983 -1;30417 -1;36779 -2;37882 -1;32054 -1;32207 -2;33158 -1;38137 -1;38176 -2;38215 -1;38238 -1;38325 -2;38428 -1;38476 -1;38582 -2;38704 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08543 B10176.17;17767 B10176.18;19505 B10176.19;19505 B10176.20;20931 B10176.21;22678 B10176.22;26718 B10176.23;26718 B10176.24;30748 B10176.25;22885 B10176.26;26983 B10176.27;26983 B10176.28;30983 B10176.29;30417 B10176.30;36779 B10176.31;36779 B10176.32;37882 B10176.33;32054 B10176.34;32207 B10176.35;32207 B10176.36;33158 B10176.37;38137 B10176.38;38176 B10176.39;38176 B10176.40;38215 B10176.41;38238 B10176.42;38325 B10176.43;38325 B10176.44;38428 B10176.45;38476 B10176.46;38582 B10176.47;38582 B10176.48;38704 B10176.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08538 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (230737) 33554432, degreeTerms% "08538 1;08542 -1;18145 -1;19505 -1;20030 -1;20931 -1;24741 -1;26718 -1;28129 -1;30748 -1;26497 -1;26983 -1;30865 -1;30983 -1;34723 -1;36779 -1;37852 -1;37882 -1;27554 -1;32207 -1;29697 -1;33158 -1;32237 -1;38176 -1;37033 -1;38215 -1;38274 -1;38325 -1;38377 -1;38428 -1;38519 -1;38582 -1;38643 -1;38704 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08542 B10176.50;18145 B10176.51;19505 B10176.19;20030 B10176.52;20931 B10176.21;24741 B10176.53;26718 B10176.23;28129 B10176.54;30748 B10176.25;26497 B10176.55;26983 B10176.27;30865 B10176.56;30983 B10176.29;34723 B10176.57;36779 B10176.31;37852 B10176.58;37882 B10176.33;27554 B10176.59;32207 B10176.35;29697 B10176.60;33158 B10176.37;32237 B10176.61;38176 B10176.39;37033 B10176.62;38215 B10176.41;38274 B10176.63;38325 B10176.43;38377 B10176.64;38428 B10176.45;38519 B10176.65;38582 B10176.47;38643 B10176.66;38704 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (230737) 33554432, degreeTerms% "08538 1;08542 -1;18145 -1;19505 -1;20030 -1;20931 -1;24741 -1;26718 -1;28129 -1;30748 -1;26497 -1;26983 -1;30865 -1;30983 -1;34723 -1;36779 -1;37852 -1;37882 -1;27554 -1;32207 -1;29697 -1;33158 -1;32237 -1;38176 -1;37033 -1;38215 -1;38274 -1;38325 -1;38377 -1;38428 -1;38519 -1;38582 -1;38643 -1;38704 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08538 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-202951) 8388608, degreeTerms% "08538 1;08541 -1;21643 -1;22678 -1;24741 -2;26718 -2;28129 -1;30748 -1;25055 -1;30417 -1;34723 -2;36779 -2;37852 -1;37882 -1;23533 -1;38137 -1;32237 -2;38176 -2;37033 -1;38215 -1;32348 -1;38476 -1;38519 -2;38582 -2;38643 -1;38704 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08541 B10176.17;21643 B10176.67;22678 B10176.22;24741 B10176.53;26718 B10176.23;24741 B10176.68;26718 B10176.24;28129 B10176.54;30748 B10176.25;25055 B10176.69;30417 B10176.30;34723 B10176.57;36779 B10176.31;34723 B10176.70;36779 B10176.32;37852 B10176.58;37882 B10176.33;23533 B10176.71;38137 B10176.38;32237 B10176.61;38176 B10176.39;32237 B10176.72;38176 B10176.40;37033 B10176.62;38215 B10176.41;32348 B10176.73;38476 B10176.46;38519 B10176.65;38582 B10176.47;38519 B10176.74;38582 B10176.48;38643 B10176.66;38704 B10176.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08538 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4725729) 67108864, degreeTerms% "08538 1;08540 -1;21916 -1;22885 -1;26497 -2;26983 -2;30865 -1;30983 -1;25055 -1;30417 -1;34723 -2;36779 -2;37852 -1;37882 -1;31306 -1;38238 -1;38274 -2;38325 -2;38377 -1;38428 -1;32348 -1;38476 -1;38519 -2;38582 -2;38643 -1;38704 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08540 B10176.17;21916 B10176.75;22885 B10176.26;26497 B10176.55;26983 B10176.27;26497 B10176.76;26983 B10176.28;30865 B10176.56;30983 B10176.29;25055 B10176.69;30417 B10176.30;34723 B10176.57;36779 B10176.31;34723 B10176.70;36779 B10176.32;37852 B10176.58;37882 B10176.33;31306 B10176.77;38238 B10176.42;38274 B10176.63;38325 B10176.43;38274 B10176.78;38325 B10176.44;38377 B10176.64;38428 B10176.45;32348 B10176.73;38476 B10176.46;38519 B10176.65;38582 B10176.47;38519 B10176.74;38582 B10176.48;38643 B10176.66;38704 B10176.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08538 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (284147) 33554432, degreeTerms% "08538 1;08539 -1;22671 -1;32054 -1;27554 -2;32207 -2;29697 -1;33158 -1;23533 -1;38137 -1;32237 -2;38176 -2;37033 -1;38215 -1;31306 -1;38238 -1;38274 -2;38325 -2;38377 -1;38428 -1;32348 -1;38476 -1;38519 -2;38582 -2;38643 -1;38704 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08539 B10176.17;22671 B10176.79;32054 B10176.34;27554 B10176.59;32207 B10176.35;27554 B10176.80;32207 B10176.36;29697 B10176.60;33158 B10176.37;23533 B10176.71;38137 B10176.38;32237 B10176.61;38176 B10176.39;32237 B10176.72;38176 B10176.40;37033 B10176.62;38215 B10176.41;31306 B10176.77;38238 B10176.42;38274 B10176.63;38325 B10176.43;38274 B10176.78;38325 B10176.44;38377 B10176.64;38428 B10176.45;32348 B10176.73;38476 B10176.46;38519 B10176.65;38582 B10176.47;38519 B10176.74;38582 B10176.48;38643 B10176.66;38704 B10176.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08544 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-776999) 16777216, degreeTerms% "08544 1;08549 -1;17768 -1;19507 -2;20933 -1;22680 -1;26720 -2;30750 -1;22887 -1;26985 -2;30984 -1;30419 -1;36781 -2;37883 -1;32052 -1;32205 -2;33156 -1;38138 -1;38177 -2;38216 -1;38239 -1;38326 -2;38429 -1;38477 -1;38583 -2;38705 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08549 B10176.17;17768 B10176.18;19507 B10176.19;19507 B10176.20;20933 B10176.21;22680 B10176.22;26720 B10176.23;26720 B10176.24;30750 B10176.25;22887 B10176.26;26985 B10176.27;26985 B10176.28;30984 B10176.29;30419 B10176.30;36781 B10176.31;36781 B10176.32;37883 B10176.33;32052 B10176.34;32205 B10176.35;32205 B10176.36;33156 B10176.37;38138 B10176.38;38177 B10176.39;38177 B10176.40;38216 B10176.41;38239 B10176.42;38326 B10176.43;38326 B10176.44;38429 B10176.45;38477 B10176.46;38583 B10176.47;38583 B10176.48;38705 B10176.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08544 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (103265) 16777216, degreeTerms% "08544 1;08548 -1;18146 -1;19507 -1;20031 -1;20933 -1;24744 -1;26720 -1;28130 -1;30750 -1;26498 -1;26985 -1;30866 -1;30984 -1;34728 -1;36781 -1;37853 -1;37883 -1;27544 -1;32205 -1;29696 -1;33156 -1;32239 -1;38177 -1;37035 -1;38216 -1;38276 -1;38326 -1;38378 -1;38429 -1;38521 -1;38583 -1;38644 -1;38705 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08548 B10176.50;18146 B10176.51;19507 B10176.19;20031 B10176.52;20933 B10176.21;24744 B10176.53;26720 B10176.23;28130 B10176.54;30750 B10176.25;26498 B10176.55;26985 B10176.27;30866 B10176.56;30984 B10176.29;34728 B10176.57;36781 B10176.31;37853 B10176.58;37883 B10176.33;27544 B10176.59;32205 B10176.35;29696 B10176.60;33156 B10176.37;32239 B10176.61;38177 B10176.39;37035 B10176.62;38216 B10176.41;38276 B10176.63;38326 B10176.43;38378 B10176.64;38429 B10176.45;38521 B10176.65;38583 B10176.47;38644 B10176.66;38705 B10176.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (103265) 16777216, degreeTerms% "08544 1;08548 -1;18146 -1;19507 -1;20031 -1;20933 -1;24744 -1;26720 -1;28130 -1;30750 -1;26498 -1;26985 -1;30866 -1;30984 -1;34728 -1;36781 -1;37853 -1;37883 -1;27544 -1;32205 -1;29696 -1;33156 -1;32239 -1;38177 -1;37035 -1;38216 -1;38276 -1;38326 -1;38378 -1;38429 -1;38521 -1;38583 -1;38644 -1;38705 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08544 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-151259) 8388608, degreeTerms% "08544 1;08547 -1;21646 -1;22680 -1;24744 -2;26720 -2;28130 -1;30750 -1;25060 -1;30419 -1;34728 -2;36781 -2;37853 -1;37883 -1;23535 -1;38138 -1;32239 -2;38177 -2;37035 -1;38216 -1;32350 -1;38477 -1;38521 -2;38583 -2;38644 -1;38705 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08547 B10176.17;21646 B10176.67;22680 B10176.22;24744 B10176.53;26720 B10176.23;24744 B10176.68;26720 B10176.24;28130 B10176.54;30750 B10176.25;25060 B10176.69;30419 B10176.30;34728 B10176.57;36781 B10176.31;34728 B10176.70;36781 B10176.32;37853 B10176.58;37883 B10176.33;23535 B10176.71;38138 B10176.38;32239 B10176.61;38177 B10176.39;32239 B10176.72;38177 B10176.40;37035 B10176.62;38216 B10176.41;32350 B10176.73;38477 B10176.46;38521 B10176.65;38583 B10176.47;38521 B10176.74;38583 B10176.48;38644 B10176.66;38705 B10176.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08544 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-76485) 8388608, degreeTerms% "08544 1;08546 -1;21917 -1;22887 -1;26498 -2;26985 -2;30866 -1;30984 -1;25060 -1;30419 -1;34728 -2;36781 -2;37853 -1;37883 -1;31297 -1;38239 -1;38276 -2;38326 -2;38378 -1;38429 -1;32350 -1;38477 -1;38521 -2;38583 -2;38644 -1;38705 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08546 B10176.17;21917 B10176.75;22887 B10176.26;26498 B10176.55;26985 B10176.27;26498 B10176.76;26985 B10176.28;30866 B10176.56;30984 B10176.29;25060 B10176.69;30419 B10176.30;34728 B10176.57;36781 B10176.31;34728 B10176.70;36781 B10176.32;37853 B10176.58;37883 B10176.33;31297 B10176.81;38239 B10176.42;38276 B10176.63;38326 B10176.43;38276 B10176.78;38326 B10176.44;38378 B10176.64;38429 B10176.45;32350 B10176.73;38477 B10176.46;38521 B10176.65;38583 B10176.47;38521 B10176.74;38583 B10176.48;38644 B10176.66;38705 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08544 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-316901) 16777216, degreeTerms% "08544 1;08545 -1;22657 -1;32052 -1;27544 -2;32205 -2;29696 -1;33156 -1;23535 -1;38138 -1;32239 -2;38177 -2;37035 -1;38216 -1;31297 -1;38239 -1;38276 -2;38326 -2;38378 -1;38429 -1;32350 -1;38477 -1;38521 -2;38583 -2;38644 -1;38705 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08545 B10176.17;22657 B10176.79;32052 B10176.34;27544 B10176.59;32205 B10176.35;27544 B10176.80;32205 B10176.36;29696 B10176.60;33156 B10176.37;23535 B10176.71;38138 B10176.38;32239 B10176.61;38177 B10176.39;32239 B10176.72;38177 B10176.40;37035 B10176.62;38216 B10176.41;31297 B10176.81;38239 B10176.42;38276 B10176.63;38326 B10176.43;38276 B10176.78;38326 B10176.44;38378 B10176.64;38429 B10176.45;32350 B10176.73;38477 B10176.46;38521 B10176.65;38583 B10176.47;38521 B10176.74;38583 B10176.48;38644 B10176.66;38705 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02166 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3298319) 67108864, degreeTerms% "02166 1;02167 -1;08555 -1;09845 -2;10993 -1;12363 -1;12634 -2;13412 -1;12813 -1;13586 -2;14013 -1;12955 -1;13789 -2;14289 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02167 B10176.0;08555 B10176.82;12363 B10176.83;09845 B10176.84;12634 B10176.85;09845 B10176.86;12634 B10176.87;10993 B10176.88;13412 B10176.89;12813 B10176.9;12955 B10176.10;13586 B10176.11;13789 B10176.12;13586 B10176.13;13789 B10176.14;14013 B10176.15;14289 B10176.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02166 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-408063) 33554432, degreeTerms% "02166 1;02172 -1;05292 -1;09845 -1;07494 -1;10993 -1;06558 -1;12634 -1;09009 -1;13412 -1;08776 -1;13586 -1;12068 -1;14013 -1;09285 -1;13789 -1;12187 -1;14289 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02172 B10176.90;05292 B10176.91;06558 B10176.92;07494 B10176.93;09009 B10176.94;08776 B10176.3;09285 B10176.4;12068 B10176.7;12187 B10176.8;09845 B10176.84;12634 B10176.85;10993 B10176.88;13412 B10176.89;13586 B10176.11;13789 B10176.12;14013 B10176.15;14289 B10176.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-408063) 33554432, degreeTerms% "02166 1;02172 -1;05292 -1;09845 -1;07494 -1;10993 -1;06558 -1;12634 -1;09009 -1;13412 -1;08776 -1;13586 -1;12068 -1;14013 -1;09285 -1;13789 -1;12187 -1;14289 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows10176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10192

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02166 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (17537) 2097152, degreeTerms% "02166 1;02177 -1;04609 -1;12363 -1;06558 -2;12634 -2;09009 -1;13412 -1;06761 -1;12955 -1;09285 -2;13789 -2;12187 -1;14289 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02177 B10176.0;04609 B10176.95;06558 B10176.92;06558 B10176.96;09009 B10176.94;06761 B10176.2;09285 B10176.4;09285 B10176.6;12187 B10176.8;12363 B10176.83;12634 B10176.85;12634 B10176.87;13412 B10176.89;12955 B10176.10;13789 B10176.12;13789 B10176.14;14289 B10176.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02166 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1038307) 67108864, degreeTerms% "02166 1;02169 -1;05875 -1;12813 -1;08776 -2;13586 -2;12068 -1;14013 -1;06761 -1;12955 -1;09285 -2;13789 -2;12187 -1;14289 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02169 B10176.0;05875 B10176.1;06761 B10176.2;08776 B10176.3;09285 B10176.4;08776 B10176.5;09285 B10176.6;12068 B10176.7;12187 B10176.8;12813 B10176.9;12955 B10176.10;13586 B10176.11;13789 B10176.12;13586 B10176.13;13789 B10176.14;14013 B10176.15;14289 B10176.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08550 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-193977) 33554432, degreeTerms% "08550 1;08555 -1;17769 -1;19508 -2;20934 -1;22683 -1;26721 -2;30751 -1;22890 -1;26987 -2;30985 -1;30424 -1;36785 -2;37887 -1;32036 -1;32163 -2;33125 -1;38135 -1;38155 -2;38217 -1;38242 -1;38327 -2;38430 -1;38478 -1;38584 -2;38706 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08555 B10176.17;17769 B10176.18;19508 B10176.19;19508 B10176.20;20934 B10176.21;22683 B10176.22;26721 B10176.23;26721 B10176.24;30751 B10176.25;22890 B10176.26;26987 B10176.27;26987 B10176.28;30985 B10176.29;30424 B10176.30;36785 B10176.31;36785 B10176.32;37887 B10176.33;32036 B10176.34;32163 B10176.35;32163 B10176.36;33125 B10176.37;38135 B10176.97;38155 B10176.98;38155 B10176.99;38217 B10176.41;38242 B10176.42;38327 B10176.43;38327 B10176.44;38430 B10176.45;38478 B10176.46;38584 B10176.47;38584 B10176.48;38706 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08550 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5787) 67108864, degreeTerms% "08550 1;08554 -1;18123 -1;19508 -1;20016 -1;20934 -1;24723 -1;26721 -1;28105 -1;30751 -1;26500 -1;26987 -1;30867 -1;30985 -1;34726 -1;36785 -1;37854 -1;37887 -1;27518 -1;32163 -1;29681 -1;33125 -1;32240 -1;38155 -1;37013 -1;38217 -1;38278 -1;38327 -1;38379 -1;38430 -1;38523 -1;38584 -1;38645 -1;38706 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08554 B10176.50;18123 B10176.51;19508 B10176.19;20016 B10176.52;20934 B10176.21;24723 B10176.53;26721 B10176.23;28105 B10176.54;30751 B10176.25;26500 B10176.55;26987 B10176.27;30867 B10176.56;30985 B10176.29;34726 B10176.57;36785 B10176.31;37854 B10176.58;37887 B10176.33;27518 B10176.59;32163 B10176.35;29681 B10176.60;33125 B10176.37;32240 B10176.61;38155 B10176.98;37013 B10176.62;38217 B10176.41;38278 B10176.63;38327 B10176.43;38379 B10176.64;38430 B10176.45;38523 B10176.65;38584 B10176.47;38645 B10176.66;38706 B10176.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-5787) 67108864, degreeTerms% "08550 1;08554 -1;18123 -1;19508 -1;20016 -1;20934 -1;24723 -1;26721 -1;28105 -1;30751 -1;26500 -1;26987 -1;30867 -1;30985 -1;34726 -1;36785 -1;37854 -1;37887 -1;27518 -1;32163 -1;29681 -1;33125 -1;32240 -1;38155 -1;37013 -1;38217 -1;38278 -1;38327 -1;38379 -1;38430 -1;38523 -1;38584 -1;38645 -1;38706 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08550 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-672103) 67108864, degreeTerms% "08550 1;08553 -1;21647 -1;22683 -1;24723 -2;26721 -2;28105 -1;30751 -1;25061 -1;30424 -1;34726 -2;36785 -2;37854 -1;37887 -1;23537 -1;38135 -1;32240 -2;38155 -2;37013 -1;38217 -1;32353 -1;38478 -1;38523 -2;38584 -2;38645 -1;38706 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08553 B10176.17;21647 B10176.67;22683 B10176.22;24723 B10176.53;26721 B10176.23;24723 B10176.68;26721 B10176.24;28105 B10176.54;30751 B10176.25;25061 B10176.69;30424 B10176.30;34726 B10176.57;36785 B10176.31;34726 B10176.70;36785 B10176.32;37854 B10176.58;37887 B10176.33;23537 B10176.71;38135 B10176.97;32240 B10176.61;38155 B10176.98;32240 B10176.72;38155 B10176.99;37013 B10176.62;38217 B10176.41;32353 B10176.73;38478 B10176.46;38523 B10176.65;38584 B10176.47;38523 B10176.74;38584 B10176.48;38645 B10176.66;38706 B10176.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08550 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-239735) 16777216, degreeTerms% "08550 1;08552 -1;21919 -1;22890 -1;26500 -2;26987 -2;30867 -1;30985 -1;25061 -1;30424 -1;34726 -2;36785 -2;37854 -1;37887 -1;31308 -1;38242 -1;38278 -2;38327 -2;38379 -1;38430 -1;32353 -1;38478 -1;38523 -2;38584 -2;38645 -1;38706 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08552 B10176.17;21919 B10176.75;22890 B10176.26;26500 B10176.55;26987 B10176.27;26500 B10176.76;26987 B10176.28;30867 B10176.56;30985 B10176.29;25061 B10176.69;30424 B10176.30;34726 B10176.57;36785 B10176.31;34726 B10176.70;36785 B10176.32;37854 B10176.58;37887 B10176.33;31308 B10176.77;38242 B10176.42;38278 B10176.63;38327 B10176.43;38278 B10176.78;38327 B10176.44;38379 B10176.64;38430 B10176.45;32353 B10176.73;38478 B10176.46;38523 B10176.65;38584 B10176.47;38523 B10176.74;38584 B10176.48;38645 B10176.66;38706 B10176.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08550 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (433993) 67108864, degreeTerms% "08550 1;08551 -1;22672 -1;32036 -1;27518 -2;32163 -2;29681 -1;33125 -1;23537 -1;38135 -1;32240 -2;38155 -2;37013 -1;38217 -1;31308 -1;38242 -1;38278 -2;38327 -2;38379 -1;38430 -1;32353 -1;38478 -1;38523 -2;38584 -2;38645 -1;38706 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08551 B10176.17;22672 B10176.79;32036 B10176.34;27518 B10176.59;32163 B10176.35;27518 B10176.80;32163 B10176.36;29681 B10176.60;33125 B10176.37;23537 B10176.71;38135 B10176.97;32240 B10176.61;38155 B10176.98;32240 B10176.72;38155 B10176.99;37013 B10176.62;38217 B10176.41;31308 B10176.77;38242 B10176.42;38278 B10176.63;38327 B10176.43;38278 B10176.78;38327 B10176.44;38379 B10176.64;38430 B10176.45;32353 B10176.73;38478 B10176.46;38523 B10176.65;38584 B10176.47;38523 B10176.74;38584 B10176.48;38645 B10176.66;38706 B10176.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02066 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (2708263) 67108864, degreeTerms% "02066 1;02067 -1;08562 -1;09894 -1;09999 -1;11037 -1;12346 -1;12658 -1;12679 -1;13427 -1;12760 -1;13473 -1;13527 -1;13979 -1;12888 -1;13676 -1;13730 -1;14255 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02067 B10176.0;08562 B10176.82;12346 B10176.83;09894 B10176.84;12658 B10176.100;09999 B10176.86;12679 B10176.101;11037 B10176.88;13427 B10176.102;12760 B10176.9;12888 B10176.10;13473 B10176.11;13676 B10176.12;13527 B10176.13;13730 B10176.14;13979 B10176.15;14255 B10176.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02066 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1761153) 67108864, degreeTerms% "02066 1;02076 -1;05250 -1;09894 -1;07524 -1;11037 -1;06425 -1;12658 -1;08929 -1;13427 -1;08671 -1;13473 -1;12031 -1;13979 -1;09192 -1;13676 -1;12150 -1;14255 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02076 B10176.0;05250 B10176.91;06425 B10176.92;07524 B10176.93;08929 B10176.94;08671 B10176.3;09192 B10176.4;12031 B10176.7;12150 B10176.8;09894 B10176.84;12658 B10176.100;11037 B10176.88;13427 B10176.102;13473 B10176.11;13676 B10176.12;13979 B10176.15;14255 B10176.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02066 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1031255) 67108864, degreeTerms% "02066 1;02072 -1;05376 -1;09999 -1;07524 -1;11037 -1;06474 -1;12679 -1;08929 -1;13427 -1;08720 -1;13527 -1;12031 -1;13979 -1;09231 -1;13730 -1;12150 -1;14255 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02072 B10176.0;05376 B10176.103;06474 B10176.96;07524 B10176.93;08929 B10176.94;08720 B10176.5;09231 B10176.6;12031 B10176.7;12150 B10176.8;09999 B10176.86;12679 B10176.101;11037 B10176.88;13427 B10176.102;13527 B10176.13;13730 B10176.14;13979 B10176.15;14255 B10176.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02066 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (239951) 33554432, degreeTerms% "02066 1;02081 -1;04573 -1;12346 -1;06425 -1;12658 -1;06474 -1;12679 -1;08929 -1;13427 -1;06676 -1;12888 -1;09192 -1;13676 -1;09231 -1;13730 -1;12150 -1;14255 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02081 B10176.0;04573 B10176.95;06425 B10176.92;06474 B10176.96;08929 B10176.94;06676 B10176.2;09192 B10176.4;09231 B10176.6;12150 B10176.8;12346 B10176.83;12658 B10176.100;12679 B10176.101;13427 B10176.102;12888 B10176.10;13676 B10176.12;13730 B10176.14;14255 B10176.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02066 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-543075) 16777216, degreeTerms% "02066 1;02069 -1;05835 -1;12760 -1;08671 -1;13473 -1;08720 -1;13527 -1;12031 -1;13979 -1;06676 -1;12888 -1;09192 -1;13676 -1;09231 -1;13730 -1;12150 -1;14255 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02069 B10176.0;05835 B10176.1;06676 B10176.2;08671 B10176.3;09192 B10176.4;08720 B10176.5;09231 B10176.6;12031 B10176.7;12150 B10176.8;12760 B10176.9;12888 B10176.10;13473 B10176.11;13676 B10176.12;13527 B10176.13;13730 B10176.14;13979 B10176.15;14255 B10176.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08556 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3290333) 67108864, degreeTerms% "08556 1;08562 -1;17770 -1;19509 -1;19512 -1;20935 -1;22681 -1;26722 -1;26725 -1;30752 -1;22891 -1;26988 -1;26992 -1;30988 -1;30420 -1;36782 -1;36787 -1;37888 -1;32043 -1;32180 -1;32193 -1;33143 -1;38141 -1;38168 -1;38178 -1;38218 -1;38244 -1;38328 -1;38330 -1;38431 -1;38479 -1;38585 -1;38587 -1;38707 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08562 B10176.17;17770 B10176.18;19509 B10176.19;19512 B10176.20;20935 B10176.21;22681 B10176.22;26722 B10176.23;26725 B10176.24;30752 B10176.25;22891 B10176.26;26988 B10176.27;26992 B10176.28;30988 B10176.29;30420 B10176.30;36782 B10176.31;36787 B10176.32;37888 B10176.33;32043 B10176.34;32180 B10176.35;32193 B10176.36;33143 B10176.37;38141 B10176.97;38168 B10176.98;38178 B10176.40;38218 B10176.41;38244 B10176.42;38328 B10176.43;38330 B10176.44;38431 B10176.45;38479 B10176.46;38585 B10176.47;38587 B10176.48;38707 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08556 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (11931) 4194304, degreeTerms% "08556 1;08561 -1;18130 -1;19509 -1;20022 -1;20935 -1;24715 -1;26722 -1;28114 -1;30752 -1;26501 -1;26988 -1;30869 -1;30988 -1;34717 -1;36782 -1;37855 -1;37888 -1;27526 -1;32180 -1;29690 -1;33143 -1;32213 -1;38168 -1;37022 -1;38218 -1;38258 -1;38328 -1;38380 -1;38431 -1;38497 -1;38585 -1;38646 -1;38707 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08561 B10176.17;18130 B10176.51;19509 B10176.19;20022 B10176.52;20935 B10176.21;24715 B10176.53;26722 B10176.23;28114 B10176.54;30752 B10176.25;26501 B10176.55;26988 B10176.27;30869 B10176.56;30988 B10176.29;34717 B10176.57;36782 B10176.31;37855 B10176.58;37888 B10176.33;27526 B10176.59;32180 B10176.35;29690 B10176.104;33143 B10176.37;32213 B10176.61;38168 B10176.98;37022 B10176.62;38218 B10176.41;38258 B10176.63;38328 B10176.43;38380 B10176.64;38431 B10176.45;38497 B10176.65;38585 B10176.47;38646 B10176.66;38707 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08556 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1199831) 67108864, degreeTerms% "08556 1;08560 -1;18147 -1;19512 -1;20022 -1;20935 -1;24742 -1;26725 -1;28114 -1;30752 -1;26505 -1;26992 -1;30869 -1;30988 -1;34724 -1;36787 -1;37855 -1;37888 -1;27551 -1;32193 -1;29690 -1;33143 -1;32222 -1;38178 -1;37022 -1;38218 -1;38267 -1;38330 -1;38380 -1;38431 -1;38512 -1;38587 -1;38646 -1;38707 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08560 B10176.17;18147 B10176.105;19512 B10176.20;20022 B10176.52;20935 B10176.21;24742 B10176.68;26725 B10176.24;28114 B10176.54;30752 B10176.25;26505 B10176.76;26992 B10176.28;30869 B10176.56;30988 B10176.29;34724 B10176.70;36787 B10176.32;37855 B10176.58;37888 B10176.33;27551 B10176.80;32193 B10176.36;29690 B10176.104;33143 B10176.37;32222 B10176.72;38178 B10176.40;37022 B10176.62;38218 B10176.41;38267 B10176.78;38330 B10176.44;38380 B10176.64;38431 B10176.45;38512 B10176.74;38587 B10176.48;38646 B10176.66;38707 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08556 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-438021) 67108864, degreeTerms% "08556 1;08559 -1;21644 -1;22681 -1;24715 -1;26722 -1;24742 -1;26725 -1;28114 -1;30752 -1;25056 -1;30420 -1;34717 -1;36782 -1;34724 -1;36787 -1;37855 -1;37888 -1;23528 -1;38141 -1;32213 -1;38168 -1;32222 -1;38178 -1;37022 -1;38218 -1;32334 -1;38479 -1;38497 -1;38585 -1;38512 -1;38587 -1;38646 -1;38707 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08559 B10176.17;21644 B10176.67;22681 B10176.22;24715 B10176.53;26722 B10176.23;24742 B10176.68;26725 B10176.24;28114 B10176.54;30752 B10176.25;25056 B10176.69;30420 B10176.30;34717 B10176.57;36782 B10176.31;34724 B10176.70;36787 B10176.32;37855 B10176.58;37888 B10176.33;23528 B10176.71;38141 B10176.97;32213 B10176.61;38168 B10176.98;32222 B10176.72;38178 B10176.40;37022 B10176.62;38218 B10176.41;32334 B10176.73;38479 B10176.46;38497 B10176.65;38585 B10176.47;38512 B10176.74;38587 B10176.48;38646 B10176.66;38707 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08556 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (665867) 33554432, degreeTerms% "08556 1;08558 -1;21918 -1;22891 -1;26501 -1;26988 -1;26505 -1;26992 -1;30869 -1;30988 -1;25056 -1;30420 -1;34717 -1;36782 -1;34724 -1;36787 -1;37855 -1;37888 -1;31301 -1;38244 -1;38258 -1;38328 -1;38267 -1;38330 -1;38380 -1;38431 -1;32334 -1;38479 -1;38497 -1;38585 -1;38512 -1;38587 -1;38646 -1;38707 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08558 B10176.17;21918 B10176.75;22891 B10176.26;26501 B10176.55;26988 B10176.27;26505 B10176.76;26992 B10176.28;30869 B10176.56;30988 B10176.29;25056 B10176.69;30420 B10176.30;34717 B10176.57;36782 B10176.31;34724 B10176.70;36787 B10176.32;37855 B10176.58;37888 B10176.33;31301 B10176.77;38244 B10176.42;38258 B10176.63;38328 B10176.43;38267 B10176.78;38330 B10176.44;38380 B10176.64;38431 B10176.45;32334 B10176.73;38479 B10176.46;38497 B10176.65;38585 B10176.47;38512 B10176.74;38587 B10176.48;38646 B10176.66;38707 B10176.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08556 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-134371) 67108864, degreeTerms% "08556 1;08557 -1;22667 -1;32043 -1;27526 -1;32180 -1;27551 -1;32193 -1;29690 -1;33143 -1;23528 -1;38141 -1;32213 -1;38168 -1;32222 -1;38178 -1;37022 -1;38218 -1;31301 -1;38244 -1;38258 -1;38328 -1;38267 -1;38330 -1;38380 -1;38431 -1;32334 -1;38479 -1;38497 -1;38585 -1;38512 -1;38587 -1;38646 -1;38707 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08557 B10176.17;22667 B10176.79;32043 B10176.34;27526 B10176.59;32180 B10176.35;27551 B10176.80;32193 B10176.36;29690 B10176.104;33143 B10176.37;23528 B10176.71;38141 B10176.97;32213 B10176.61;38168 B10176.98;32222 B10176.72;38178 B10176.40;37022 B10176.62;38218 B10176.41;31301 B10176.77;38244 B10176.42;38258 B10176.63;38328 B10176.43;38267 B10176.78;38330 B10176.44;38380 B10176.64;38431 B10176.45;32334 B10176.73;38479 B10176.46;38497 B10176.65;38585 B10176.47;38512 B10176.74;38587 B10176.48;38646 B10176.66;38707 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02182 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3633379) 33554432, degreeTerms% "02182 1;02183 -1;08569 -1;09971 -1;10020 -1;11062 -1;12370 -1;12725 -1;12729 -1;13455 -1;12771 -1;13579 -1;13593 -1;14019 -1;12948 -1;13782 -1;13796 -1;14295 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02183 B10176.0;08569 B10176.82;12370 B10176.83;09971 B10176.84;12725 B10176.100;10020 B10176.86;12729 B10176.101;11062 B10176.88;13455 B10176.102;12771 B10176.106;12948 B10176.10;13579 B10176.11;13782 B10176.12;13593 B10176.13;13796 B10176.14;14019 B10176.15;14295 B10176.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02182 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-693803) 8388608, degreeTerms% "02182 1;02192 -1;05327 -1;09971 -1;07555 -1;11062 -1;06565 -1;12725 -1;09022 -1;13455 -1;08769 -1;13579 -1;12073 -1;14019 -1;09279 -1;13782 -1;12193 -1;14295 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02192 B10176.0;05327 B10176.91;06565 B10176.92;07555 B10176.93;09022 B10176.94;08769 B10176.3;09279 B10176.4;12073 B10176.7;12193 B10176.8;09971 B10176.84;12725 B10176.100;11062 B10176.88;13455 B10176.102;13579 B10176.11;13782 B10176.12;14019 B10176.15;14295 B10176.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02182 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3931945) 33554432, degreeTerms% "02182 1;02188 -1;05397 -1;10020 -1;07555 -1;11062 -1;06579 -1;12729 -1;09022 -1;13455 -1;08790 -1;13593 -1;12073 -1;14019 -1;09292 -1;13796 -1;12193 -1;14295 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02188 B10176.0;05397 B10176.103;06579 B10176.96;07555 B10176.93;09022 B10176.94;08790 B10176.5;09292 B10176.6;12073 B10176.7;12193 B10176.8;10020 B10176.86;12729 B10176.101;11062 B10176.88;13455 B10176.102;13593 B10176.13;13796 B10176.14;14019 B10176.15;14295 B10176.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02182 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2303449) 33554432, degreeTerms% "02182 1;02197 -1;04615 -1;12370 -1;06565 -1;12725 -1;06579 -1;12729 -1;09022 -1;13455 -1;06748 -1;12948 -1;09279 -1;13782 -1;09292 -1;13796 -1;12193 -1;14295 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02197 B10176.0;04615 B10176.95;06565 B10176.92;06579 B10176.96;09022 B10176.94;06748 B10176.2;09279 B10176.4;09292 B10176.6;12193 B10176.8;12370 B10176.83;12725 B10176.100;12729 B10176.101;13455 B10176.102;12948 B10176.10;13782 B10176.12;13796 B10176.14;14295 B10176.16"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02182 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1797011) 67108864, degreeTerms% "02182 1;02185 -1;05852 -1;12771 -1;08769 -1;13579 -1;08790 -1;13593 -1;12073 -1;14019 -1;06748 -1;12948 -1;09279 -1;13782 -1;09292 -1;13796 -1;12193 -1;14295 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02185 B10176.0;05852 B10176.107;06748 B10176.2;08769 B10176.3;09279 B10176.4;08790 B10176.5;09292 B10176.6;12073 B10176.7;12193 B10176.8;12771 B10176.106;12948 B10176.10;13579 B10176.11;13782 B10176.12;13593 B10176.13;13796 B10176.14;14019 B10176.15;14295 B10176.16"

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
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08563 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2223601) 67108864, degreeTerms% "08563 1;08569 -1;17771 -1;19510 -1;19513 -1;20937 -1;22684 -1;26724 -1;26726 -1;30754 -1;22888 -1;26986 -1;26990 -1;30987 -1;30422 -1;36783 -1;36789 -1;37889 -1;32048 -1;32187 -1;32198 -1;33149 -1;38142 -1;38174 -1;38179 -1;38219 -1;38243 -1;38329 -1;38331 -1;38432 -1;38480 -1;38586 -1;38588 -1;38708 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08569 B10176.17;17771 B10176.18;19510 B10176.19;19513 B10176.20;20937 B10176.21;22684 B10176.22;26724 B10176.23;26726 B10176.24;30754 B10176.25;22888 B10176.26;26986 B10176.27;26990 B10176.28;30987 B10176.29;30422 B10176.30;36783 B10176.31;36789 B10176.32;37889 B10176.33;32048 B10176.34;32187 B10176.35;32198 B10176.36;33149 B10176.37;38142 B10176.38;38174 B10176.98;38179 B10176.40;38219 B10176.41;38243 B10176.42;38329 B10176.43;38331 B10176.44;38432 B10176.45;38480 B10176.46;38586 B10176.47;38588 B10176.48;38708 B10176.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08563 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-351193) 67108864, degreeTerms% "08563 1;08568 -1;18136 -1;19510 -1;20028 -1;20937 -1;24730 -1;26724 -1;28126 -1;30754 -1;26499 -1;26986 -1;30868 -1;30987 -1;34725 -1;36783 -1;37856 -1;37889 -1;27533 -1;32187 -1;29694 -1;33149 -1;32241 -1;38174 -1;37028 -1;38219 -1;38277 -1;38329 -1;38381 -1;38432 -1;38522 -1;38586 -1;38647 -1;38708 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08568 B10176.17;18136 B10176.51;19510 B10176.19;20028 B10176.52;20937 B10176.21;24730 B10176.53;26724 B10176.23;28126 B10176.54;30754 B10176.25;26499 B10176.55;26986 B10176.27;30868 B10176.56;30987 B10176.29;34725 B10176.57;36783 B10176.31;37856 B10176.58;37889 B10176.33;27533 B10176.59;32187 B10176.35;29694 B10176.60;33149 B10176.37;32241 B10176.61;38174 B10176.98;37028 B10176.62;38219 B10176.41;38277 B10176.63;38329 B10176.43;38381 B10176.64;38432 B10176.45;38522 B10176.65;38586 B10176.47;38647 B10176.66;38708 B10176.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08563 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-226957) 16777216, degreeTerms% "08563 1;08567 -1;18148 -1;19513 -1;20028 -1;20937 -1;24745 -1;26726 -1;28126 -1;30754 -1;26503 -1;26990 -1;30868 -1;30987 -1;34727 -1;36789 -1;37856 -1;37889 -1;27553 -1;32198 -1;29694 -1;33149 -1;32243 -1;38179 -1;37028 -1;38219 -1;38279 -1;38331 -1;38381 -1;38432 -1;38524 -1;38588 -1;38647 -1;38708 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08567 B10176.17;18148 B10176.105;19513 B10176.20;20028 B10176.52;20937 B10176.21;24745 B10176.68;26726 B10176.24;28126 B10176.54;30754 B10176.25;26503 B10176.76;26990 B10176.28;30868 B10176.56;30987 B10176.29;34727 B10176.70;36789 B10176.32;37856 B10176.58;37889 B10176.33;27553 B10176.80;32198 B10176.36;29694 B10176.60;33149 B10176.37;32243 B10176.72;38179 B10176.40;37028 B10176.62;38219 B10176.41;38279 B10176.78;38331 B10176.44;38381 B10176.64;38432 B10176.45;38524 B10176.74;38588 B10176.48;38647 B10176.66;38708 B10176.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08563 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-16291) 67108864, degreeTerms% "08563 1;08566 -1;21648 -1;22684 -1;24730 -1;26724 -1;24745 -1;26726 -1;28126 -1;30754 -1;25058 -1;30422 -1;34725 -1;36783 -1;34727 -1;36789 -1;37856 -1;37889 -1;23538 -1;38142 -1;32241 -1;38174 -1;32243 -1;38179 -1;37028 -1;38219 -1;32351 -1;38480 -1;38522 -1;38586 -1;38524 -1;38588 -1;38647 -1;38708 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08566 B10176.17;21648 B10176.67;22684 B10176.22;24730 B10176.53;26724 B10176.23;24745 B10176.68;26726 B10176.24;28126 B10176.54;30754 B10176.25;25058 B10176.69;30422 B10176.30;34725 B10176.57;36783 B10176.31;34727 B10176.70;36789 B10176.32;37856 B10176.58;37889 B10176.33;23538 B10176.71;38142 B10176.38;32241 B10176.61;38174 B10176.98;32243 B10176.72;38179 B10176.40;37028 B10176.62;38219 B10176.41;32351 B10176.73;38480 B10176.46;38522 B10176.65;38586 B10176.47;38524 B10176.74;38588 B10176.48;38647 B10176.66;38708 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08563 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3305595) 67108864, degreeTerms% "08563 1;08565 -1;21906 -1;22888 -1;26499 -1;26986 -1;26503 -1;26990 -1;30868 -1;30987 -1;25058 -1;30422 -1;34725 -1;36783 -1;34727 -1;36789 -1;37856 -1;37889 -1;31304 -1;38243 -1;38277 -1;38329 -1;38279 -1;38331 -1;38381 -1;38432 -1;32351 -1;38480 -1;38522 -1;38586 -1;38524 -1;38588 -1;38647 -1;38708 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08565 B10176.17;21906 B10176.75;22888 B10176.26;26499 B10176.55;26986 B10176.27;26503 B10176.76;26990 B10176.28;30868 B10176.56;30987 B10176.29;25058 B10176.69;30422 B10176.30;34725 B10176.57;36783 B10176.31;34727 B10176.70;36789 B10176.32;37856 B10176.58;37889 B10176.33;31304 B10176.81;38243 B10176.42;38277 B10176.63;38329 B10176.43;38279 B10176.78;38331 B10176.44;38381 B10176.64;38432 B10176.45;32351 B10176.73;38480 B10176.46;38522 B10176.65;38586 B10176.47;38524 B10176.74;38588 B10176.48;38647 B10176.66;38708 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08563 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (3684885) 67108864, degreeTerms% "08563 1;08564 -1;22673 -1;32048 -1;27533 -1;32187 -1;27553 -1;32198 -1;29694 -1;33149 -1;23538 -1;38142 -1;32241 -1;38174 -1;32243 -1;38179 -1;37028 -1;38219 -1;31304 -1;38243 -1;38277 -1;38329 -1;38279 -1;38331 -1;38381 -1;38432 -1;32351 -1;38480 -1;38522 -1;38586 -1;38524 -1;38588 -1;38647 -1;38708 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08564 B10176.17;22673 B10176.79;32048 B10176.34;27533 B10176.59;32187 B10176.35;27553 B10176.80;32198 B10176.36;29694 B10176.60;33149 B10176.37;23538 B10176.71;38142 B10176.38;32241 B10176.61;38174 B10176.98;32243 B10176.72;38179 B10176.40;37028 B10176.62;38219 B10176.41;31304 B10176.81;38243 B10176.42;38277 B10176.63;38329 B10176.43;38279 B10176.78;38331 B10176.44;38381 B10176.64;38432 B10176.45;32351 B10176.73;38480 B10176.46;38522 B10176.65;38586 B10176.47;38524 B10176.74;38588 B10176.48;38647 B10176.66;38708 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08570 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (142555) 4194304, degreeTerms% "08570 1;08575 -1;17772 -1;19522 -2;20938 -1;22691 -1;26737 -2;30756 -1;22898 -1;26993 -2;30990 -1;30432 -1;36790 -2;37890 -1;32050 -1;32204 -2;33155 -1;38143 -1;38180 -2;38220 -1;38245 -1;38332 -2;38433 -1;38481 -1;38589 -2;38709 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08575 B10176.17;17772 B10176.18;19522 B10176.19;19522 B10176.20;20938 B10176.21;22691 B10176.22;26737 B10176.23;26737 B10176.24;30756 B10176.25;22898 B10176.26;26993 B10176.108;26993 B10176.109;30990 B10176.29;30432 B10176.30;36790 B10176.31;36790 B10176.32;37890 B10176.33;32050 B10176.34;32204 B10176.35;32204 B10176.36;33155 B10176.37;38143 B10176.38;38180 B10176.39;38180 B10176.40;38220 B10176.41;38245 B10176.42;38332 B10176.43;38332 B10176.44;38433 B10176.45;38481 B10176.46;38589 B10176.47;38589 B10176.48;38709 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08570 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3123383) 67108864, degreeTerms% "08570 1;08574 -1;18149 -1;19522 -1;20032 -1;20938 -1;24753 -1;26737 -1;28132 -1;30756 -1;26506 -1;26993 -1;30871 -1;30990 -1;34749 -1;36790 -1;37857 -1;37890 -1;27540 -1;32204 -1;29695 -1;33155 -1;32250 -1;38180 -1;37036 -1;38220 -1;38280 -1;38332 -1;38382 -1;38433 -1;38525 -1;38589 -1;38648 -1;38709 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08574 B10176.50;18149 B10176.51;19522 B10176.19;20032 B10176.52;20938 B10176.21;24753 B10176.53;26737 B10176.23;28132 B10176.54;30756 B10176.25;26506 B10176.55;26993 B10176.108;30871 B10176.56;30990 B10176.29;34749 B10176.57;36790 B10176.31;37857 B10176.58;37890 B10176.33;27540 B10176.59;32204 B10176.35;29695 B10176.60;33155 B10176.37;32250 B10176.61;38180 B10176.39;37036 B10176.62;38220 B10176.41;38280 B10176.110;38332 B10176.43;38382 B10176.64;38433 B10176.45;38525 B10176.111;38589 B10176.47;38648 B10176.66;38709 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10224

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08570 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3123383) 67108864, degreeTerms% "08570 1;08574 -1;18149 -1;19522 -1;20032 -1;20938 -1;24753 -1;26737 -1;28132 -1;30756 -1;26506 -1;26993 -1;30871 -1;30990 -1;34749 -1;36790 -1;37857 -1;37890 -1;27540 -1;32204 -1;29695 -1;33155 -1;32250 -1;38180 -1;37036 -1;38220 -1;38280 -1;38332 -1;38382 -1;38433 -1;38525 -1;38589 -1;38648 -1;38709 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08574 B10176.50;18149 B10176.51;19522 B10176.19;20032 B10176.52;20938 B10176.21;24753 B10176.53;26737 B10176.23;28132 B10176.54;30756 B10176.25;26506 B10176.55;26993 B10176.108;30871 B10176.56;30990 B10176.29;34749 B10176.57;36790 B10176.31;37857 B10176.58;37890 B10176.33;27540 B10176.59;32204 B10176.35;29695 B10176.60;33155 B10176.37;32250 B10176.61;38180 B10176.39;37036 B10176.62;38220 B10176.41;38280 B10176.110;38332 B10176.43;38382 B10176.64;38433 B10176.45;38525 B10176.111;38589 B10176.47;38648 B10176.66;38709 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08570 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (135115) 33554432, degreeTerms% "08570 1;08573 -1;21660 -1;22691 -1;24753 -2;26737 -2;28132 -1;30756 -1;25083 -1;30432 -1;34749 -2;36790 -2;37857 -1;37890 -1;23539 -1;38143 -1;32250 -2;38180 -2;37036 -1;38220 -1;32359 -1;38481 -1;38525 -2;38589 -2;38648 -1;38709 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08573 B10176.17;21660 B10176.67;22691 B10176.22;24753 B10176.53;26737 B10176.23;24753 B10176.68;26737 B10176.24;28132 B10176.54;30756 B10176.25;25083 B10176.69;30432 B10176.30;34749 B10176.57;36790 B10176.31;34749 B10176.70;36790 B10176.32;37857 B10176.58;37890 B10176.33;23539 B10176.71;38143 B10176.38;32250 B10176.61;38180 B10176.39;32250 B10176.72;38180 B10176.40;37036 B10176.62;38220 B10176.41;32359 B10176.73;38481 B10176.46;38525 B10176.111;38589 B10176.47;38525 B10176.112;38589 B10176.48;38648 B10176.66;38709 B10176.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08570 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2746767) 67108864, degreeTerms% "08570 1;08572 -1;21920 -1;22898 -1;26506 -2;26993 -2;30871 -1;30990 -1;25083 -1;30432 -1;34749 -2;36790 -2;37857 -1;37890 -1;31292 -1;38245 -1;38280 -2;38332 -2;38382 -1;38433 -1;32359 -1;38481 -1;38525 -2;38589 -2;38648 -1;38709 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08572 B10176.17;21920 B10176.75;22898 B10176.26;26506 B10176.55;26993 B10176.108;26506 B10176.76;26993 B10176.109;30871 B10176.56;30990 B10176.29;25083 B10176.69;30432 B10176.30;34749 B10176.57;36790 B10176.31;34749 B10176.70;36790 B10176.32;37857 B10176.58;37890 B10176.33;31292 B10176.81;38245 B10176.42;38280 B10176.110;38332 B10176.43;38280 B10176.113;38332 B10176.44;38382 B10176.64;38433 B10176.45;32359 B10176.73;38481 B10176.46;38525 B10176.111;38589 B10176.47;38525 B10176.112;38589 B10176.48;38648 B10176.66;38709 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08570 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (439601) 33554432, degreeTerms% "08570 1;08571 -1;22654 -1;32050 -1;27540 -2;32204 -2;29695 -1;33155 -1;23539 -1;38143 -1;32250 -2;38180 -2;37036 -1;38220 -1;31292 -1;38245 -1;38280 -2;38332 -2;38382 -1;38433 -1;32359 -1;38481 -1;38525 -2;38589 -2;38648 -1;38709 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08571 B10176.17;22654 B10176.79;32050 B10176.34;27540 B10176.59;32204 B10176.35;27540 B10176.80;32204 B10176.36;29695 B10176.60;33155 B10176.37;23539 B10176.71;38143 B10176.38;32250 B10176.61;38180 B10176.39;32250 B10176.72;38180 B10176.40;37036 B10176.62;38220 B10176.41;31292 B10176.81;38245 B10176.42;38280 B10176.110;38332 B10176.43;38280 B10176.113;38332 B10176.44;38382 B10176.64;38433 B10176.45;32359 B10176.73;38481 B10176.46;38525 B10176.111;38589 B10176.47;38525 B10176.112;38589 B10176.48;38648 B10176.66;38709 B10176.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08576 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (509925) 67108864, degreeTerms% "08576 1;08581 -1;17774 -1;19523 -2;20939 -1;22694 -1;26738 -2;30757 -1;22901 -1;26994 -2;30991 -1;30437 -1;36792 -2;37894 -1;32035 -1;32162 -2;33124 -1;38136 -1;38156 -2;38221 -1;38247 -1;38333 -2;38434 -1;38482 -1;38590 -2;38710 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08581 B10176.17;17774 B10176.18;19523 B10176.19;19523 B10176.20;20939 B10176.21;22694 B10176.22;26738 B10176.23;26738 B10176.24;30757 B10176.25;22901 B10176.26;26994 B10176.108;26994 B10176.109;30991 B10176.29;30437 B10176.30;36792 B10176.114;36792 B10176.115;37894 B10176.33;32035 B10176.34;32162 B10176.35;32162 B10176.36;33124 B10176.37;38136 B10176.97;38156 B10176.98;38156 B10176.99;38221 B10176.41;38247 B10176.42;38333 B10176.43;38333 B10176.44;38434 B10176.45;38482 B10176.46;38590 B10176.47;38590 B10176.48;38710 B10176.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08576 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-270537) 67108864, degreeTerms% "08576 1;08580 -1;18124 -1;19523 -1;20017 -1;20939 -1;24726 -1;26738 -1;28106 -1;30757 -1;26508 -1;26994 -1;30872 -1;30991 -1;34745 -1;36792 -1;37858 -1;37894 -1;27514 -1;32162 -1;29680 -1;33124 -1;32251 -1;38156 -1;37014 -1;38221 -1;38281 -1;38333 -1;38383 -1;38434 -1;38526 -1;38590 -1;38649 -1;38710 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08580 B10176.50;18124 B10176.51;19523 B10176.19;20017 B10176.52;20939 B10176.21;24726 B10176.53;26738 B10176.23;28106 B10176.54;30757 B10176.25;26508 B10176.55;26994 B10176.108;30872 B10176.56;30991 B10176.29;34745 B10176.57;36792 B10176.114;37858 B10176.58;37894 B10176.33;27514 B10176.59;32162 B10176.35;29680 B10176.60;33124 B10176.37;32251 B10176.61;38156 B10176.98;37014 B10176.62;38221 B10176.41;38281 B10176.110;38333 B10176.43;38383 B10176.64;38434 B10176.45;38526 B10176.111;38590 B10176.47;38649 B10176.66;38710 B10176.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-270537) 67108864, degreeTerms% "08576 1;08580 -1;18124 -1;19523 -1;20017 -1;20939 -1;24726 -1;26738 -1;28106 -1;30757 -1;26508 -1;26994 -1;30872 -1;30991 -1;34745 -1;36792 -1;37858 -1;37894 -1;27514 -1;32162 -1;29680 -1;33124 -1;32251 -1;38156 -1;37014 -1;38221 -1;38281 -1;38333 -1;38383 -1;38434 -1;38526 -1;38590 -1;38649 -1;38710 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08576 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (40213) 16777216, degreeTerms% "08576 1;08579 -1;21661 -1;22694 -1;24726 -2;26738 -2;28106 -1;30757 -1;25084 -1;30437 -1;34745 -2;36792 -2;37858 -1;37894 -1;23541 -1;38136 -1;32251 -2;38156 -2;37014 -1;38221 -1;32362 -1;38482 -1;38526 -2;38590 -2;38649 -1;38710 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08579 B10176.17;21661 B10176.67;22694 B10176.22;24726 B10176.53;26738 B10176.23;24726 B10176.68;26738 B10176.24;28106 B10176.54;30757 B10176.25;25084 B10176.69;30437 B10176.30;34745 B10176.57;36792 B10176.114;34745 B10176.70;36792 B10176.115;37858 B10176.58;37894 B10176.33;23541 B10176.71;38136 B10176.97;32251 B10176.61;38156 B10176.98;32251 B10176.72;38156 B10176.99;37014 B10176.62;38221 B10176.41;32362 B10176.73;38482 B10176.46;38526 B10176.111;38590 B10176.47;38526 B10176.112;38590 B10176.48;38649 B10176.66;38710 B10176.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08576 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (532375) 33554432, degreeTerms% "08576 1;08578 -1;21922 -1;22901 -1;26508 -2;26994 -2;30872 -1;30991 -1;25084 -1;30437 -1;34745 -2;36792 -2;37858 -1;37894 -1;31298 -1;38247 -1;38281 -2;38333 -2;38383 -1;38434 -1;32362 -1;38482 -1;38526 -2;38590 -2;38649 -1;38710 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08578 B10176.17;21922 B10176.75;22901 B10176.26;26508 B10176.55;26994 B10176.108;26508 B10176.76;26994 B10176.109;30872 B10176.56;30991 B10176.29;25084 B10176.69;30437 B10176.30;34745 B10176.57;36792 B10176.114;34745 B10176.70;36792 B10176.115;37858 B10176.58;37894 B10176.33;31298 B10176.81;38247 B10176.42;38281 B10176.110;38333 B10176.43;38281 B10176.113;38333 B10176.44;38383 B10176.64;38434 B10176.45;32362 B10176.73;38482 B10176.46;38526 B10176.111;38590 B10176.47;38526 B10176.112;38590 B10176.48;38649 B10176.66;38710 B10176.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08576 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (2090731) 67108864, degreeTerms% "08576 1;08577 -1;22658 -1;32035 -1;27514 -2;32162 -2;29680 -1;33124 -1;23541 -1;38136 -1;32251 -2;38156 -2;37014 -1;38221 -1;31298 -1;38247 -1;38281 -2;38333 -2;38383 -1;38434 -1;32362 -1;38482 -1;38526 -2;38590 -2;38649 -1;38710 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08577 B10176.17;22658 B10176.79;32035 B10176.34;27514 B10176.59;32162 B10176.35;27514 B10176.80;32162 B10176.36;29680 B10176.60;33124 B10176.37;23541 B10176.71;38136 B10176.97;32251 B10176.61;38156 B10176.98;32251 B10176.72;38156 B10176.99;37014 B10176.62;38221 B10176.41;31298 B10176.81;38247 B10176.42;38281 B10176.110;38333 B10176.43;38281 B10176.113;38333 B10176.44;38383 B10176.64;38434 B10176.45;32362 B10176.73;38482 B10176.46;38526 B10176.111;38590 B10176.47;38526 B10176.112;38590 B10176.48;38649 B10176.66;38710 B10176.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08582 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1702405) 33554432, degreeTerms% "08582 1;08588 -1;17775 -1;19524 -1;19527 -1;20940 -1;22692 -1;26739 -1;26742 -1;30758 -1;22902 -1;26995 -1;26997 -1;30994 -1;30433 -1;36791 -1;36794 -1;37895 -1;32042 -1;32179 -1;32192 -1;33142 -1;38142 -1;38169 -1;38179 -1;38222 -1;38249 -1;38334 -1;38336 -1;38435 -1;38483 -1;38591 -1;38593 -1;38711 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08588 B10176.17;17775 B10176.18;19524 B10176.19;19527 B10176.20;20940 B10176.21;22692 B10176.22;26739 B10176.23;26742 B10176.24;30758 B10176.25;22902 B10176.26;26995 B10176.27;26997 B10176.109;30994 B10176.29;30433 B10176.30;36791 B10176.31;36794 B10176.32;37895 B10176.33;32042 B10176.34;32179 B10176.35;32192 B10176.36;33142 B10176.37;38142 B10176.97;38169 B10176.98;38179 B10176.99;38222 B10176.41;38249 B10176.42;38334 B10176.43;38336 B10176.44;38435 B10176.45;38483 B10176.46;38591 B10176.47;38593 B10176.48;38711 B10176.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08582 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-210585) 67108864, degreeTerms% "08582 1;08587 -1;18131 -1;19524 -1;20023 -1;20940 -1;24718 -1;26739 -1;28115 -1;30758 -1;26509 -1;26995 -1;30874 -1;30994 -1;34722 -1;36791 -1;37859 -1;37895 -1;27522 -1;32179 -1;29688 -1;33142 -1;32215 -1;38169 -1;37024 -1;38222 -1;38260 -1;38334 -1;38384 -1;38435 -1;38499 -1;38591 -1;38650 -1;38711 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08587 B10176.17;18131 B10176.51;19524 B10176.19;20023 B10176.52;20940 B10176.21;24718 B10176.53;26739 B10176.23;28115 B10176.54;30758 B10176.25;26509 B10176.55;26995 B10176.27;30874 B10176.56;30994 B10176.29;34722 B10176.57;36791 B10176.31;37859 B10176.58;37895 B10176.33;27522 B10176.59;32179 B10176.35;29688 B10176.104;33142 B10176.37;32215 B10176.61;38169 B10176.98;37024 B10176.62;38222 B10176.41;38260 B10176.63;38334 B10176.43;38384 B10176.64;38435 B10176.45;38499 B10176.65;38591 B10176.47;38650 B10176.66;38711 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08582 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (700943) 33554432, degreeTerms% "08582 1;08586 -1;18150 -1;19527 -1;20023 -1;20940 -1;24748 -1;26742 -1;28115 -1;30758 -1;26513 -1;26997 -1;30874 -1;30994 -1;34736 -1;36794 -1;37859 -1;37895 -1;27542 -1;32192 -1;29688 -1;33142 -1;32224 -1;38179 -1;37024 -1;38222 -1;38269 -1;38336 -1;38384 -1;38435 -1;38514 -1;38593 -1;38650 -1;38711 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08586 B10176.17;18150 B10176.105;19527 B10176.20;20023 B10176.52;20940 B10176.21;24748 B10176.68;26742 B10176.24;28115 B10176.54;30758 B10176.25;26513 B10176.76;26997 B10176.109;30874 B10176.56;30994 B10176.29;34736 B10176.70;36794 B10176.32;37859 B10176.58;37895 B10176.33;27542 B10176.80;32192 B10176.36;29688 B10176.104;33142 B10176.37;32224 B10176.72;38179 B10176.99;37024 B10176.62;38222 B10176.41;38269 B10176.78;38336 B10176.44;38384 B10176.64;38435 B10176.45;38514 B10176.74;38593 B10176.48;38650 B10176.66;38711 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08582 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1317835) 67108864, degreeTerms% "08582 1;08585 -1;21652 -1;22692 -1;24718 -1;26739 -1;24748 -1;26742 -1;28115 -1;30758 -1;25068 -1;30433 -1;34722 -1;36791 -1;34736 -1;36794 -1;37859 -1;37895 -1;23529 -1;38142 -1;32215 -1;38169 -1;32224 -1;38179 -1;37024 -1;38222 -1;32336 -1;38483 -1;38499 -1;38591 -1;38514 -1;38593 -1;38650 -1;38711 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08585 B10176.17;21652 B10176.67;22692 B10176.22;24718 B10176.53;26739 B10176.23;24748 B10176.68;26742 B10176.24;28115 B10176.54;30758 B10176.25;25068 B10176.69;30433 B10176.30;34722 B10176.57;36791 B10176.31;34736 B10176.70;36794 B10176.32;37859 B10176.58;37895 B10176.33;23529 B10176.71;38142 B10176.97;32215 B10176.61;38169 B10176.98;32224 B10176.72;38179 B10176.99;37024 B10176.62;38222 B10176.41;32336 B10176.73;38483 B10176.46;38499 B10176.65;38591 B10176.47;38514 B10176.74;38593 B10176.48;38650 B10176.66;38711 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08582 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (665907) 33554432, degreeTerms% "08582 1;08584 -1;21921 -1;22902 -1;26509 -1;26995 -1;26513 -1;26997 -1;30874 -1;30994 -1;25068 -1;30433 -1;34722 -1;36791 -1;34736 -1;36794 -1;37859 -1;37895 -1;31296 -1;38249 -1;38260 -1;38334 -1;38269 -1;38336 -1;38384 -1;38435 -1;32336 -1;38483 -1;38499 -1;38591 -1;38514 -1;38593 -1;38650 -1;38711 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08584 B10176.17;21921 B10176.75;22902 B10176.26;26509 B10176.55;26995 B10176.27;26513 B10176.76;26997 B10176.109;30874 B10176.56;30994 B10176.29;25068 B10176.69;30433 B10176.30;34722 B10176.57;36791 B10176.31;34736 B10176.70;36794 B10176.32;37859 B10176.58;37895 B10176.33;31296 B10176.81;38249 B10176.42;38260 B10176.63;38334 B10176.43;38269 B10176.78;38336 B10176.44;38384 B10176.64;38435 B10176.45;32336 B10176.73;38483 B10176.46;38499 B10176.65;38591 B10176.47;38514 B10176.74;38593 B10176.48;38650 B10176.66;38711 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08582 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (930499) 67108864, degreeTerms% "08582 1;08583 -1;22656 -1;32042 -1;27522 -1;32179 -1;27542 -1;32192 -1;29688 -1;33142 -1;23529 -1;38142 -1;32215 -1;38169 -1;32224 -1;38179 -1;37024 -1;38222 -1;31296 -1;38249 -1;38260 -1;38334 -1;38269 -1;38336 -1;38384 -1;38435 -1;32336 -1;38483 -1;38499 -1;38591 -1;38514 -1;38593 -1;38650 -1;38711 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08583 B10176.17;22656 B10176.79;32042 B10176.34;27522 B10176.59;32179 B10176.35;27542 B10176.80;32192 B10176.36;29688 B10176.104;33142 B10176.37;23529 B10176.71;38142 B10176.97;32215 B10176.61;38169 B10176.98;32224 B10176.72;38179 B10176.99;37024 B10176.62;38222 B10176.41;31296 B10176.81;38249 B10176.42;38260 B10176.63;38334 B10176.43;38269 B10176.78;38336 B10176.44;38384 B10176.64;38435 B10176.45;32336 B10176.73;38483 B10176.46;38499 B10176.65;38591 B10176.47;38514 B10176.74;38593 B10176.48;38650 B10176.66;38711 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10224
end
