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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08832
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P045
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08896

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07479 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (53601) 67108864, degreeTerms% "07479 1;07480 -1;22489 -1;24802 -1;24806 -1;25334 -1;22816 -1;26656 -1;26666 -1;28958 -1;29678 -1;29756 -1;29759 -1;29944 -1;33120 -1;33229 -1;33232 -1;33879 -1;30308 -1;34865 -1;34867 -1;35165 -1;30638 -1;35642 -1;35644 -1;35865 -1;35895 -1;35937 -1;35939 -1;35984 -1;36019 -1;36071 -1;36073 -1;36126 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07480 B08832.217;22489 B08832.218;24802 B08832.168;24806 B08832.219;25334 B08832.169;22816 B08832.197;26656 B08832.170;26666 B08832.198;28958 B08832.171;29678 B08832.230;29756 B08832.172;29759 B08832.212;29944 B08832.173;33120 B08832.199;33229 B08832.174;33232 B08832.200;33879 B08832.175;30308 B08832.220;34865 B08832.184;34867 B08832.221;35165 B08832.185;30638 B08832.205;35642 B08832.186;35644 B08832.206;35865 B08832.187;35895 B08832.215;35937 B08832.188;35939 B08832.216;35984 B08832.189;36019 B08832.207;36071 B08832.190;36073 B08832.208;36126 B08832.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (53601) 67108864, degreeTerms% "07479 1;07480 -1;22489 -1;24802 -1;24806 -1;25334 -1;22816 -1;26656 -1;26666 -1;28958 -1;29678 -1;29756 -1;29759 -1;29944 -1;33120 -1;33229 -1;33232 -1;33879 -1;30308 -1;34865 -1;34867 -1;35165 -1;30638 -1;35642 -1;35644 -1;35865 -1;35895 -1;35937 -1;35939 -1;35984 -1;36019 -1;36071 -1;36073 -1;36126 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01760 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-373499) 33554432, degreeTerms% "01760 1;01771 -1;04379 -1;04470 -1;07889 -1;08150 -1;07874 -1;08142 -1;11270 -1;11619 -1;07886 -1;08148 -1;11277 -1;11626 -1;11269 -1;11618 -1;11842 -1;11913 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01771 B08832.145;04379 B08832.129;04470 B08832.130;07874 B08832.131;08142 B08832.132;07886 B08832.133;08148 B08832.134;11269 B08832.135;11618 B08832.136;07889 B08832.137;08150 B08832.138;11270 B08832.139;11619 B08832.140;11277 B08832.141;11626 B08832.142;11842 B08832.143;11913 B08832.144"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01760 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-12163) 1048576, degreeTerms% "01760 1;01767 -1;04390 -1;04470 -1;07902 -1;08150 -1;07893 -1;08142 -1;11283 -1;11619 -1;07899 -1;08148 -1;11290 -1;11626 -1;11282 -1;11618 -1;11848 -1;11913 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01767 B08832.145;04390 B08832.224;04470 B08832.130;07893 B08832.156;08142 B08832.132;07899 B08832.225;08148 B08832.134;11282 B08832.158;11618 B08832.136;07902 B08832.147;08150 B08832.138;11283 B08832.149;11619 B08832.140;11290 B08832.151;11626 B08832.142;11848 B08832.153;11913 B08832.144"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01760 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-738759) 67108864, degreeTerms% "01760 1;01761 -1;07489 -1;07889 -1;07902 -1;08150 -1;10978 -1;11270 -1;11283 -1;11619 -1;10985 -1;11277 -1;11290 -1;11626 -1;11777 -1;11842 -1;11848 -1;11913 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01761 B08832.145;07489 B08832.146;07889 B08832.137;07902 B08832.147;08150 B08832.138;10978 B08832.148;11270 B08832.139;11283 B08832.149;11619 B08832.140;10985 B08832.150;11277 B08832.141;11290 B08832.151;11626 B08832.142;11777 B08832.152;11842 B08832.143;11848 B08832.153;11913 B08832.144"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01760 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-447277) 67108864, degreeTerms% "01760 1;01764 -1;07480 -1;07874 -1;07893 -1;08142 -1;10978 -1;11270 -1;11283 -1;11619 -1;10977 -1;11269 -1;11282 -1;11618 -1;11777 -1;11842 -1;11848 -1;11913 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01764 B08832.145;07480 B08832.155;07874 B08832.131;07893 B08832.156;08142 B08832.132;10977 B08832.157;11269 B08832.135;11282 B08832.158;11618 B08832.136;10978 B08832.148;11270 B08832.139;11283 B08832.149;11619 B08832.140;11777 B08832.152;11842 B08832.143;11848 B08832.153;11913 B08832.144"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01760 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-706937) 67108864, degreeTerms% "01760 1;01762 -1;07486 -1;07886 -1;07899 -1;08148 -1;10985 -1;11277 -1;11290 -1;11626 -1;10977 -1;11269 -1;11282 -1;11618 -1;11777 -1;11842 -1;11848 -1;11913 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01762 B08832.145;07486 B08832.227;07886 B08832.133;07899 B08832.225;08148 B08832.134;10977 B08832.157;11269 B08832.135;11282 B08832.158;11618 B08832.136;10985 B08832.150;11277 B08832.141;11290 B08832.151;11626 B08832.142;11777 B08832.152;11842 B08832.143;11848 B08832.153;11913 B08832.144"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-400751) 67108864, degreeTerms% "07485 1;07491 -1;17082 -1;17529 -1;19493 -1;20388 -1;20239 -1;20673 -1;23731 -1;23934 -1;24803 -1;25335 -1;26691 -1;28960 -1;29757 -1;29945 -1;33230 -1;33880 -1;24805 -1;25336 -1;26693 -1;28961 -1;29758 -1;29946 -1;33231 -1;33881 -1;34866 -1;35166 -1;35643 -1;35866 -1;35938 -1;35985 -1;36072 -1;36127 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07491 B08832.192;17082 B08832.160;17529 B08832.161;19493 B08832.162;20388 B08832.163;20239 B08832.164;20673 B08832.165;23731 B08832.166;23934 B08832.167;24803 B08832.168;25335 B08832.169;26691 B08832.170;28960 B08832.171;29757 B08832.172;29945 B08832.173;33230 B08832.174;33880 B08832.175;24805 B08832.176;25336 B08832.177;26693 B08832.178;28961 B08832.179;29758 B08832.180;29946 B08832.181;33231 B08832.182;33881 B08832.183;34866 B08832.184;35166 B08832.185;35643 B08832.186;35866 B08832.187;35938 B08832.188;35985 B08832.189;36072 B08832.190;36127 B08832.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-910165) 67108864, degreeTerms% "07485 1;07490 -1;17085 -1;17529 -1;19495 -1;20388 -1;20241 -1;20673 -1;23733 -1;23934 -1;24807 -1;25335 -1;26694 -1;28960 -1;29760 -1;29945 -1;33233 -1;33880 -1;24808 -1;25336 -1;26695 -1;28961 -1;29761 -1;29946 -1;33234 -1;33881 -1;34868 -1;35166 -1;35645 -1;35866 -1;35940 -1;35985 -1;36074 -1;36127 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07490 B08832.192;17085 B08832.228;17529 B08832.161;19495 B08832.194;20388 B08832.163;20241 B08832.210;20673 B08832.165;23733 B08832.196;23934 B08832.167;24807 B08832.219;25335 B08832.169;26694 B08832.198;28960 B08832.171;29760 B08832.212;29945 B08832.173;33233 B08832.200;33880 B08832.175;24808 B08832.229;25336 B08832.177;26695 B08832.202;28961 B08832.179;29761 B08832.214;29946 B08832.181;33234 B08832.204;33881 B08832.183;34868 B08832.221;35166 B08832.185;35645 B08832.206;35866 B08832.187;35940 B08832.216;35985 B08832.189;36074 B08832.208;36127 B08832.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (485799) 67108864, degreeTerms% "07485 1;07489 -1;17762 -1;19493 -1;19495 -1;20388 -1;23629 -1;23731 -1;23733 -1;23934 -1;22833 -1;26691 -1;26694 -1;28960 -1;33121 -1;33230 -1;33233 -1;33880 -1;22840 -1;26693 -1;26695 -1;28961 -1;33122 -1;33231 -1;33234 -1;33881 -1;30654 -1;35643 -1;35645 -1;35866 -1;36020 -1;36072 -1;36074 -1;36127 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07489 B08832.192;17762 B08832.193;19493 B08832.162;19495 B08832.194;20388 B08832.163;23629 B08832.195;23731 B08832.166;23733 B08832.196;23934 B08832.167;22833 B08832.197;26691 B08832.170;26694 B08832.198;28960 B08832.171;33121 B08832.199;33230 B08832.174;33233 B08832.200;33880 B08832.175;22840 B08832.201;26693 B08832.178;26695 B08832.202;28961 B08832.179;33122 B08832.203;33231 B08832.182;33234 B08832.204;33881 B08832.183;30654 B08832.205;35643 B08832.186;35645 B08832.206;35866 B08832.187;36020 B08832.207;36072 B08832.190;36074 B08832.208;36127 B08832.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (179675) 67108864, degreeTerms% "07485 1;07488 -1;20015 -1;20239 -1;20241 -1;20673 -1;23629 -1;23731 -1;23733 -1;23934 -1;29678 -1;29757 -1;29760 -1;29945 -1;33121 -1;33230 -1;33233 -1;33880 -1;29679 -1;29758 -1;29761 -1;29946 -1;33122 -1;33231 -1;33234 -1;33881 -1;35896 -1;35938 -1;35940 -1;35985 -1;36020 -1;36072 -1;36074 -1;36127 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07488 B08832.192;20015 B08832.209;20239 B08832.164;20241 B08832.210;20673 B08832.165;23629 B08832.195;23731 B08832.166;23733 B08832.196;23934 B08832.167;29678 B08832.211;29757 B08832.172;29760 B08832.212;29945 B08832.173;33121 B08832.199;33230 B08832.174;33233 B08832.200;33880 B08832.175;29679 B08832.213;29758 B08832.180;29761 B08832.214;29946 B08832.181;33122 B08832.203;33231 B08832.182;33234 B08832.204;33881 B08832.183;35896 B08832.215;35938 B08832.188;35940 B08832.216;35985 B08832.189;36020 B08832.207;36072 B08832.190;36074 B08832.208;36127 B08832.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (160143) 33554432, degreeTerms% "07485 1;07487 -1;22489 -1;24803 -1;24807 -1;25335 -1;22833 -1;26691 -1;26694 -1;28960 -1;29678 -1;29757 -1;29760 -1;29945 -1;33121 -1;33230 -1;33233 -1;33880 -1;30319 -1;34866 -1;34868 -1;35166 -1;30654 -1;35643 -1;35645 -1;35866 -1;35896 -1;35938 -1;35940 -1;35985 -1;36020 -1;36072 -1;36074 -1;36127 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07487 B08832.192;22489 B08832.232;24803 B08832.168;24807 B08832.219;25335 B08832.169;22833 B08832.197;26691 B08832.170;26694 B08832.198;28960 B08832.171;29678 B08832.211;29757 B08832.172;29760 B08832.212;29945 B08832.173;33121 B08832.199;33230 B08832.174;33233 B08832.200;33880 B08832.175;30319 B08832.220;34866 B08832.184;34868 B08832.221;35166 B08832.185;30654 B08832.205;35643 B08832.186;35645 B08832.206;35866 B08832.187;35896 B08832.215;35938 B08832.188;35940 B08832.216;35985 B08832.189;36020 B08832.207;36072 B08832.190;36074 B08832.208;36127 B08832.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (14613) 8388608, degreeTerms% "07485 1;07486 -1;22497 -1;24805 -1;24808 -1;25336 -1;22840 -1;26693 -1;26695 -1;28961 -1;29679 -1;29758 -1;29761 -1;29946 -1;33122 -1;33231 -1;33234 -1;33881 -1;30319 -1;34866 -1;34868 -1;35166 -1;30654 -1;35643 -1;35645 -1;35866 -1;35896 -1;35938 -1;35940 -1;35985 -1;36020 -1;36072 -1;36074 -1;36127 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07486 B08832.192;22497 B08832.233;24805 B08832.176;24808 B08832.229;25336 B08832.177;22840 B08832.201;26693 B08832.178;26695 B08832.202;28961 B08832.179;29679 B08832.213;29758 B08832.180;29761 B08832.214;29946 B08832.181;33122 B08832.203;33231 B08832.182;33234 B08832.204;33881 B08832.183;30319 B08832.220;34866 B08832.184;34868 B08832.221;35166 B08832.185;30654 B08832.205;35643 B08832.186;35645 B08832.206;35866 B08832.187;35896 B08832.215;35938 B08832.188;35940 B08832.216;35985 B08832.189;36020 B08832.207;36072 B08832.190;36074 B08832.208;36127 B08832.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07492 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-862983) 67108864, degreeTerms% "07492 1;07496 -1;17086 -1;17530 -1;19488 -1;20390 -1;20242 -1;20674 -1;23735 -1;23936 -1;24809 -2;25337 -2;26683 -2;28963 -2;29764 -2;29949 -2;33238 -2;33885 -2;34870 -1;35168 -1;35648 -1;35869 -1;35941 -1;35986 -1;36075 -1;36128 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07496 B08832.159;17086 B08832.160;17530 B08832.161;19488 B08832.162;20390 B08832.163;20242 B08832.164;20674 B08832.165;23735 B08832.166;23936 B08832.167;24809 B08832.168;25337 B08832.169;26683 B08832.170;28963 B08832.171;29764 B08832.172;29949 B08832.173;33238 B08832.174;33885 B08832.175;24809 B08832.176;25337 B08832.177;26683 B08832.178;28963 B08832.179;29764 B08832.180;29949 B08832.181;33238 B08832.182;33885 B08832.183;34870 B08832.184;35168 B08832.185;35648 B08832.186;35869 B08832.187;35941 B08832.188;35986 B08832.189;36075 B08832.190;36128 B08832.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-862983) 67108864, degreeTerms% "07492 1;07496 -1;17086 -1;17530 -1;19488 -1;20390 -1;20242 -1;20674 -1;23735 -1;23936 -1;24809 -2;25337 -2;26683 -2;28963 -2;29764 -2;29949 -2;33238 -2;33885 -2;34870 -1;35168 -1;35648 -1;35869 -1;35941 -1;35986 -1;36075 -1;36128 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07492 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (108081) 33554432, degreeTerms% "07492 1;07495 -1;17759 -1;19488 -2;20390 -1;23630 -1;23735 -2;23936 -1;22828 -2;26683 -4;28963 -2;33126 -2;33238 -4;33885 -2;30647 -1;35648 -2;35869 -1;36021 -1;36075 -2;36128 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07495 B08832.192;17759 B08832.193;19488 B08832.162;19488 B08832.194;20390 B08832.163;23630 B08832.195;23735 B08832.166;23735 B08832.196;23936 B08832.167;22828 B08832.197;26683 B08832.170;26683 B08832.198;28963 B08832.171;33126 B08832.199;33238 B08832.174;33238 B08832.200;33885 B08832.175;22828 B08832.201;26683 B08832.178;26683 B08832.202;28963 B08832.179;33126 B08832.203;33238 B08832.182;33238 B08832.204;33885 B08832.183;30647 B08832.205;35648 B08832.186;35648 B08832.206;35869 B08832.187;36021 B08832.207;36075 B08832.190;36075 B08832.208;36128 B08832.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08912

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07492 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (161413) 16777216, degreeTerms% "07492 1;07494 -1;20016 -1;20242 -2;20674 -1;23630 -1;23735 -2;23936 -1;29681 -2;29764 -4;29949 -2;33126 -2;33238 -4;33885 -2;35897 -1;35941 -2;35986 -1;36021 -1;36075 -2;36128 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07494 B08832.192;20016 B08832.209;20242 B08832.164;20242 B08832.210;20674 B08832.165;23630 B08832.195;23735 B08832.166;23735 B08832.196;23936 B08832.167;29681 B08832.211;29764 B08832.172;29764 B08832.212;29949 B08832.173;33126 B08832.199;33238 B08832.174;33238 B08832.200;33885 B08832.175;29681 B08832.213;29764 B08832.180;29764 B08832.214;29949 B08832.181;33126 B08832.203;33238 B08832.182;33238 B08832.204;33885 B08832.183;35897 B08832.215;35941 B08832.188;35941 B08832.216;35986 B08832.189;36021 B08832.207;36075 B08832.190;36075 B08832.208;36128 B08832.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07492 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-216081) 67108864, degreeTerms% "07492 1;07493 -1;22494 -1;24809 -2;25337 -1;22828 -1;26683 -2;28963 -1;29681 -1;29764 -2;29949 -1;33126 -1;33238 -2;33885 -1;30312 -1;34870 -2;35168 -1;30647 -1;35648 -2;35869 -1;35897 -1;35941 -2;35986 -1;36021 -1;36075 -2;36128 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07493 B08832.217;22494 B08832.218;24809 B08832.168;24809 B08832.219;25337 B08832.169;22828 B08832.197;26683 B08832.170;26683 B08832.198;28963 B08832.171;29681 B08832.211;29764 B08832.172;29764 B08832.212;29949 B08832.173;33126 B08832.199;33238 B08832.174;33238 B08832.200;33885 B08832.175;30312 B08832.220;34870 B08832.184;34870 B08832.221;35168 B08832.185;30647 B08832.205;35648 B08832.186;35648 B08832.206;35869 B08832.187;35897 B08832.215;35941 B08832.188;35941 B08832.216;35986 B08832.189;36021 B08832.207;36075 B08832.190;36075 B08832.208;36128 B08832.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-216081) 67108864, degreeTerms% "07492 1;07493 -1;22494 -1;24809 -2;25337 -1;22828 -1;26683 -2;28963 -1;29681 -1;29764 -2;29949 -1;33126 -1;33238 -2;33885 -1;30312 -1;34870 -2;35168 -1;30647 -1;35648 -2;35869 -1;35897 -1;35941 -2;35986 -1;36021 -1;36075 -2;36128 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01779 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (147327) 67108864, degreeTerms% "01779 1;01788 -1;04397 -1;04476 -1;07914 -1;08160 -1;07983 -2;08199 -2;11343 -2;11683 -2;11396 -1;11733 -1;11861 -1;11925 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01788 B08832.145;04397 B08832.129;04476 B08832.222;07914 B08832.131;08160 B08832.132;07983 B08832.133;08199 B08832.134;11343 B08832.135;11683 B08832.136;07983 B08832.137;08199 B08832.223;11343 B08832.139;11683 B08832.140;11396 B08832.141;11733 B08832.142;11861 B08832.143;11925 B08832.144"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01779 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1260415) 67108864, degreeTerms% "01779 1;01784 -1;04439 -1;04476 -1;08025 -1;08160 -1;08043 -2;08199 -2;11424 -2;11683 -2;11456 -1;11733 -1;11884 -1;11925 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01784 B08832.145;04439 B08832.224;04476 B08832.222;08025 B08832.156;08160 B08832.132;08043 B08832.225;08199 B08832.134;11424 B08832.158;11683 B08832.136;08043 B08832.147;08199 B08832.223;11424 B08832.149;11683 B08832.140;11456 B08832.151;11733 B08832.142;11884 B08832.153;11925 B08832.144"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01779 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-795845) 67108864, degreeTerms% "01779 1;01781 -1;07500 -1;07914 -1;08025 -1;08160 -1;10998 -2;11343 -2;11424 -2;11683 -2;11789 -1;11861 -1;11884 -1;11925 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01781 B08832.145;07500 B08832.155;07914 B08832.131;08025 B08832.156;08160 B08832.132;10998 B08832.157;11343 B08832.135;11424 B08832.158;11683 B08832.136;10998 B08832.148;11343 B08832.139;11424 B08832.149;11683 B08832.140;11789 B08832.152;11861 B08832.143;11884 B08832.153;11925 B08832.144"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01779 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (412677) 67108864, degreeTerms% "01779 1;01780 -1;07530 -1;07983 -1;08043 -1;08199 -1;10998 -1;11343 -1;11424 -1;11683 -1;11048 -1;11396 -1;11456 -1;11733 -1;11789 -1;11861 -1;11884 -1;11925 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01780 B08832.226;07530 B08832.227;07983 B08832.133;08043 B08832.225;08199 B08832.134;10998 B08832.157;11343 B08832.135;11424 B08832.158;11683 B08832.136;11048 B08832.150;11396 B08832.141;11456 B08832.151;11733 B08832.142;11789 B08832.152;11861 B08832.143;11884 B08832.153;11925 B08832.144"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (412677) 67108864, degreeTerms% "01779 1;01780 -1;07530 -1;07983 -1;08043 -1;08199 -1;10998 -1;11343 -1;11424 -1;11683 -1;11048 -1;11396 -1;11456 -1;11733 -1;11789 -1;11861 -1;11884 -1;11925 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07497 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-6373) 67108864, degreeTerms% "07497 1;07502 -1;17087 -1;17531 -1;19466 -1;20391 -1;20244 -1;20675 -1;23737 -1;23937 -1;24811 -2;25339 -2;26652 -2;28965 -2;29775 -2;29961 -2;33250 -2;33898 -2;34878 -1;35177 -1;35649 -1;35870 -1;35942 -1;35987 -1;36076 -1;36129 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07502 B08832.192;17087 B08832.160;17531 B08832.161;19466 B08832.162;20391 B08832.163;20244 B08832.164;20675 B08832.165;23737 B08832.166;23937 B08832.167;24811 B08832.168;25339 B08832.169;26652 B08832.170;28965 B08832.171;29775 B08832.172;29961 B08832.173;33250 B08832.174;33898 B08832.175;24811 B08832.176;25339 B08832.177;26652 B08832.178;28965 B08832.179;29775 B08832.180;29961 B08832.181;33250 B08832.182;33898 B08832.183;34878 B08832.184;35177 B08832.185;35649 B08832.186;35870 B08832.187;35942 B08832.188;35987 B08832.189;36076 B08832.190;36129 B08832.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07497 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1563885) 67108864, degreeTerms% "07497 1;07501 -1;17104 -1;17531 -1;19474 -1;20391 -1;20264 -1;20675 -1;23760 -1;23937 -1;24841 -2;25339 -2;26663 -2;28965 -2;29799 -2;29961 -2;33277 -2;33898 -2;34892 -1;35177 -1;35660 -1;35870 -1;35953 -1;35987 -1;36087 -1;36129 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07501 B08832.192;17104 B08832.228;17531 B08832.161;19474 B08832.194;20391 B08832.163;20264 B08832.210;20675 B08832.165;23760 B08832.196;23937 B08832.167;24841 B08832.219;25339 B08832.169;26663 B08832.198;28965 B08832.171;29799 B08832.212;29961 B08832.173;33277 B08832.200;33898 B08832.175;24841 B08832.229;25339 B08832.177;26663 B08832.202;28965 B08832.179;29799 B08832.214;29961 B08832.181;33277 B08832.204;33898 B08832.183;34892 B08832.221;35177 B08832.185;35660 B08832.206;35870 B08832.187;35953 B08832.216;35987 B08832.189;36087 B08832.208;36129 B08832.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07497 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-469849) 67108864, degreeTerms% "07497 1;07500 -1;17751 -1;19466 -1;19474 -1;20391 -1;23632 -1;23737 -1;23760 -1;23937 -1;22809 -2;26652 -2;26663 -2;28965 -2;33127 -2;33250 -2;33277 -2;33898 -2;30631 -1;35649 -1;35660 -1;35870 -1;36022 -1;36076 -1;36087 -1;36129 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07500 B08832.192;17751 B08832.193;19466 B08832.162;19474 B08832.194;20391 B08832.163;23632 B08832.195;23737 B08832.166;23760 B08832.196;23937 B08832.167;22809 B08832.197;26652 B08832.170;26663 B08832.198;28965 B08832.171;33127 B08832.199;33250 B08832.174;33277 B08832.200;33898 B08832.175;22809 B08832.201;26652 B08832.178;26663 B08832.202;28965 B08832.179;33127 B08832.203;33250 B08832.182;33277 B08832.204;33898 B08832.183;30631 B08832.205;35649 B08832.186;35660 B08832.206;35870 B08832.187;36022 B08832.207;36076 B08832.190;36087 B08832.208;36129 B08832.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07497 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (608165) 67108864, degreeTerms% "07497 1;07499 -1;20018 -1;20244 -1;20264 -1;20675 -1;23632 -1;23737 -1;23760 -1;23937 -1;29682 -2;29775 -2;29799 -2;29961 -2;33127 -2;33250 -2;33277 -2;33898 -2;35898 -1;35942 -1;35953 -1;35987 -1;36022 -1;36076 -1;36087 -1;36129 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07499 B08832.192;20018 B08832.209;20244 B08832.164;20264 B08832.210;20675 B08832.165;23632 B08832.195;23737 B08832.166;23760 B08832.196;23937 B08832.167;29682 B08832.230;29775 B08832.172;29799 B08832.212;29961 B08832.173;33127 B08832.199;33250 B08832.174;33277 B08832.200;33898 B08832.175;29682 B08832.231;29775 B08832.180;29799 B08832.214;29961 B08832.181;33127 B08832.203;33250 B08832.182;33277 B08832.204;33898 B08832.183;35898 B08832.215;35942 B08832.188;35953 B08832.216;35987 B08832.189;36022 B08832.207;36076 B08832.190;36087 B08832.208;36129 B08832.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07497 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-75549) 67108864, degreeTerms% "07497 1;07498 -1;22483 -1;24811 -1;24841 -1;25339 -1;22809 -1;26652 -1;26663 -1;28965 -1;29682 -1;29775 -1;29799 -1;29961 -1;33127 -1;33250 -1;33277 -1;33898 -1;30302 -1;34878 -1;34892 -1;35177 -1;30631 -1;35649 -1;35660 -1;35870 -1;35898 -1;35942 -1;35953 -1;35987 -1;36022 -1;36076 -1;36087 -1;36129 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07498 B08832.217;22483 B08832.218;24811 B08832.168;24841 B08832.219;25339 B08832.169;22809 B08832.197;26652 B08832.170;26663 B08832.198;28965 B08832.171;29682 B08832.230;29775 B08832.172;29799 B08832.212;29961 B08832.173;33127 B08832.199;33250 B08832.174;33277 B08832.200;33898 B08832.175;30302 B08832.220;34878 B08832.184;34892 B08832.221;35177 B08832.185;30631 B08832.205;35649 B08832.186;35660 B08832.206;35870 B08832.187;35898 B08832.215;35942 B08832.188;35953 B08832.216;35987 B08832.189;36022 B08832.207;36076 B08832.190;36087 B08832.208;36129 B08832.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-75549) 67108864, degreeTerms% "07497 1;07498 -1;22483 -1;24811 -1;24841 -1;25339 -1;22809 -1;26652 -1;26663 -1;28965 -1;29682 -1;29775 -1;29799 -1;29961 -1;33127 -1;33250 -1;33277 -1;33898 -1;30302 -1;34878 -1;34892 -1;35177 -1;30631 -1;35649 -1;35660 -1;35870 -1;35898 -1;35942 -1;35953 -1;35987 -1;36022 -1;36076 -1;36087 -1;36129 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01794 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (925199) 67108864, degreeTerms% "01794 1;01804 -1;04403 -1;04481 -1;07927 -1;08172 -1;07925 -1;08170 -1;11349 -1;11689 -1;07989 -1;08204 -1;11356 -1;11696 -1;11354 -1;11694 -1;11866 -1;11930 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01804 B08832.145;04403 B08832.129;04481 B08832.222;07925 B08832.131;08170 B08832.132;07927 B08832.133;08172 B08832.134;11349 B08832.135;11689 B08832.136;07989 B08832.137;08204 B08832.223;11354 B08832.139;11694 B08832.140;11356 B08832.141;11696 B08832.142;11866 B08832.143;11930 B08832.144"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01794 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (87235) 16777216, degreeTerms% "01794 1;01800 -1;04445 -1;04481 -1;08032 -1;08172 -1;08030 -1;08170 -1;11430 -1;11689 -1;08049 -1;08204 -1;11437 -1;11696 -1;11435 -1;11694 -1;11890 -1;11930 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01800 B08832.145;04445 B08832.224;04481 B08832.222;08030 B08832.156;08170 B08832.132;08032 B08832.225;08172 B08832.134;11430 B08832.158;11689 B08832.136;08049 B08832.147;08204 B08832.223;11435 B08832.149;11694 B08832.140;11437 B08832.151;11696 B08832.142;11890 B08832.153;11930 B08832.144"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08928

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01794 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (296711) 33554432, degreeTerms% "01794 1;01796 -1;07507 -1;07927 -1;08032 -1;08172 -1;11004 -1;11349 -1;11430 -1;11689 -1;11011 -1;11356 -1;11437 -1;11696 -1;11795 -1;11866 -1;11890 -1;11930 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01796 B08832.145;07507 B08832.227;07927 B08832.133;08032 B08832.225;08172 B08832.134;11004 B08832.157;11349 B08832.135;11430 B08832.158;11689 B08832.136;11011 B08832.150;11356 B08832.141;11437 B08832.151;11696 B08832.142;11795 B08832.152;11866 B08832.143;11890 B08832.153;11930 B08832.144"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01794 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1266651) 67108864, degreeTerms% "01794 1;01797 -1;07505 -1;07925 -1;08030 -1;08170 -1;11004 -1;11349 -1;11430 -1;11689 -1;11009 -1;11354 -1;11435 -1;11694 -1;11795 -1;11866 -1;11890 -1;11930 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01797 B08832.145;07505 B08832.155;07925 B08832.131;08030 B08832.156;08170 B08832.132;11004 B08832.157;11349 B08832.135;11430 B08832.158;11689 B08832.136;11009 B08832.148;11354 B08832.139;11435 B08832.149;11694 B08832.140;11795 B08832.152;11866 B08832.143;11890 B08832.153;11930 B08832.144"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01794 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-137623) 16777216, degreeTerms% "01794 1;01795 -1;07536 -1;07989 -1;08049 -1;08204 -1;11011 -1;11356 -1;11437 -1;11696 -1;11009 -1;11354 -1;11435 -1;11694 -1;11795 -1;11866 -1;11890 -1;11930 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01795 B08832.145;07536 B08832.146;07989 B08832.137;08049 B08832.147;08204 B08832.223;11009 B08832.148;11354 B08832.139;11435 B08832.149;11694 B08832.140;11011 B08832.150;11356 B08832.141;11437 B08832.151;11696 B08832.142;11795 B08832.152;11866 B08832.143;11890 B08832.153;11930 B08832.144"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1167435) 67108864, degreeTerms% "07503 1;07509 -1;17088 -1;17532 -1;19471 -1;20393 -1;20246 -1;20677 -1;23739 -1;23939 -1;24812 -1;25340 -1;26657 -1;28967 -1;29776 -1;29962 -1;33251 -1;33899 -1;24814 -1;25341 -1;26659 -1;28968 -1;29777 -1;29963 -1;33252 -1;33900 -1;34879 -1;35178 -1;35650 -1;35871 -1;35943 -1;35988 -1;36077 -1;36130 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07509 B08832.192;17088 B08832.160;17532 B08832.161;19471 B08832.162;20393 B08832.163;20246 B08832.164;20677 B08832.165;23739 B08832.166;23939 B08832.167;24812 B08832.168;25340 B08832.169;26657 B08832.170;28967 B08832.171;29776 B08832.172;29962 B08832.173;33251 B08832.174;33899 B08832.175;24814 B08832.176;25341 B08832.177;26659 B08832.178;28968 B08832.179;29777 B08832.180;29963 B08832.181;33252 B08832.182;33900 B08832.183;34879 B08832.184;35178 B08832.185;35650 B08832.186;35871 B08832.187;35943 B08832.188;35988 B08832.189;36077 B08832.190;36130 B08832.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2695215) 67108864, degreeTerms% "07503 1;07508 -1;17105 -1;17532 -1;19480 -1;20393 -1;20265 -1;20677 -1;23761 -1;23939 -1;24842 -1;25340 -1;26670 -1;28967 -1;29800 -1;29962 -1;33278 -1;33899 -1;24843 -1;25341 -1;26671 -1;28968 -1;29801 -1;29963 -1;33279 -1;33900 -1;34893 -1;35178 -1;35661 -1;35871 -1;35954 -1;35988 -1;36088 -1;36130 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07508 B08832.192;17105 B08832.228;17532 B08832.161;19480 B08832.194;20393 B08832.163;20265 B08832.210;20677 B08832.165;23761 B08832.196;23939 B08832.167;24842 B08832.219;25340 B08832.169;26670 B08832.198;28967 B08832.171;29800 B08832.212;29962 B08832.173;33278 B08832.200;33899 B08832.175;24843 B08832.229;25341 B08832.177;26671 B08832.202;28968 B08832.179;29801 B08832.214;29963 B08832.181;33279 B08832.204;33900 B08832.183;34893 B08832.221;35178 B08832.185;35661 B08832.206;35871 B08832.187;35954 B08832.216;35988 B08832.189;36088 B08832.208;36130 B08832.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-43733) 1048576, degreeTerms% "07503 1;07507 -1;17755 -1;19471 -1;19480 -1;20393 -1;23633 -1;23739 -1;23761 -1;23939 -1;22813 -1;26657 -1;26670 -1;28967 -1;33128 -1;33251 -1;33278 -1;33899 -1;22817 -1;26659 -1;26671 -1;28968 -1;33129 -1;33252 -1;33279 -1;33900 -1;30635 -1;35650 -1;35661 -1;35871 -1;36023 -1;36077 -1;36088 -1;36130 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07507 B08832.192;17755 B08832.193;19471 B08832.162;19480 B08832.194;20393 B08832.163;23633 B08832.195;23739 B08832.166;23761 B08832.196;23939 B08832.167;22813 B08832.197;26657 B08832.170;26670 B08832.198;28967 B08832.171;33128 B08832.199;33251 B08832.174;33278 B08832.200;33899 B08832.175;22817 B08832.201;26659 B08832.178;26671 B08832.202;28968 B08832.179;33129 B08832.203;33252 B08832.182;33279 B08832.204;33900 B08832.183;30635 B08832.205;35650 B08832.186;35661 B08832.206;35871 B08832.187;36023 B08832.207;36077 B08832.190;36088 B08832.208;36130 B08832.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4051) 1048576, degreeTerms% "07503 1;07506 -1;20019 -1;20246 -1;20265 -1;20677 -1;23633 -1;23739 -1;23761 -1;23939 -1;29683 -1;29776 -1;29800 -1;29962 -1;33128 -1;33251 -1;33278 -1;33899 -1;29684 -1;29777 -1;29801 -1;29963 -1;33129 -1;33252 -1;33279 -1;33900 -1;35899 -1;35943 -1;35954 -1;35988 -1;36023 -1;36077 -1;36088 -1;36130 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07506 B08832.192;20019 B08832.209;20246 B08832.164;20265 B08832.210;20677 B08832.165;23633 B08832.195;23739 B08832.166;23761 B08832.196;23939 B08832.167;29683 B08832.211;29776 B08832.172;29800 B08832.212;29962 B08832.173;33128 B08832.199;33251 B08832.174;33278 B08832.200;33899 B08832.175;29684 B08832.231;29777 B08832.180;29801 B08832.214;29963 B08832.181;33129 B08832.203;33252 B08832.182;33279 B08832.204;33900 B08832.183;35899 B08832.215;35943 B08832.188;35954 B08832.216;35988 B08832.189;36023 B08832.207;36077 B08832.190;36088 B08832.208;36130 B08832.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-915377) 67108864, degreeTerms% "07503 1;07505 -1;22486 -1;24812 -1;24842 -1;25340 -1;22813 -1;26657 -1;26670 -1;28967 -1;29683 -1;29776 -1;29800 -1;29962 -1;33128 -1;33251 -1;33278 -1;33899 -1;30305 -1;34879 -1;34893 -1;35178 -1;30635 -1;35650 -1;35661 -1;35871 -1;35899 -1;35943 -1;35954 -1;35988 -1;36023 -1;36077 -1;36088 -1;36130 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07505 B08832.192;22486 B08832.218;24812 B08832.168;24842 B08832.219;25340 B08832.169;22813 B08832.197;26657 B08832.170;26670 B08832.198;28967 B08832.171;29683 B08832.211;29776 B08832.172;29800 B08832.212;29962 B08832.173;33128 B08832.199;33251 B08832.174;33278 B08832.200;33899 B08832.175;30305 B08832.220;34879 B08832.184;34893 B08832.221;35178 B08832.185;30635 B08832.205;35650 B08832.186;35661 B08832.206;35871 B08832.187;35899 B08832.215;35943 B08832.188;35954 B08832.216;35988 B08832.189;36023 B08832.207;36077 B08832.190;36088 B08832.208;36130 B08832.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-81471) 2097152, degreeTerms% "07503 1;07504 -1;22490 -1;24814 -1;24843 -1;25341 -1;22817 -1;26659 -1;26671 -1;28968 -1;29684 -1;29777 -1;29801 -1;29963 -1;33129 -1;33252 -1;33279 -1;33900 -1;30305 -1;34879 -1;34893 -1;35178 -1;30635 -1;35650 -1;35661 -1;35871 -1;35899 -1;35943 -1;35954 -1;35988 -1;36023 -1;36077 -1;36088 -1;36130 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07504 B08832.192;22490 B08832.233;24814 B08832.176;24843 B08832.229;25341 B08832.177;22817 B08832.201;26659 B08832.178;26671 B08832.202;28968 B08832.179;29684 B08832.231;29777 B08832.180;29801 B08832.214;29963 B08832.181;33129 B08832.203;33252 B08832.182;33279 B08832.204;33900 B08832.183;30305 B08832.220;34879 B08832.184;34893 B08832.221;35178 B08832.185;30635 B08832.205;35650 B08832.186;35661 B08832.206;35871 B08832.187;35899 B08832.215;35943 B08832.188;35954 B08832.216;35988 B08832.189;36023 B08832.207;36077 B08832.190;36088 B08832.208;36130 B08832.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01811 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-551485) 33554432, degreeTerms% "01811 1;01816 -1;04415 -1;04486 -1;07933 -1;08178 -1;08003 -2;08210 -2;11363 -2;11703 -2;11409 -1;11739 -1;11871 -1;11935 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01816 B08832.128;04415 B08832.129;04486 B08832.222;07933 B08832.131;08178 B08832.132;08003 B08832.133;08210 B08832.134;11363 B08832.135;11703 B08832.136;08003 B08832.137;08210 B08832.223;11363 B08832.139;11703 B08832.140;11409 B08832.141;11739 B08832.142;11871 B08832.143;11935 B08832.144"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-551485) 33554432, degreeTerms% "01811 1;01816 -1;04415 -1;04486 -1;07933 -1;08178 -1;08003 -2;08210 -2;11363 -2;11703 -2;11409 -1;11739 -1;11871 -1;11935 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01811 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-79187) 67108864, degreeTerms% "01811 1;01813 -1;07513 -1;07933 -2;08178 -1;11018 -2;11363 -4;11703 -2;11801 -1;11871 -2;11935 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01813 B08832.145;07513 B08832.155;07933 B08832.131;07933 B08832.156;08178 B08832.132;11018 B08832.157;11363 B08832.135;11363 B08832.158;11703 B08832.136;11018 B08832.148;11363 B08832.139;11363 B08832.149;11703 B08832.140;11801 B08832.152;11871 B08832.143;11871 B08832.153;11935 B08832.144"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01811 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2010073) 67108864, degreeTerms% "01811 1;01812 -1;07543 -1;08003 -2;08210 -1;11018 -1;11363 -2;11703 -1;11054 -1;11409 -2;11739 -1;11801 -1;11871 -2;11935 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01812 B08832.226;07543 B08832.227;08003 B08832.133;08003 B08832.225;08210 B08832.134;11018 B08832.157;11363 B08832.135;11363 B08832.158;11703 B08832.136;11054 B08832.150;11409 B08832.141;11409 B08832.151;11739 B08832.142;11801 B08832.152;11871 B08832.143;11871 B08832.153;11935 B08832.144"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2010073) 67108864, degreeTerms% "01811 1;01812 -1;07543 -1;08003 -2;08210 -1;11018 -1;11363 -2;11703 -1;11054 -1;11409 -2;11739 -1;11801 -1;11871 -2;11935 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07510 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-131807) 67108864, degreeTerms% "07510 1;07514 -1;17090 -1;17533 -1;19467 -1;20394 -1;20247 -1;20678 -1;23740 -1;23940 -1;24815 -2;25342 -2;26653 -2;28969 -2;29778 -2;29964 -2;33253 -2;33901 -2;34880 -1;35179 -1;35651 -1;35872 -1;35944 -1;35989 -1;36078 -1;36131 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07514 B08832.159;17090 B08832.160;17533 B08832.161;19467 B08832.162;20394 B08832.163;20247 B08832.164;20678 B08832.165;23740 B08832.166;23940 B08832.167;24815 B08832.168;25342 B08832.169;26653 B08832.170;28969 B08832.171;29778 B08832.172;29964 B08832.173;33253 B08832.174;33901 B08832.175;24815 B08832.176;25342 B08832.177;26653 B08832.178;28969 B08832.179;29778 B08832.180;29964 B08832.181;33253 B08832.182;33901 B08832.183;34880 B08832.184;35179 B08832.185;35651 B08832.186;35872 B08832.187;35944 B08832.188;35989 B08832.189;36078 B08832.190;36131 B08832.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-131807) 67108864, degreeTerms% "07510 1;07514 -1;17090 -1;17533 -1;19467 -1;20394 -1;20247 -1;20678 -1;23740 -1;23940 -1;24815 -2;25342 -2;26653 -2;28969 -2;29778 -2;29964 -2;33253 -2;33901 -2;34880 -1;35179 -1;35651 -1;35872 -1;35944 -1;35989 -1;36078 -1;36131 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07510 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (353795) 67108864, degreeTerms% "07510 1;07513 -1;17752 -1;19467 -2;20394 -1;23634 -1;23740 -2;23940 -1;22810 -2;26653 -4;28969 -2;33130 -2;33253 -4;33901 -2;30632 -1;35651 -2;35872 -1;36024 -1;36078 -2;36131 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07513 B08832.192;17752 B08832.193;19467 B08832.162;19467 B08832.194;20394 B08832.163;23634 B08832.195;23740 B08832.166;23740 B08832.196;23940 B08832.167;22810 B08832.197;26653 B08832.170;26653 B08832.198;28969 B08832.171;33130 B08832.199;33253 B08832.174;33253 B08832.200;33901 B08832.175;22810 B08832.201;26653 B08832.178;26653 B08832.202;28969 B08832.179;33130 B08832.203;33253 B08832.182;33253 B08832.204;33901 B08832.183;30632 B08832.205;35651 B08832.186;35651 B08832.206;35872 B08832.187;36024 B08832.207;36078 B08832.190;36078 B08832.208;36131 B08832.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07510 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1875205) 67108864, degreeTerms% "07510 1;07512 -1;20020 -1;20247 -2;20678 -1;23634 -1;23740 -2;23940 -1;29685 -2;29778 -4;29964 -2;33130 -2;33253 -4;33901 -2;35900 -1;35944 -2;35989 -1;36024 -1;36078 -2;36131 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07512 B08832.192;20020 B08832.209;20247 B08832.164;20247 B08832.210;20678 B08832.165;23634 B08832.195;23740 B08832.166;23740 B08832.196;23940 B08832.167;29685 B08832.230;29778 B08832.172;29778 B08832.212;29964 B08832.173;33130 B08832.199;33253 B08832.174;33253 B08832.200;33901 B08832.175;29685 B08832.231;29778 B08832.180;29778 B08832.214;29964 B08832.181;33130 B08832.203;33253 B08832.182;33253 B08832.204;33901 B08832.183;35900 B08832.215;35944 B08832.188;35944 B08832.216;35989 B08832.189;36024 B08832.207;36078 B08832.190;36078 B08832.208;36131 B08832.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07510 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-423731) 16777216, degreeTerms% "07510 1;07511 -1;22484 -1;24815 -2;25342 -1;22810 -1;26653 -2;28969 -1;29685 -1;29778 -2;29964 -1;33130 -1;33253 -2;33901 -1;30303 -1;34880 -2;35179 -1;30632 -1;35651 -2;35872 -1;35900 -1;35944 -2;35989 -1;36024 -1;36078 -2;36131 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07511 B08832.217;22484 B08832.218;24815 B08832.168;24815 B08832.219;25342 B08832.169;22810 B08832.197;26653 B08832.170;26653 B08832.198;28969 B08832.171;29685 B08832.230;29778 B08832.172;29778 B08832.212;29964 B08832.173;33130 B08832.199;33253 B08832.174;33253 B08832.200;33901 B08832.175;30303 B08832.220;34880 B08832.184;34880 B08832.221;35179 B08832.185;30632 B08832.205;35651 B08832.186;35651 B08832.206;35872 B08832.187;35900 B08832.215;35944 B08832.188;35944 B08832.216;35989 B08832.189;36024 B08832.207;36078 B08832.190;36078 B08832.208;36131 B08832.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-423731) 16777216, degreeTerms% "07510 1;07511 -1;22484 -1;24815 -2;25342 -1;22810 -1;26653 -2;28969 -1;29685 -1;29778 -2;29964 -1;33130 -1;33253 -2;33901 -1;30303 -1;34880 -2;35179 -1;30632 -1;35651 -2;35872 -1;35900 -1;35944 -2;35989 -1;36024 -1;36078 -2;36131 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01822 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4497149) 67108864, degreeTerms% "01822 1;01828 -1;04422 -1;04490 -1;07940 -1;08188 -1;07996 -1;08186 -1;11370 -1;11708 -1;08010 -1;08214 -1;11377 -1;11714 -1;11402 -1;11712 -1;11878 -1;11940 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01828 B08832.145;04422 B08832.234;04490 B08832.222;07996 B08832.156;08186 B08832.132;07940 B08832.225;08188 B08832.235;11370 B08832.236;11708 B08832.136;08010 B08832.237;08214 B08832.223;11402 B08832.149;11712 B08832.140;11377 B08832.151;11714 B08832.238;11878 B08832.239;11940 B08832.144"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01822 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-803139) 33554432, degreeTerms% "01822 1;01829 -1;04421 -1;04490 -1;07998 -1;08188 -1;07938 -1;08186 -1;11369 -1;11708 -1;08009 -1;08214 -1;11404 -1;11714 -1;11375 -1;11712 -1;11877 -1;11940 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01829 B08832.240;04421 B08832.129;04490 B08832.222;07938 B08832.131;08186 B08832.132;07998 B08832.133;08188 B08832.235;11369 B08832.135;11708 B08832.136;08009 B08832.137;08214 B08832.223;11375 B08832.139;11712 B08832.140;11404 B08832.141;11714 B08832.238;11877 B08832.143;11940 B08832.144"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01822 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-665473) 16777216, degreeTerms% "01822 1;01824 -1;07519 -1;07940 -1;07998 -1;08188 -1;11023 -1;11370 -1;11369 -1;11708 -1;11029 -1;11377 -1;11404 -1;11714 -1;11806 -1;11878 -1;11877 -1;11940 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01824 B08832.145;07519 B08832.241;07998 B08832.133;07940 B08832.225;08188 B08832.235;11023 B08832.157;11369 B08832.135;11370 B08832.236;11708 B08832.136;11029 B08832.242;11404 B08832.141;11377 B08832.151;11714 B08832.238;11806 B08832.152;11877 B08832.143;11878 B08832.239;11940 B08832.144"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01822 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2815035) 67108864, degreeTerms% "01822 1;01825 -1;07517 -1;07996 -1;07938 -1;08186 -1;11023 -1;11370 -1;11369 -1;11708 -1;11027 -1;11402 -1;11375 -1;11712 -1;11806 -1;11878 -1;11877 -1;11940 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01825 B08832.145;07517 B08832.155;07938 B08832.131;07996 B08832.156;08186 B08832.132;11023 B08832.157;11369 B08832.135;11370 B08832.236;11708 B08832.136;11027 B08832.148;11375 B08832.139;11402 B08832.149;11712 B08832.140;11806 B08832.152;11877 B08832.143;11878 B08832.239;11940 B08832.144"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01822 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-752129) 16777216, degreeTerms% "01822 1;01823 -1;07548 -1;08010 -1;08009 -1;08214 -1;11029 -1;11377 -1;11404 -1;11714 -1;11027 -1;11402 -1;11375 -1;11712 -1;11806 -1;11878 -1;11877 -1;11940 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01823 B08832.145;07548 B08832.146;08009 B08832.137;08010 B08832.237;08214 B08832.223;11027 B08832.148;11375 B08832.139;11402 B08832.149;11712 B08832.140;11029 B08832.242;11404 B08832.141;11377 B08832.151;11714 B08832.238;11806 B08832.152;11877 B08832.143;11878 B08832.239;11940 B08832.144"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-723405) 16777216, degreeTerms% "07515 1;07521 -1;17091 -1;17534 -1;19473 -1;20396 -1;20248 -1;20680 -1;23741 -1;23942 -1;24816 -1;25343 -1;26660 -1;28971 -1;29779 -1;29965 -1;33254 -1;33902 -1;24817 -1;25344 -1;26661 -1;28972 -1;29780 -1;29966 -1;33255 -1;33903 -1;34881 -1;35180 -1;35652 -1;35873 -1;35945 -1;35990 -1;36079 -1;36132 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07521 B08832.192;17091 B08832.160;17534 B08832.161;19473 B08832.162;20396 B08832.163;20248 B08832.164;20680 B08832.165;23741 B08832.166;23942 B08832.167;24816 B08832.168;25343 B08832.169;26660 B08832.170;28971 B08832.171;29779 B08832.172;29965 B08832.173;33254 B08832.174;33902 B08832.175;24817 B08832.176;25344 B08832.177;26661 B08832.178;28972 B08832.179;29780 B08832.180;29966 B08832.181;33255 B08832.182;33903 B08832.183;34881 B08832.184;35180 B08832.185;35652 B08832.186;35873 B08832.187;35945 B08832.188;35990 B08832.189;36079 B08832.190;36132 B08832.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1025255) 16777216, degreeTerms% "07515 1;07520 -1;17096 -1;17534 -1;19478 -1;20396 -1;20259 -1;20680 -1;23754 -1;23942 -1;24823 -1;25343 -1;26667 -1;28971 -1;29786 -1;29965 -1;33262 -1;33902 -1;24836 -1;25344 -1;26669 -1;28972 -1;29793 -1;29966 -1;33270 -1;33903 -1;34886 -1;35180 -1;35656 -1;35873 -1;35949 -1;35990 -1;36083 -1;36132 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07520 B08832.192;17096 B08832.228;17534 B08832.161;19478 B08832.194;20396 B08832.163;20259 B08832.210;20680 B08832.165;23754 B08832.196;23942 B08832.167;24823 B08832.219;25343 B08832.169;26667 B08832.198;28971 B08832.171;29786 B08832.212;29965 B08832.173;33262 B08832.200;33902 B08832.175;24836 B08832.229;25344 B08832.177;26669 B08832.202;28972 B08832.179;29793 B08832.214;29966 B08832.181;33270 B08832.204;33903 B08832.183;34886 B08832.221;35180 B08832.185;35656 B08832.206;35873 B08832.187;35949 B08832.216;35990 B08832.189;36083 B08832.208;36132 B08832.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (570485) 67108864, degreeTerms% "07515 1;07519 -1;17756 -1;19473 -1;19478 -1;20396 -1;23635 -1;23741 -1;23754 -1;23942 -1;22814 -1;26660 -1;26667 -1;28971 -1;33131 -1;33254 -1;33262 -1;33902 -1;22818 -1;26661 -1;26669 -1;28972 -1;33132 -1;33255 -1;33270 -1;33903 -1;30636 -1;35652 -1;35656 -1;35873 -1;36025 -1;36079 -1;36083 -1;36132 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07519 B08832.192;17756 B08832.193;19473 B08832.162;19478 B08832.194;20396 B08832.163;23635 B08832.195;23741 B08832.166;23754 B08832.196;23942 B08832.167;22814 B08832.197;26660 B08832.170;26667 B08832.198;28971 B08832.171;33131 B08832.199;33254 B08832.174;33262 B08832.200;33902 B08832.175;22818 B08832.201;26661 B08832.178;26669 B08832.202;28972 B08832.179;33132 B08832.203;33255 B08832.182;33270 B08832.204;33903 B08832.183;30636 B08832.205;35652 B08832.186;35656 B08832.206;35873 B08832.187;36025 B08832.207;36079 B08832.190;36083 B08832.208;36132 B08832.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-5182017) 67108864, degreeTerms% "07515 1;07518 -1;20021 -1;20248 -1;20259 -1;20680 -1;23635 -1;23741 -1;23754 -1;23942 -1;29686 -1;29779 -1;29786 -1;29965 -1;33131 -1;33254 -1;33262 -1;33902 -1;29687 -1;29780 -1;29793 -1;29966 -1;33132 -1;33255 -1;33270 -1;33903 -1;35901 -1;35945 -1;35949 -1;35990 -1;36025 -1;36079 -1;36083 -1;36132 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07518 B08832.192;20021 B08832.209;20248 B08832.164;20259 B08832.210;20680 B08832.165;23635 B08832.195;23741 B08832.166;23754 B08832.196;23942 B08832.167;29686 B08832.230;29779 B08832.172;29786 B08832.212;29965 B08832.173;33131 B08832.199;33254 B08832.174;33262 B08832.200;33902 B08832.175;29687 B08832.231;29780 B08832.180;29793 B08832.214;29966 B08832.181;33132 B08832.203;33255 B08832.182;33270 B08832.204;33903 B08832.183;35901 B08832.215;35945 B08832.188;35949 B08832.216;35990 B08832.189;36025 B08832.207;36079 B08832.190;36083 B08832.208;36132 B08832.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1401937) 67108864, degreeTerms% "07515 1;07517 -1;22487 -1;24816 -1;24823 -1;25343 -1;22814 -1;26660 -1;26667 -1;28971 -1;29686 -1;29779 -1;29786 -1;29965 -1;33131 -1;33254 -1;33262 -1;33902 -1;30306 -1;34881 -1;34886 -1;35180 -1;30636 -1;35652 -1;35656 -1;35873 -1;35901 -1;35945 -1;35949 -1;35990 -1;36025 -1;36079 -1;36083 -1;36132 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07517 B08832.192;22487 B08832.218;24816 B08832.168;24823 B08832.219;25343 B08832.169;22814 B08832.197;26660 B08832.170;26667 B08832.198;28971 B08832.171;29686 B08832.230;29779 B08832.172;29786 B08832.212;29965 B08832.173;33131 B08832.199;33254 B08832.174;33262 B08832.200;33902 B08832.175;30306 B08832.220;34881 B08832.184;34886 B08832.221;35180 B08832.185;30636 B08832.205;35652 B08832.186;35656 B08832.206;35873 B08832.187;35901 B08832.215;35945 B08832.188;35949 B08832.216;35990 B08832.189;36025 B08832.207;36079 B08832.190;36083 B08832.208;36132 B08832.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1855859) 67108864, degreeTerms% "07515 1;07516 -1;22491 -1;24817 -1;24836 -1;25344 -1;22818 -1;26661 -1;26669 -1;28972 -1;29687 -1;29780 -1;29793 -1;29966 -1;33132 -1;33255 -1;33270 -1;33903 -1;30306 -1;34881 -1;34886 -1;35180 -1;30636 -1;35652 -1;35656 -1;35873 -1;35901 -1;35945 -1;35949 -1;35990 -1;36025 -1;36079 -1;36083 -1;36132 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07516 B08832.192;22491 B08832.233;24817 B08832.176;24836 B08832.229;25344 B08832.177;22818 B08832.201;26661 B08832.178;26669 B08832.202;28972 B08832.179;29687 B08832.231;29780 B08832.180;29793 B08832.214;29966 B08832.181;33132 B08832.203;33255 B08832.182;33270 B08832.204;33903 B08832.183;30306 B08832.220;34881 B08832.184;34886 B08832.221;35180 B08832.185;30636 B08832.205;35652 B08832.186;35656 B08832.206;35873 B08832.187;35901 B08832.215;35945 B08832.188;35949 B08832.216;35990 B08832.189;36025 B08832.207;36079 B08832.190;36083 B08832.208;36132 B08832.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07522 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-795301) 33554432, degreeTerms% "07522 1;07527 -1;17092 -1;17535 -1;19469 -1;20398 -1;20249 -1;20681 -1;23743 -1;23944 -1;24818 -2;25345 -2;26655 -2;28974 -2;29783 -2;29969 -2;33259 -2;33907 -2;34883 -1;35182 -1;35653 -1;35874 -1;35946 -1;35991 -1;36080 -1;36133 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07527 B08832.192;17092 B08832.160;17535 B08832.161;19469 B08832.162;20398 B08832.163;20249 B08832.164;20681 B08832.165;23743 B08832.166;23944 B08832.167;24818 B08832.168;25345 B08832.169;26655 B08832.170;28974 B08832.171;29783 B08832.172;29969 B08832.173;33259 B08832.174;33907 B08832.175;24818 B08832.176;25345 B08832.177;26655 B08832.178;28974 B08832.179;29783 B08832.180;29969 B08832.181;33259 B08832.182;33907 B08832.183;34883 B08832.184;35182 B08832.185;35653 B08832.186;35874 B08832.187;35946 B08832.188;35991 B08832.189;36080 B08832.190;36133 B08832.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08944
end
