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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import ENReplay.Keys.P033
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07522 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-745377) 16777216, degreeTerms% "07522 1;07526 -1;17106 -1;17535 -1;19476 -1;20398 -1;20266 -1;20681 -1;23763 -1;23944 -1;24844 -2;25345 -2;26665 -2;28974 -2;29804 -2;29969 -2;33283 -2;33907 -2;34895 -1;35182 -1;35664 -1;35874 -1;35955 -1;35991 -1;36089 -1;36133 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07526 B08832.192;17106 B08832.228;17535 B08832.161;19476 B08832.194;20398 B08832.163;20266 B08832.210;20681 B08832.165;23763 B08832.196;23944 B08832.167;24844 B08832.219;25345 B08832.169;26665 B08832.198;28974 B08832.171;29804 B08832.212;29969 B08832.173;33283 B08832.200;33907 B08832.175;24844 B08832.229;25345 B08832.177;26665 B08832.202;28974 B08832.179;29804 B08832.214;29969 B08832.181;33283 B08832.204;33907 B08832.183;34895 B08832.221;35182 B08832.185;35664 B08832.206;35874 B08832.187;35955 B08832.216;35991 B08832.189;36089 B08832.208;36133 B08832.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07522 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-686239) 33554432, degreeTerms% "07522 1;07525 -1;17753 -1;19469 -1;19476 -1;20398 -1;23636 -1;23743 -1;23763 -1;23944 -1;22812 -2;26655 -2;26665 -2;28974 -2;33136 -2;33259 -2;33283 -2;33907 -2;30634 -1;35653 -1;35664 -1;35874 -1;36026 -1;36080 -1;36089 -1;36133 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07525 B08832.192;17753 B08832.193;19469 B08832.162;19476 B08832.194;20398 B08832.163;23636 B08832.195;23743 B08832.166;23763 B08832.196;23944 B08832.167;22812 B08832.197;26655 B08832.170;26665 B08832.198;28974 B08832.171;33136 B08832.199;33259 B08832.174;33283 B08832.200;33907 B08832.175;22812 B08832.201;26655 B08832.178;26665 B08832.202;28974 B08832.179;33136 B08832.203;33259 B08832.182;33283 B08832.204;33907 B08832.183;30634 B08832.205;35653 B08832.186;35664 B08832.206;35874 B08832.187;36026 B08832.207;36080 B08832.190;36089 B08832.208;36133 B08832.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07522 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3615179) 67108864, degreeTerms% "07522 1;07524 -1;20022 -1;20249 -1;20266 -1;20681 -1;23636 -1;23743 -1;23763 -1;23944 -1;29690 -2;29783 -2;29804 -2;29969 -2;33136 -2;33259 -2;33283 -2;33907 -2;35902 -1;35946 -1;35955 -1;35991 -1;36026 -1;36080 -1;36089 -1;36133 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07524 B08832.192;20022 B08832.209;20249 B08832.164;20266 B08832.210;20681 B08832.165;23636 B08832.195;23743 B08832.166;23763 B08832.196;23944 B08832.167;29690 B08832.230;29783 B08832.172;29804 B08832.212;29969 B08832.173;33136 B08832.199;33259 B08832.174;33283 B08832.200;33907 B08832.175;29690 B08832.231;29783 B08832.180;29804 B08832.214;29969 B08832.181;33136 B08832.203;33259 B08832.182;33283 B08832.204;33907 B08832.183;35902 B08832.215;35946 B08832.188;35955 B08832.216;35991 B08832.189;36026 B08832.207;36080 B08832.190;36089 B08832.208;36133 B08832.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07522 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-719769) 67108864, degreeTerms% "07522 1;07523 -1;22485 -1;24818 -1;24844 -1;25345 -1;22812 -1;26655 -1;26665 -1;28974 -1;29690 -1;29783 -1;29804 -1;29969 -1;33136 -1;33259 -1;33283 -1;33907 -1;30304 -1;34883 -1;34895 -1;35182 -1;30634 -1;35653 -1;35664 -1;35874 -1;35902 -1;35946 -1;35955 -1;35991 -1;36026 -1;36080 -1;36089 -1;36133 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07523 B08832.217;22485 B08832.218;24818 B08832.168;24844 B08832.219;25345 B08832.169;22812 B08832.197;26655 B08832.170;26665 B08832.198;28974 B08832.171;29690 B08832.230;29783 B08832.172;29804 B08832.212;29969 B08832.173;33136 B08832.199;33259 B08832.174;33283 B08832.200;33907 B08832.175;30304 B08832.220;34883 B08832.184;34895 B08832.221;35182 B08832.185;30634 B08832.205;35653 B08832.186;35664 B08832.206;35874 B08832.187;35902 B08832.215;35946 B08832.188;35955 B08832.216;35991 B08832.189;36026 B08832.207;36080 B08832.190;36089 B08832.208;36133 B08832.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-719769) 67108864, degreeTerms% "07522 1;07523 -1;22485 -1;24818 -1;24844 -1;25345 -1;22812 -1;26655 -1;26665 -1;28974 -1;29690 -1;29783 -1;29804 -1;29969 -1;33136 -1;33259 -1;33283 -1;33907 -1;30304 -1;34883 -1;34895 -1;35182 -1;30634 -1;35653 -1;35664 -1;35874 -1;35902 -1;35946 -1;35955 -1;35991 -1;36026 -1;36080 -1;36089 -1;36133 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01776 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-337159) 67108864, degreeTerms% "01776 1;01787 -1;04396 -1;04475 -1;07985 -1;08200 -1;07912 -1;08158 -1;11342 -1;11682 -1;07982 -1;08198 -1;11397 -1;11734 -1;11341 -1;11681 -1;11860 -1;11924 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01787 B08832.145;04396 B08832.129;04475 B08832.130;07912 B08832.131;08158 B08832.132;07982 B08832.133;08198 B08832.134;11341 B08832.135;11681 B08832.136;07985 B08832.137;08200 B08832.138;11342 B08832.139;11682 B08832.140;11397 B08832.141;11734 B08832.142;11860 B08832.143;11924 B08832.144"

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
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01776 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (84851) 33554432, degreeTerms% "01776 1;01783 -1;04438 -1;04475 -1;08045 -1;08200 -1;08023 -1;08158 -1;11423 -1;11682 -1;08042 -1;08198 -1;11457 -1;11734 -1;11422 -1;11681 -1;11883 -1;11924 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01783 B08832.145;04438 B08832.224;04475 B08832.130;08023 B08832.156;08158 B08832.132;08042 B08832.225;08198 B08832.134;11422 B08832.158;11681 B08832.136;08045 B08832.147;08200 B08832.138;11423 B08832.149;11682 B08832.140;11457 B08832.151;11734 B08832.142;11883 B08832.153;11924 B08832.144"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01776 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1624815) 67108864, degreeTerms% "01776 1;01777 -1;07532 -1;07985 -1;08045 -1;08200 -1;10997 -1;11342 -1;11423 -1;11682 -1;11049 -1;11397 -1;11457 -1;11734 -1;11788 -1;11860 -1;11883 -1;11924 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01777 B08832.145;07532 B08832.146;07985 B08832.137;08045 B08832.147;08200 B08832.138;10997 B08832.148;11342 B08832.139;11423 B08832.149;11682 B08832.140;11049 B08832.150;11397 B08832.141;11457 B08832.151;11734 B08832.142;11788 B08832.152;11860 B08832.143;11883 B08832.153;11924 B08832.144"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01776 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-104707) 33554432, degreeTerms% "01776 1;01780 -1;07498 -1;07912 -1;08023 -1;08158 -1;10997 -1;11342 -1;11423 -1;11682 -1;10996 -1;11341 -1;11422 -1;11681 -1;11788 -1;11860 -1;11883 -1;11924 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01780 B08832.145;07498 B08832.155;07912 B08832.131;08023 B08832.156;08158 B08832.132;10996 B08832.157;11341 B08832.135;11422 B08832.158;11681 B08832.136;10997 B08832.148;11342 B08832.139;11423 B08832.149;11682 B08832.140;11788 B08832.152;11860 B08832.143;11883 B08832.153;11924 B08832.144"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01776 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-659329) 67108864, degreeTerms% "01776 1;01778 -1;07529 -1;07982 -1;08042 -1;08198 -1;11049 -1;11397 -1;11457 -1;11734 -1;10996 -1;11341 -1;11422 -1;11681 -1;11788 -1;11860 -1;11883 -1;11924 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01778 B08832.145;07529 B08832.227;07982 B08832.133;08042 B08832.225;08198 B08832.134;10996 B08832.157;11341 B08832.135;11422 B08832.158;11681 B08832.136;11049 B08832.150;11397 B08832.141;11457 B08832.151;11734 B08832.142;11788 B08832.152;11860 B08832.143;11883 B08832.153;11924 B08832.144"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07528 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (397251) 33554432, degreeTerms% "07528 1;07534 -1;17093 -1;17536 -1;19496 -1;20405 -1;20257 -1;20683 -1;23752 -1;23946 -1;24820 -1;25347 -1;26697 -1;28985 -1;29784 -1;29970 -1;33260 -1;33908 -1;24835 -1;25355 -1;26708 -1;28992 -1;29792 -1;29977 -1;33269 -1;33916 -1;34884 -1;35183 -1;35654 -1;35875 -1;35947 -1;35992 -1;36081 -1;36134 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07534 B08832.192;17093 B08832.160;17536 B08832.161;19496 B08832.162;20405 B08832.163;20257 B08832.164;20683 B08832.165;23752 B08832.166;23946 B08832.167;24820 B08832.168;25347 B08832.169;26697 B08832.170;28985 B08832.171;29784 B08832.172;29970 B08832.173;33260 B08832.174;33908 B08832.175;24835 B08832.176;25355 B08832.177;26708 B08832.178;28992 B08832.179;29792 B08832.180;29977 B08832.181;33269 B08832.182;33916 B08832.183;34884 B08832.184;35183 B08832.185;35654 B08832.186;35875 B08832.187;35947 B08832.188;35992 B08832.189;36081 B08832.190;36134 B08832.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07528 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1381617) 67108864, degreeTerms% "07528 1;07533 -1;17107 -1;17536 -1;19503 -1;20405 -1;20268 -1;20683 -1;23765 -1;23946 -1;24846 -1;25347 -1;26712 -1;28985 -1;29805 -1;29970 -1;33284 -1;33908 -1;24850 -1;25355 -1;26715 -1;28992 -1;29810 -1;29977 -1;33290 -1;33916 -1;34896 -1;35183 -1;35665 -1;35875 -1;35956 -1;35992 -1;36090 -1;36134 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07533 B08832.192;17107 B08832.228;17536 B08832.161;19503 B08832.194;20405 B08832.163;20268 B08832.210;20683 B08832.165;23765 B08832.196;23946 B08832.167;24846 B08832.219;25347 B08832.169;26712 B08832.198;28985 B08832.171;29805 B08832.212;29970 B08832.173;33284 B08832.200;33908 B08832.175;24850 B08832.229;25355 B08832.177;26715 B08832.202;28992 B08832.179;29810 B08832.214;29977 B08832.181;33290 B08832.204;33916 B08832.183;34896 B08832.221;35183 B08832.185;35665 B08832.206;35875 B08832.187;35956 B08832.216;35992 B08832.189;36090 B08832.208;36134 B08832.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07528 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (14279) 16777216, degreeTerms% "07528 1;07532 -1;17763 -1;19496 -1;19503 -1;20405 -1;23638 -1;23752 -1;23765 -1;23946 -1;22830 -1;26697 -1;26712 -1;28985 -1;33137 -1;33260 -1;33284 -1;33908 -1;22841 -1;26708 -1;26715 -1;28992 -1;33145 -1;33269 -1;33290 -1;33916 -1;30648 -1;35654 -1;35665 -1;35875 -1;36027 -1;36081 -1;36090 -1;36134 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07532 B08832.192;17763 B08832.193;19496 B08832.162;19503 B08832.194;20405 B08832.163;23638 B08832.195;23752 B08832.166;23765 B08832.196;23946 B08832.167;22830 B08832.197;26697 B08832.170;26712 B08832.198;28985 B08832.171;33137 B08832.199;33260 B08832.174;33284 B08832.200;33908 B08832.175;22841 B08832.201;26708 B08832.178;26715 B08832.202;28992 B08832.179;33145 B08832.203;33269 B08832.182;33290 B08832.204;33916 B08832.183;30648 B08832.205;35654 B08832.186;35665 B08832.206;35875 B08832.187;36027 B08832.207;36081 B08832.190;36090 B08832.208;36134 B08832.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07528 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (533219) 33554432, degreeTerms% "07528 1;07531 -1;20024 -1;20257 -1;20268 -1;20683 -1;23638 -1;23752 -1;23765 -1;23946 -1;29682 -1;29784 -1;29805 -1;29970 -1;33137 -1;33260 -1;33284 -1;33908 -1;29691 -1;29792 -1;29810 -1;29977 -1;33145 -1;33269 -1;33290 -1;33916 -1;35903 -1;35947 -1;35956 -1;35992 -1;36027 -1;36081 -1;36090 -1;36134 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07531 B08832.192;20024 B08832.209;20257 B08832.164;20268 B08832.210;20683 B08832.165;23638 B08832.195;23752 B08832.166;23765 B08832.196;23946 B08832.167;29682 B08832.211;29784 B08832.172;29805 B08832.212;29970 B08832.173;33137 B08832.199;33260 B08832.174;33284 B08832.200;33908 B08832.175;29691 B08832.213;29792 B08832.180;29810 B08832.214;29977 B08832.181;33145 B08832.203;33269 B08832.182;33290 B08832.204;33916 B08832.183;35903 B08832.215;35947 B08832.188;35956 B08832.216;35992 B08832.189;36027 B08832.207;36081 B08832.190;36090 B08832.208;36134 B08832.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07528 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (730117) 33554432, degreeTerms% "07528 1;07530 -1;22483 -1;24820 -1;24846 -1;25347 -1;22830 -1;26697 -1;26712 -1;28985 -1;29682 -1;29784 -1;29805 -1;29970 -1;33137 -1;33260 -1;33284 -1;33908 -1;30313 -1;34884 -1;34896 -1;35183 -1;30648 -1;35654 -1;35665 -1;35875 -1;35903 -1;35947 -1;35956 -1;35992 -1;36027 -1;36081 -1;36090 -1;36134 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07530 B08832.192;22483 B08832.232;24820 B08832.168;24846 B08832.219;25347 B08832.169;22830 B08832.197;26697 B08832.170;26712 B08832.198;28985 B08832.171;29682 B08832.211;29784 B08832.172;29805 B08832.212;29970 B08832.173;33137 B08832.199;33260 B08832.174;33284 B08832.200;33908 B08832.175;30313 B08832.220;34884 B08832.184;34896 B08832.221;35183 B08832.185;30648 B08832.205;35654 B08832.186;35665 B08832.206;35875 B08832.187;35903 B08832.215;35947 B08832.188;35956 B08832.216;35992 B08832.189;36027 B08832.207;36081 B08832.190;36090 B08832.208;36134 B08832.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07528 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (680321) 33554432, degreeTerms% "07528 1;07529 -1;22498 -1;24835 -1;24850 -1;25355 -1;22841 -1;26708 -1;26715 -1;28992 -1;29691 -1;29792 -1;29810 -1;29977 -1;33145 -1;33269 -1;33290 -1;33916 -1;30313 -1;34884 -1;34896 -1;35183 -1;30648 -1;35654 -1;35665 -1;35875 -1;35903 -1;35947 -1;35956 -1;35992 -1;36027 -1;36081 -1;36090 -1;36134 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07529 B08832.192;22498 B08832.233;24835 B08832.176;24850 B08832.229;25355 B08832.177;22841 B08832.201;26708 B08832.178;26715 B08832.202;28992 B08832.179;29691 B08832.213;29792 B08832.180;29810 B08832.214;29977 B08832.181;33145 B08832.203;33269 B08832.182;33290 B08832.204;33916 B08832.183;30313 B08832.220;34884 B08832.184;34896 B08832.221;35183 B08832.185;30648 B08832.205;35654 B08832.186;35665 B08832.206;35875 B08832.187;35903 B08832.215;35947 B08832.188;35956 B08832.216;35992 B08832.189;36027 B08832.207;36081 B08832.190;36090 B08832.208;36134 B08832.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08976

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01792 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-148207) 8388608, degreeTerms% "01792 1;01803 -1;04402 -1;04480 -1;07991 -1;08205 -1;07924 -2;08169 -2;11355 -2;11695 -2;11348 -1;11688 -1;11865 -1;11929 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01803 B08832.145;04402 B08832.129;04480 B08832.130;07924 B08832.131;08169 B08832.132;07924 B08832.133;08169 B08832.134;11348 B08832.135;11688 B08832.136;07991 B08832.137;08205 B08832.138;11355 B08832.139;11695 B08832.140;11355 B08832.141;11695 B08832.142;11865 B08832.143;11929 B08832.144"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01792 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1707089) 67108864, degreeTerms% "01792 1;01799 -1;04444 -1;04480 -1;08051 -1;08205 -1;08029 -2;08169 -2;11436 -2;11695 -2;11429 -1;11688 -1;11889 -1;11929 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01799 B08832.145;04444 B08832.224;04480 B08832.130;08029 B08832.156;08169 B08832.132;08029 B08832.225;08169 B08832.134;11429 B08832.158;11688 B08832.136;08051 B08832.147;08205 B08832.138;11436 B08832.149;11695 B08832.140;11436 B08832.151;11695 B08832.142;11889 B08832.153;11929 B08832.144"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01792 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3138513) 67108864, degreeTerms% "01792 1;01793 -1;07538 -1;07991 -1;08051 -1;08205 -1;11010 -2;11355 -2;11436 -2;11695 -2;11794 -1;11865 -1;11889 -1;11929 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01793 B08832.145;07538 B08832.146;07991 B08832.137;08051 B08832.147;08205 B08832.138;11010 B08832.148;11355 B08832.139;11436 B08832.149;11695 B08832.140;11010 B08832.150;11355 B08832.141;11436 B08832.151;11695 B08832.142;11794 B08832.152;11865 B08832.143;11889 B08832.153;11929 B08832.144"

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
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01792 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-971529) 67108864, degreeTerms% "01792 1;01795 -1;07504 -1;07924 -1;08029 -1;08169 -1;11010 -1;11355 -1;11436 -1;11695 -1;11003 -1;11348 -1;11429 -1;11688 -1;11794 -1;11865 -1;11889 -1;11929 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01795 B08832.154;07504 B08832.155;07924 B08832.131;08029 B08832.156;08169 B08832.132;11003 B08832.157;11348 B08832.135;11429 B08832.158;11688 B08832.136;11010 B08832.148;11355 B08832.139;11436 B08832.149;11695 B08832.140;11794 B08832.152;11865 B08832.143;11889 B08832.153;11929 B08832.144"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-971529) 67108864, degreeTerms% "01792 1;01795 -1;07504 -1;07924 -1;08029 -1;08169 -1;11010 -1;11355 -1;11436 -1;11695 -1;11003 -1;11348 -1;11429 -1;11688 -1;11794 -1;11865 -1;11889 -1;11929 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07535 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-237913) 67108864, degreeTerms% "07535 1;07540 -1;17094 -1;17537 -1;19497 -1;20406 -1;20258 -1;20684 -1;23753 -1;23947 -1;24822 -2;25349 -2;26699 -2;28986 -2;29785 -2;29971 -2;33261 -2;33909 -2;34885 -1;35184 -1;35655 -1;35876 -1;35948 -1;35993 -1;36082 -1;36135 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07540 B08832.192;17094 B08832.160;17537 B08832.161;19497 B08832.162;20406 B08832.163;20258 B08832.164;20684 B08832.165;23753 B08832.166;23947 B08832.167;24822 B08832.168;25349 B08832.169;26699 B08832.170;28986 B08832.171;29785 B08832.172;29971 B08832.173;33261 B08832.174;33909 B08832.175;24822 B08832.176;25349 B08832.177;26699 B08832.178;28986 B08832.179;29785 B08832.180;29971 B08832.181;33261 B08832.182;33909 B08832.183;34885 B08832.184;35184 B08832.185;35655 B08832.186;35876 B08832.187;35948 B08832.188;35993 B08832.189;36082 B08832.190;36135 B08832.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07535 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1366433) 67108864, degreeTerms% "07535 1;07539 -1;17108 -1;17537 -1;19504 -1;20406 -1;20269 -1;20684 -1;23766 -1;23947 -1;24847 -2;25349 -2;26713 -2;28986 -2;29806 -2;29971 -2;33285 -2;33909 -2;34897 -1;35184 -1;35666 -1;35876 -1;35957 -1;35993 -1;36091 -1;36135 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07539 B08832.192;17108 B08832.228;17537 B08832.161;19504 B08832.194;20406 B08832.163;20269 B08832.210;20684 B08832.165;23766 B08832.196;23947 B08832.167;24847 B08832.219;25349 B08832.169;26713 B08832.198;28986 B08832.171;29806 B08832.212;29971 B08832.173;33285 B08832.200;33909 B08832.175;24847 B08832.229;25349 B08832.177;26713 B08832.202;28986 B08832.179;29806 B08832.214;29971 B08832.181;33285 B08832.204;33909 B08832.183;34897 B08832.221;35184 B08832.185;35666 B08832.206;35876 B08832.187;35957 B08832.216;35993 B08832.189;36091 B08832.208;36135 B08832.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07535 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-938911) 67108864, degreeTerms% "07535 1;07538 -1;17764 -1;19497 -1;19504 -1;20406 -1;23639 -1;23753 -1;23766 -1;23947 -1;22834 -2;26699 -2;26713 -2;28986 -2;33138 -2;33261 -2;33285 -2;33909 -2;30651 -1;35655 -1;35666 -1;35876 -1;36028 -1;36082 -1;36091 -1;36135 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07538 B08832.192;17764 B08832.193;19497 B08832.162;19504 B08832.194;20406 B08832.163;23639 B08832.195;23753 B08832.166;23766 B08832.196;23947 B08832.167;22834 B08832.197;26699 B08832.170;26713 B08832.198;28986 B08832.171;33138 B08832.199;33261 B08832.174;33285 B08832.200;33909 B08832.175;22834 B08832.201;26699 B08832.178;26713 B08832.202;28986 B08832.179;33138 B08832.203;33261 B08832.182;33285 B08832.204;33909 B08832.183;30651 B08832.205;35655 B08832.186;35666 B08832.206;35876 B08832.187;36028 B08832.207;36082 B08832.190;36091 B08832.208;36135 B08832.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07535 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-175085) 4194304, degreeTerms% "07535 1;07537 -1;20025 -1;20258 -1;20269 -1;20684 -1;23639 -1;23753 -1;23766 -1;23947 -1;29684 -2;29785 -2;29806 -2;29971 -2;33138 -2;33261 -2;33285 -2;33909 -2;35904 -1;35948 -1;35957 -1;35993 -1;36028 -1;36082 -1;36091 -1;36135 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07537 B08832.192;20025 B08832.209;20258 B08832.164;20269 B08832.210;20684 B08832.165;23639 B08832.195;23753 B08832.166;23766 B08832.196;23947 B08832.167;29684 B08832.211;29785 B08832.172;29806 B08832.212;29971 B08832.173;33138 B08832.199;33261 B08832.174;33285 B08832.200;33909 B08832.175;29684 B08832.213;29785 B08832.180;29806 B08832.214;29971 B08832.181;33138 B08832.203;33261 B08832.182;33285 B08832.204;33909 B08832.183;35904 B08832.215;35948 B08832.188;35957 B08832.216;35993 B08832.189;36028 B08832.207;36082 B08832.190;36091 B08832.208;36135 B08832.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07535 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-154023) 67108864, degreeTerms% "07535 1;07536 -1;22490 -1;24822 -1;24847 -1;25349 -1;22834 -1;26699 -1;26713 -1;28986 -1;29684 -1;29785 -1;29806 -1;29971 -1;33138 -1;33261 -1;33285 -1;33909 -1;30316 -1;34885 -1;34897 -1;35184 -1;30651 -1;35655 -1;35666 -1;35876 -1;35904 -1;35948 -1;35957 -1;35993 -1;36028 -1;36082 -1;36091 -1;36135 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07536 B08832.217;22490 B08832.232;24822 B08832.168;24847 B08832.219;25349 B08832.169;22834 B08832.197;26699 B08832.170;26713 B08832.198;28986 B08832.171;29684 B08832.211;29785 B08832.172;29806 B08832.212;29971 B08832.173;33138 B08832.199;33261 B08832.174;33285 B08832.200;33909 B08832.175;30316 B08832.220;34885 B08832.184;34897 B08832.221;35184 B08832.185;30651 B08832.205;35655 B08832.186;35666 B08832.206;35876 B08832.187;35904 B08832.215;35948 B08832.188;35957 B08832.216;35993 B08832.189;36028 B08832.207;36082 B08832.190;36091 B08832.208;36135 B08832.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-154023) 67108864, degreeTerms% "07535 1;07536 -1;22490 -1;24822 -1;24847 -1;25349 -1;22834 -1;26699 -1;26713 -1;28986 -1;29684 -1;29785 -1;29806 -1;29971 -1;33138 -1;33261 -1;33285 -1;33909 -1;30316 -1;34885 -1;34897 -1;35184 -1;30651 -1;35655 -1;35666 -1;35876 -1;35904 -1;35948 -1;35957 -1;35993 -1;36028 -1;36082 -1;36091 -1;36135 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01808 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-432457) 67108864, degreeTerms% "01808 1;01815 -1;04414 -1;04485 -1;08005 -1;08211 -1;07931 -1;08176 -1;11362 -1;11702 -1;08002 -1;08209 -1;11410 -1;11740 -1;11361 -1;11701 -1;11870 -1;11934 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01815 B08832.128;04414 B08832.129;04485 B08832.130;07931 B08832.131;08176 B08832.132;08002 B08832.133;08209 B08832.134;11361 B08832.135;11701 B08832.136;08005 B08832.137;08211 B08832.138;11362 B08832.139;11702 B08832.140;11410 B08832.141;11740 B08832.142;11870 B08832.143;11934 B08832.144"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-432457) 67108864, degreeTerms% "01808 1;01815 -1;04414 -1;04485 -1;08005 -1;08211 -1;07931 -1;08176 -1;11362 -1;11702 -1;08002 -1;08209 -1;11410 -1;11740 -1;11361 -1;11701 -1;11870 -1;11934 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01808 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1695971) 67108864, degreeTerms% "01808 1;01809 -1;07545 -1;08005 -2;08211 -1;11017 -1;11362 -2;11702 -1;11055 -1;11410 -2;11740 -1;11800 -1;11870 -2;11934 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01809 B08832.145;07545 B08832.146;08005 B08832.137;08005 B08832.147;08211 B08832.138;11017 B08832.148;11362 B08832.139;11362 B08832.149;11702 B08832.140;11055 B08832.150;11410 B08832.141;11410 B08832.151;11740 B08832.142;11800 B08832.152;11870 B08832.143;11870 B08832.153;11934 B08832.144"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01808 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1707785) 67108864, degreeTerms% "01808 1;01812 -1;07511 -1;07931 -2;08176 -1;11017 -1;11362 -2;11702 -1;11016 -1;11361 -2;11701 -1;11800 -1;11870 -2;11934 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01812 B08832.145;07511 B08832.155;07931 B08832.131;07931 B08832.156;08176 B08832.132;11016 B08832.157;11361 B08832.135;11361 B08832.158;11701 B08832.136;11017 B08832.148;11362 B08832.139;11362 B08832.149;11702 B08832.140;11800 B08832.152;11870 B08832.143;11870 B08832.153;11934 B08832.144"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01808 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-291391) 67108864, degreeTerms% "01808 1;01810 -1;07542 -1;08002 -2;08209 -1;11055 -1;11410 -2;11740 -1;11016 -1;11361 -2;11701 -1;11800 -1;11870 -2;11934 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01810 B08832.145;07542 B08832.227;08002 B08832.133;08002 B08832.225;08209 B08832.134;11016 B08832.157;11361 B08832.135;11361 B08832.158;11701 B08832.136;11055 B08832.150;11410 B08832.141;11410 B08832.151;11740 B08832.142;11800 B08832.152;11870 B08832.143;11870 B08832.153;11934 B08832.144"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08992

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07541 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3635963) 67108864, degreeTerms% "07541 1;07546 -1;17097 -1;17538 -1;19499 -1;20407 -1;20260 -1;20685 -1;23755 -1;23948 -1;24824 -1;25350 -1;26700 -1;28987 -1;29787 -1;29972 -1;33263 -1;33910 -1;24838 -1;25356 -1;26710 -1;28993 -1;29795 -1;29978 -1;33272 -1;33917 -1;34887 -1;35185 -1;35657 -1;35877 -1;35950 -1;35994 -1;36084 -1;36136 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07546 B08832.159;17097 B08832.160;17538 B08832.161;19499 B08832.162;20407 B08832.163;20260 B08832.164;20685 B08832.165;23755 B08832.166;23948 B08832.167;24824 B08832.168;25350 B08832.169;26700 B08832.170;28987 B08832.171;29787 B08832.172;29972 B08832.173;33263 B08832.174;33910 B08832.175;24838 B08832.176;25356 B08832.177;26710 B08832.178;28993 B08832.179;29795 B08832.180;29978 B08832.181;33272 B08832.182;33917 B08832.183;34887 B08832.184;35185 B08832.185;35657 B08832.186;35877 B08832.187;35950 B08832.188;35994 B08832.189;36084 B08832.190;36136 B08832.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-3635963) 67108864, degreeTerms% "07541 1;07546 -1;17097 -1;17538 -1;19499 -1;20407 -1;20260 -1;20685 -1;23755 -1;23948 -1;24824 -1;25350 -1;26700 -1;28987 -1;29787 -1;29972 -1;33263 -1;33910 -1;24838 -1;25356 -1;26710 -1;28993 -1;29795 -1;29978 -1;33272 -1;33917 -1;34887 -1;35185 -1;35657 -1;35877 -1;35950 -1;35994 -1;36084 -1;36136 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07541 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1582905) 67108864, degreeTerms% "07541 1;07545 -1;17765 -1;19499 -2;20407 -1;23640 -1;23755 -2;23948 -1;22831 -1;26700 -2;28987 -1;33139 -1;33263 -2;33910 -1;22842 -1;26710 -2;28993 -1;33146 -1;33272 -2;33917 -1;30649 -1;35657 -2;35877 -1;36029 -1;36084 -2;36136 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07545 B08832.192;17765 B08832.193;19499 B08832.162;19499 B08832.194;20407 B08832.163;23640 B08832.195;23755 B08832.166;23755 B08832.196;23948 B08832.167;22831 B08832.197;26700 B08832.170;26700 B08832.198;28987 B08832.171;33139 B08832.199;33263 B08832.174;33263 B08832.200;33910 B08832.175;22842 B08832.201;26710 B08832.178;26710 B08832.202;28993 B08832.179;33146 B08832.203;33272 B08832.182;33272 B08832.204;33917 B08832.183;30649 B08832.205;35657 B08832.186;35657 B08832.206;35877 B08832.187;36029 B08832.207;36084 B08832.190;36084 B08832.208;36136 B08832.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07541 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1677133) 33554432, degreeTerms% "07541 1;07544 -1;20026 -1;20260 -2;20685 -1;23640 -1;23755 -2;23948 -1;29685 -1;29787 -2;29972 -1;33139 -1;33263 -2;33910 -1;29692 -1;29795 -2;29978 -1;33146 -1;33272 -2;33917 -1;35905 -1;35950 -2;35994 -1;36029 -1;36084 -2;36136 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07544 B08832.192;20026 B08832.209;20260 B08832.164;20260 B08832.210;20685 B08832.165;23640 B08832.195;23755 B08832.166;23755 B08832.196;23948 B08832.167;29685 B08832.211;29787 B08832.172;29787 B08832.212;29972 B08832.173;33139 B08832.199;33263 B08832.174;33263 B08832.200;33910 B08832.175;29692 B08832.213;29795 B08832.180;29795 B08832.214;29978 B08832.181;33146 B08832.203;33272 B08832.182;33272 B08832.204;33917 B08832.183;35905 B08832.215;35950 B08832.188;35950 B08832.216;35994 B08832.189;36029 B08832.207;36084 B08832.190;36084 B08832.208;36136 B08832.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07541 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1920111) 33554432, degreeTerms% "07541 1;07543 -1;22484 -1;24824 -2;25350 -1;22831 -1;26700 -2;28987 -1;29685 -1;29787 -2;29972 -1;33139 -1;33263 -2;33910 -1;30314 -1;34887 -2;35185 -1;30649 -1;35657 -2;35877 -1;35905 -1;35950 -2;35994 -1;36029 -1;36084 -2;36136 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07543 B08832.192;22484 B08832.232;24824 B08832.168;24824 B08832.219;25350 B08832.169;22831 B08832.197;26700 B08832.170;26700 B08832.198;28987 B08832.171;29685 B08832.211;29787 B08832.172;29787 B08832.212;29972 B08832.173;33139 B08832.199;33263 B08832.174;33263 B08832.200;33910 B08832.175;30314 B08832.220;34887 B08832.184;34887 B08832.221;35185 B08832.185;30649 B08832.205;35657 B08832.186;35657 B08832.206;35877 B08832.187;35905 B08832.215;35950 B08832.188;35950 B08832.216;35994 B08832.189;36029 B08832.207;36084 B08832.190;36084 B08832.208;36136 B08832.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07541 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2153271) 67108864, degreeTerms% "07541 1;07542 -1;22499 -1;24838 -2;25356 -1;22842 -1;26710 -2;28993 -1;29692 -1;29795 -2;29978 -1;33146 -1;33272 -2;33917 -1;30314 -1;34887 -2;35185 -1;30649 -1;35657 -2;35877 -1;35905 -1;35950 -2;35994 -1;36029 -1;36084 -2;36136 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07542 B08832.192;22499 B08832.233;24838 B08832.176;24838 B08832.229;25356 B08832.177;22842 B08832.201;26710 B08832.178;26710 B08832.202;28993 B08832.179;29692 B08832.213;29795 B08832.180;29795 B08832.214;29978 B08832.181;33146 B08832.203;33272 B08832.182;33272 B08832.204;33917 B08832.183;30314 B08832.220;34887 B08832.184;34887 B08832.221;35185 B08832.185;30649 B08832.205;35657 B08832.186;35657 B08832.206;35877 B08832.187;35905 B08832.215;35950 B08832.188;35950 B08832.216;35994 B08832.189;36029 B08832.207;36084 B08832.190;36084 B08832.208;36136 B08832.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01820 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-989463) 67108864, degreeTerms% "01820 1;01827 -1;04420 -1;04489 -1;08012 -1;08215 -1;07937 -1;08185 -2;11376 -1;11713 -2;07995 -1;11403 -1;11368 -1;11707 -1;11876 -1;11939 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01827 B08832.240;04420 B08832.129;04489 B08832.130;07937 B08832.131;08185 B08832.132;07995 B08832.133;08185 B08832.235;11368 B08832.135;11707 B08832.136;08012 B08832.137;08215 B08832.138;11376 B08832.139;11713 B08832.140;11403 B08832.141;11713 B08832.238;11876 B08832.143;11939 B08832.144"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01820 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-989463) 67108864, degreeTerms% "01820 1;01827 -1;04420 -1;04489 -1;08012 -1;08215 -1;07995 -1;08185 -2;11403 -1;11713 -2;07937 -1;11376 -1;11368 -1;11707 -1;11876 -1;11939 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01827 B08832.240;04420 B08832.129;04489 B08832.130;07937 B08832.131;08185 B08832.132;07995 B08832.133;08185 B08832.235;11368 B08832.135;11707 B08832.136;08012 B08832.137;08215 B08832.138;11376 B08832.139;11713 B08832.140;11403 B08832.141;11713 B08832.238;11876 B08832.143;11939 B08832.144"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01820 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3941237) 67108864, degreeTerms% "01820 1;01821 -1;07550 -1;08012 -2;08215 -1;11028 -2;11376 -2;11403 -2;11713 -2;11805 -1;11876 -2;11939 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01821 B08832.145;07550 B08832.146;08012 B08832.137;08012 B08832.237;08215 B08832.138;11028 B08832.148;11376 B08832.139;11403 B08832.149;11713 B08832.140;11028 B08832.242;11403 B08832.141;11376 B08832.151;11713 B08832.238;11805 B08832.152;11876 B08832.143;11876 B08832.239;11939 B08832.144"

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
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01820 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1036875) 67108864, degreeTerms% "01820 1;01823 -1;07516 -1;07937 -1;07995 -1;08185 -1;11028 -1;11376 -1;11403 -1;11713 -1;11022 -1;11368 -2;11707 -1;11805 -1;11876 -2;11939 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01823 B08832.240;07516 B08832.155;07937 B08832.131;07995 B08832.156;08185 B08832.132;11022 B08832.157;11368 B08832.135;11368 B08832.236;11707 B08832.136;11028 B08832.148;11376 B08832.139;11403 B08832.149;11713 B08832.140;11805 B08832.152;11876 B08832.143;11876 B08832.239;11939 B08832.144"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01820 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1036875) 67108864, degreeTerms% "01820 1;01823 -1;07516 -1;07995 -1;07937 -1;08185 -1;11028 -1;11403 -1;11376 -1;11713 -1;11022 -1;11368 -2;11707 -1;11805 -1;11876 -2;11939 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01823 B08832.240;07516 B08832.155;07937 B08832.131;07995 B08832.156;08185 B08832.132;11022 B08832.157;11368 B08832.135;11368 B08832.236;11707 B08832.136;11028 B08832.148;11376 B08832.139;11403 B08832.149;11713 B08832.140;11805 B08832.152;11876 B08832.143;11876 B08832.239;11939 B08832.144"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07547 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-641949) 33554432, degreeTerms% "07547 1;07551 -1;17098 -1;17539 -1;19500 -1;20408 -1;20261 -1;20686 -1;23756 -1;23949 -1;24825 -1;25352 -2;26701 -1;28988 -2;29788 -1;29973 -2;33264 -1;33911 -2;24837 -1;26709 -1;29794 -1;33271 -1;34888 -1;35186 -1;35658 -1;35878 -1;35951 -1;35995 -1;36085 -1;36137 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07551 B08832.243;17098 B08832.160;17539 B08832.161;19500 B08832.162;20408 B08832.163;20261 B08832.164;20686 B08832.165;23756 B08832.166;23949 B08832.167;24825 B08832.168;25352 B08832.169;26701 B08832.170;28988 B08832.171;29788 B08832.172;29973 B08832.173;33264 B08832.174;33911 B08832.175;24837 B08832.176;25352 B08832.244;26709 B08832.178;28988 B08832.245;29794 B08832.180;29973 B08832.246;33271 B08832.182;33911 B08832.247;34888 B08832.184;35186 B08832.185;35658 B08832.186;35878 B08832.187;35951 B08832.188;35995 B08832.189;36085 B08832.190;36137 B08832.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07547 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-641949) 33554432, degreeTerms% "07547 1;07551 -1;17098 -1;17539 -1;19500 -1;20408 -1;20261 -1;20686 -1;23756 -1;23949 -1;24837 -1;25352 -2;26709 -1;28988 -2;29794 -1;29973 -2;33271 -1;33911 -2;24825 -1;26701 -1;29788 -1;33264 -1;34888 -1;35186 -1;35658 -1;35878 -1;35951 -1;35995 -1;36085 -1;36137 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07551 B08832.243;17098 B08832.160;17539 B08832.161;19500 B08832.162;20408 B08832.163;20261 B08832.164;20686 B08832.165;23756 B08832.166;23949 B08832.167;24825 B08832.168;25352 B08832.169;26701 B08832.170;28988 B08832.171;29788 B08832.172;29973 B08832.173;33264 B08832.174;33911 B08832.175;24837 B08832.176;25352 B08832.244;26709 B08832.178;28988 B08832.245;29794 B08832.180;29973 B08832.246;33271 B08832.182;33911 B08832.247;34888 B08832.184;35186 B08832.185;35658 B08832.186;35878 B08832.187;35951 B08832.188;35995 B08832.189;36085 B08832.190;36137 B08832.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07547 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1288831) 67108864, degreeTerms% "07547 1;07550 -1;17766 -1;19500 -2;20408 -1;23641 -1;23756 -2;23949 -1;22835 -2;26701 -2;26709 -2;28988 -2;33140 -2;33264 -2;33271 -2;33911 -2;30652 -1;35658 -2;35878 -1;36030 -1;36085 -2;36137 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07550 B08832.192;17766 B08832.193;19500 B08832.162;19500 B08832.248;20408 B08832.163;23641 B08832.195;23756 B08832.166;23756 B08832.249;23949 B08832.167;22835 B08832.197;26701 B08832.170;26709 B08832.198;28988 B08832.171;33140 B08832.199;33264 B08832.174;33271 B08832.200;33911 B08832.175;22835 B08832.250;26709 B08832.178;26701 B08832.202;28988 B08832.245;33140 B08832.251;33271 B08832.182;33264 B08832.204;33911 B08832.247;30652 B08832.205;35658 B08832.186;35658 B08832.252;35878 B08832.187;36030 B08832.207;36085 B08832.190;36085 B08832.253;36137 B08832.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07547 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-13814747) 67108864, degreeTerms% "07547 1;07549 -1;20027 -1;20261 -2;20686 -1;23641 -1;23756 -2;23949 -1;29687 -2;29788 -2;29794 -2;29973 -2;33140 -2;33264 -2;33271 -2;33911 -2;35906 -1;35951 -2;35995 -1;36030 -1;36085 -2;36137 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07549 B08832.192;20027 B08832.209;20261 B08832.164;20261 B08832.254;20686 B08832.165;23641 B08832.195;23756 B08832.166;23756 B08832.249;23949 B08832.167;29687 B08832.211;29788 B08832.172;29794 B08832.212;29973 B08832.173;33140 B08832.199;33264 B08832.174;33271 B08832.200;33911 B08832.175;29687 B08832.255;29794 B08832.180;29788 B08832.214;29973 B08832.246;33140 B08832.251;33271 B08832.182;33264 B08832.204;33911 B08832.247;35906 B08832.215;35951 B08832.188;35951 B08832.256;35995 B08832.189;36030 B08832.207;36085 B08832.190;36085 B08832.253;36137 B08832.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07547 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1789585) 33554432, degreeTerms% "07547 1;07548 -1;22491 -1;24825 -1;24837 -1;25352 -1;22835 -1;26701 -1;26709 -1;28988 -1;29687 -1;29788 -1;29794 -1;29973 -1;33140 -1;33264 -1;33271 -1;33911 -1;30317 -1;34888 -2;35186 -1;30652 -1;35658 -2;35878 -1;35906 -1;35951 -2;35995 -1;36030 -1;36085 -2;36137 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07548 B08832.243;22491 B08832.232;24825 B08832.168;24837 B08832.219;25352 B08832.169;22835 B08832.197;26701 B08832.170;26709 B08832.198;28988 B08832.171;29687 B08832.211;29788 B08832.172;29794 B08832.212;29973 B08832.173;33140 B08832.199;33264 B08832.174;33271 B08832.200;33911 B08832.175;30317 B08832.220;34888 B08832.184;34888 B08832.257;35186 B08832.185;30652 B08832.205;35658 B08832.186;35658 B08832.252;35878 B08832.187;35906 B08832.215;35951 B08832.188;35951 B08832.256;35995 B08832.189;36030 B08832.207;36085 B08832.190;36085 B08832.253;36137 B08832.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09008

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07547 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1789585) 33554432, degreeTerms% "07547 1;07548 -1;22491 -1;24837 -1;24825 -1;25352 -1;22835 -1;26709 -1;26701 -1;28988 -1;29687 -1;29794 -1;29788 -1;29973 -1;33140 -1;33271 -1;33264 -1;33911 -1;30317 -1;34888 -2;35186 -1;30652 -1;35658 -2;35878 -1;35906 -1;35951 -2;35995 -1;36030 -1;36085 -2;36137 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07548 B08832.243;22491 B08832.232;24825 B08832.168;24837 B08832.219;25352 B08832.169;22835 B08832.197;26701 B08832.170;26709 B08832.198;28988 B08832.171;29687 B08832.211;29788 B08832.172;29794 B08832.212;29973 B08832.173;33140 B08832.199;33264 B08832.174;33271 B08832.200;33911 B08832.175;30317 B08832.220;34888 B08832.184;34888 B08832.257;35186 B08832.185;30652 B08832.205;35658 B08832.186;35658 B08832.252;35878 B08832.187;35906 B08832.215;35951 B08832.188;35951 B08832.256;35995 B08832.189;36030 B08832.207;36085 B08832.190;36085 B08832.253;36137 B08832.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07552 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-737441) 67108864, degreeTerms% "07552 1;07558 -1;17099 -1;17540 -1;19489 -1;20410 -1;20262 -1;20687 -1;23758 -1;23951 -1;24826 -1;25353 -1;26684 -1;28990 -1;29791 -1;29976 -1;33268 -1;33915 -1;24839 -1;25357 -1;26686 -1;28995 -1;29798 -1;29981 -1;33276 -1;33921 -1;34891 -1;35189 -1;35659 -1;35879 -1;35952 -1;35996 -1;36086 -1;36138 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07558 B08832.192;17099 B08832.160;17540 B08832.161;19489 B08832.162;20410 B08832.163;20262 B08832.164;20687 B08832.165;23758 B08832.166;23951 B08832.167;24826 B08832.168;25353 B08832.169;26684 B08832.170;28990 B08832.171;29791 B08832.172;29976 B08832.173;33268 B08832.174;33915 B08832.175;24839 B08832.176;25357 B08832.177;26686 B08832.178;28995 B08832.179;29798 B08832.180;29981 B08832.181;33276 B08832.182;33921 B08832.183;34891 B08832.184;35189 B08832.185;35659 B08832.186;35879 B08832.187;35952 B08832.188;35996 B08832.189;36086 B08832.190;36138 B08832.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07552 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (645827) 16777216, degreeTerms% "07552 1;07557 -1;17109 -1;17540 -1;19491 -1;20410 -1;20270 -1;20687 -1;23768 -1;23951 -1;24848 -1;25353 -1;26687 -1;28990 -1;29809 -1;29976 -1;33289 -1;33915 -1;24851 -1;25357 -1;26688 -1;28995 -1;29813 -1;29981 -1;33294 -1;33921 -1;34900 -1;35189 -1;35669 -1;35879 -1;35958 -1;35996 -1;36092 -1;36138 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07557 B08832.192;17109 B08832.228;17540 B08832.161;19491 B08832.194;20410 B08832.163;20270 B08832.210;20687 B08832.165;23768 B08832.196;23951 B08832.167;24848 B08832.219;25353 B08832.169;26687 B08832.198;28990 B08832.171;29809 B08832.212;29976 B08832.173;33289 B08832.200;33915 B08832.175;24851 B08832.229;25357 B08832.177;26688 B08832.202;28995 B08832.179;29813 B08832.214;29981 B08832.181;33294 B08832.204;33921 B08832.183;34900 B08832.221;35189 B08832.185;35669 B08832.206;35879 B08832.187;35958 B08832.216;35996 B08832.189;36092 B08832.208;36138 B08832.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07552 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (239589) 8388608, degreeTerms% "07552 1;07556 -1;17760 -1;19489 -1;19491 -1;20410 -1;23642 -1;23758 -1;23768 -1;23951 -1;22826 -1;26684 -1;26687 -1;28990 -1;33144 -1;33268 -1;33289 -1;33915 -1;22829 -1;26686 -1;26688 -1;28995 -1;33150 -1;33276 -1;33294 -1;33921 -1;30645 -1;35659 -1;35669 -1;35879 -1;36031 -1;36086 -1;36092 -1;36138 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07556 B08832.192;17760 B08832.193;19489 B08832.162;19491 B08832.194;20410 B08832.163;23642 B08832.195;23758 B08832.166;23768 B08832.196;23951 B08832.167;22826 B08832.197;26684 B08832.170;26687 B08832.198;28990 B08832.171;33144 B08832.199;33268 B08832.174;33289 B08832.200;33915 B08832.175;22829 B08832.201;26686 B08832.178;26688 B08832.202;28995 B08832.179;33150 B08832.203;33276 B08832.182;33294 B08832.204;33921 B08832.183;30645 B08832.205;35659 B08832.186;35669 B08832.206;35879 B08832.187;36031 B08832.207;36086 B08832.190;36092 B08832.208;36138 B08832.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07552 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3188485) 33554432, degreeTerms% "07552 1;07555 -1;20028 -1;20262 -1;20270 -1;20687 -1;23642 -1;23758 -1;23768 -1;23951 -1;29689 -1;29791 -1;29809 -1;29976 -1;33144 -1;33268 -1;33289 -1;33915 -1;29694 -1;29798 -1;29813 -1;29981 -1;33150 -1;33276 -1;33294 -1;33921 -1;35907 -1;35952 -1;35958 -1;35996 -1;36031 -1;36086 -1;36092 -1;36138 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07555 B08832.192;20028 B08832.209;20262 B08832.164;20270 B08832.210;20687 B08832.165;23642 B08832.195;23758 B08832.166;23768 B08832.196;23951 B08832.167;29689 B08832.211;29791 B08832.172;29809 B08832.212;29976 B08832.173;33144 B08832.199;33268 B08832.174;33289 B08832.200;33915 B08832.175;29694 B08832.213;29798 B08832.180;29813 B08832.214;29981 B08832.181;33150 B08832.203;33276 B08832.182;33294 B08832.204;33921 B08832.183;35907 B08832.215;35952 B08832.188;35958 B08832.216;35996 B08832.189;36031 B08832.207;36086 B08832.190;36092 B08832.208;36138 B08832.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07552 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2262649) 67108864, degreeTerms% "07552 1;07554 -1;22488 -1;24826 -1;24848 -1;25353 -1;22826 -1;26684 -1;26687 -1;28990 -1;29689 -1;29791 -1;29809 -1;29976 -1;33144 -1;33268 -1;33289 -1;33915 -1;30310 -1;34891 -1;34900 -1;35189 -1;30645 -1;35659 -1;35669 -1;35879 -1;35907 -1;35952 -1;35958 -1;35996 -1;36031 -1;36086 -1;36092 -1;36138 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07554 B08832.192;22488 B08832.232;24826 B08832.168;24848 B08832.219;25353 B08832.169;22826 B08832.197;26684 B08832.170;26687 B08832.198;28990 B08832.171;29689 B08832.211;29791 B08832.172;29809 B08832.212;29976 B08832.173;33144 B08832.199;33268 B08832.174;33289 B08832.200;33915 B08832.175;30310 B08832.220;34891 B08832.184;34900 B08832.221;35189 B08832.185;30645 B08832.205;35659 B08832.186;35669 B08832.206;35879 B08832.187;35907 B08832.215;35952 B08832.188;35958 B08832.216;35996 B08832.189;36031 B08832.207;36086 B08832.190;36092 B08832.208;36138 B08832.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07552 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (539733) 33554432, degreeTerms% "07552 1;07553 -1;22495 -1;24839 -1;24851 -1;25357 -1;22829 -1;26686 -1;26688 -1;28995 -1;29694 -1;29798 -1;29813 -1;29981 -1;33150 -1;33276 -1;33294 -1;33921 -1;30310 -1;34891 -1;34900 -1;35189 -1;30645 -1;35659 -1;35669 -1;35879 -1;35907 -1;35952 -1;35958 -1;35996 -1;36031 -1;36086 -1;36092 -1;36138 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07553 B08832.192;22495 B08832.233;24839 B08832.176;24851 B08832.229;25357 B08832.177;22829 B08832.201;26686 B08832.178;26688 B08832.202;28995 B08832.179;29694 B08832.213;29798 B08832.180;29813 B08832.214;29981 B08832.181;33150 B08832.203;33276 B08832.182;33294 B08832.204;33921 B08832.183;30310 B08832.220;34891 B08832.184;34900 B08832.221;35189 B08832.185;30645 B08832.205;35659 B08832.186;35669 B08832.206;35879 B08832.187;35907 B08832.215;35952 B08832.188;35958 B08832.216;35996 B08832.189;36031 B08832.207;36086 B08832.190;36092 B08832.208;36138 B08832.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07559 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-649387) 16777216, degreeTerms% "07559 1;07563 -1;17110 -1;17541 -1;19487 -1;20413 -1;20272 -1;20688 -1;23773 -1;23954 -1;24853 -2;25359 -2;26682 -2;29000 -2;29819 -2;29987 -2;33304 -2;33931 -2;34904 -1;35193 -1;35670 -1;35880 -1;35959 -1;35997 -1;36093 -1;36139 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07563 B08832.159;17110 B08832.160;17541 B08832.161;19487 B08832.162;20413 B08832.163;20272 B08832.164;20688 B08832.165;23773 B08832.166;23954 B08832.167;24853 B08832.168;25359 B08832.169;26682 B08832.170;29000 B08832.171;29819 B08832.172;29987 B08832.173;33304 B08832.174;33931 B08832.175;24853 B08832.176;25359 B08832.177;26682 B08832.178;29000 B08832.179;29819 B08832.180;29987 B08832.181;33304 B08832.182;33931 B08832.183;34904 B08832.184;35193 B08832.185;35670 B08832.186;35880 B08832.187;35959 B08832.188;35997 B08832.189;36093 B08832.190;36139 B08832.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-649387) 16777216, degreeTerms% "07559 1;07563 -1;17110 -1;17541 -1;19487 -1;20413 -1;20272 -1;20688 -1;23773 -1;23954 -1;24853 -2;25359 -2;26682 -2;29000 -2;29819 -2;29987 -2;33304 -2;33931 -2;34904 -1;35193 -1;35670 -1;35880 -1;35959 -1;35997 -1;36093 -1;36139 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07559 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-126753) 4194304, degreeTerms% "07559 1;07562 -1;17757 -1;19487 -2;20413 -1;23644 -1;23773 -2;23954 -1;22825 -2;26682 -4;29000 -2;33160 -2;33304 -4;33931 -2;30644 -1;35670 -2;35880 -1;36032 -1;36093 -2;36139 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07562 B08832.192;17757 B08832.193;19487 B08832.162;19487 B08832.194;20413 B08832.163;23644 B08832.195;23773 B08832.166;23773 B08832.196;23954 B08832.167;22825 B08832.197;26682 B08832.170;26682 B08832.198;29000 B08832.171;33160 B08832.199;33304 B08832.174;33304 B08832.200;33931 B08832.175;22825 B08832.201;26682 B08832.178;26682 B08832.202;29000 B08832.179;33160 B08832.203;33304 B08832.182;33304 B08832.204;33931 B08832.183;30644 B08832.205;35670 B08832.186;35670 B08832.206;35880 B08832.187;36032 B08832.207;36093 B08832.190;36093 B08832.208;36139 B08832.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07559 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-532689) 8388608, degreeTerms% "07559 1;07561 -1;20030 -1;20272 -2;20688 -1;23644 -1;23773 -2;23954 -1;29697 -2;29819 -4;29987 -2;33160 -2;33304 -4;33931 -2;35908 -1;35959 -2;35997 -1;36032 -1;36093 -2;36139 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07561 B08832.192;20030 B08832.209;20272 B08832.164;20272 B08832.210;20688 B08832.165;23644 B08832.195;23773 B08832.166;23773 B08832.196;23954 B08832.167;29697 B08832.211;29819 B08832.172;29819 B08832.212;29987 B08832.173;33160 B08832.199;33304 B08832.174;33304 B08832.200;33931 B08832.175;29697 B08832.213;29819 B08832.180;29819 B08832.214;29987 B08832.181;33160 B08832.203;33304 B08832.182;33304 B08832.204;33931 B08832.183;35908 B08832.215;35959 B08832.188;35959 B08832.216;35997 B08832.189;36032 B08832.207;36093 B08832.190;36093 B08832.208;36139 B08832.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07559 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-137771) 33554432, degreeTerms% "07559 1;07560 -1;22492 -1;24853 -2;25359 -1;22825 -1;26682 -2;29000 -1;29697 -1;29819 -2;29987 -1;33160 -1;33304 -2;33931 -1;30309 -1;34904 -2;35193 -1;30644 -1;35670 -2;35880 -1;35908 -1;35959 -2;35997 -1;36032 -1;36093 -2;36139 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07560 B08832.217;22492 B08832.218;24853 B08832.168;24853 B08832.219;25359 B08832.169;22825 B08832.197;26682 B08832.170;26682 B08832.198;29000 B08832.171;29697 B08832.211;29819 B08832.172;29819 B08832.212;29987 B08832.173;33160 B08832.199;33304 B08832.174;33304 B08832.200;33931 B08832.175;30309 B08832.220;34904 B08832.184;34904 B08832.221;35193 B08832.185;30644 B08832.205;35670 B08832.186;35670 B08832.206;35880 B08832.187;35908 B08832.215;35959 B08832.188;35959 B08832.216;35997 B08832.189;36032 B08832.207;36093 B08832.190;36093 B08832.208;36139 B08832.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-137771) 33554432, degreeTerms% "07559 1;07560 -1;22492 -1;24853 -2;25359 -1;22825 -1;26682 -2;29000 -1;29697 -1;29819 -2;29987 -1;33160 -1;33304 -2;33931 -1;30309 -1;34904 -2;35193 -1;30644 -1;35670 -2;35880 -1;35908 -1;35959 -2;35997 -1;36032 -1;36093 -2;36139 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07564 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-914039) 33554432, degreeTerms% "07564 1;07569 -1;17111 -1;17542 -1;19940 -1;20471 -1;20135 -1;20486 -1;23776 -1;23965 -1;24895 -2;25438 -2;27944 -2;29368 -2;29109 -2;29385 -2;33385 -2;33944 -2;34934 -1;35202 -1;35692 -1;35918 -1;35898 -1;35953 -1;36198 -1;36240 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07569 B08832.258;17111 B08832.259;17542 B08832.260;19940 B08832.261;20471 B08832.262;20135 B08832.263;20486 B08832.264;23776 B08832.265;23965 B08832.266;24895 B08832.267;25438 B08832.268;27944 B08832.269;29368 B08832.270;29109 B08832.271;29385 B08832.272;33385 B08832.273;33944 B08832.274;24895 B08832.275;25438 B08832.276;27944 B08832.277;29368 B08832.278;29109 B08832.279;29385 B08832.280;33385 B08832.281;33944 B08832.282;34934 B08832.283;35202 B08832.284;35692 B08832.285;35918 B08832.286;35898 B08832.287;35953 B08832.288;36198 B08832.289;36240 B08832.290"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07564 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1970723991638398327212119527536608677) 12144133315005644969679264602004652032, degreeTerms% "07564 1;07568 -1;17128 -1;17542 -1;20155 -1;20471 -1;19947 -1;20486 -1;23791 -1;23965 -1;24921 -2;25438 -2;29092 -2;29368 -2;27952 -2;29385 -2;33412 -2;33944 -2;34948 -1;35202 -1;35881 -1;35918 -1;35719 -1;35953 -1;36209 -1;36240 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07568 B08832.258;17128 B08832.291;17542 B08832.260;20155 B08832.292;20471 B08832.262;19947 B08832.293;20486 B08832.264;23791 B08832.294;23965 B08832.266;24921 B08832.295;25438 B08832.268;29092 B08832.296;29368 B08832.270;27952 B08832.297;29385 B08832.272;33412 B08832.298;33944 B08832.274;24921 B08832.299;25438 B08832.276;29092 B08832.300;29368 B08832.278;27952 B08832.301;29385 B08832.280;33412 B08832.302;33944 B08832.282;34948 B08832.303;35202 B08832.284;35881 B08832.304;35918 B08832.286;35719 B08832.305;35953 B08832.288;36209 B08832.306;36240 B08832.290"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨956, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07564 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3867249) 33554432, degreeTerms% "07564 1;07567 -1;18982 -1;19940 -1;20155 -1;20471 -1;23648 -1;23776 -1;23791 -1;23965 -1;27773 -2;27944 -2;29092 -2;29368 -2;33305 -2;33385 -2;33412 -2;33944 -2;35671 -1;35692 -1;35881 -1;35918 -1;36154 -1;36198 -1;36209 -1;36240 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07567 B08832.258;18982 B08832.307;19940 B08832.261;20155 B08832.292;20471 B08832.262;23648 B08832.308;23776 B08832.265;23791 B08832.294;23965 B08832.266;27773 B08832.309;27944 B08832.269;29092 B08832.296;29368 B08832.270;33305 B08832.310;33385 B08832.273;33412 B08832.298;33944 B08832.274;27773 B08832.311;27944 B08832.277;29092 B08832.300;29368 B08832.278;33305 B08832.312;33385 B08832.281;33412 B08832.302;33944 B08832.282;35671 B08832.313;35692 B08832.285;35881 B08832.304;35918 B08832.286;36154 B08832.314;36198 B08832.289;36209 B08832.306;36240 B08832.290"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09008
end
