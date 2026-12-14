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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows07872
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07936

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03318 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-207311) 16777216, degreeTerms% "03318 1;03319 -1;12040 -1;13150 -1;13211 -1;14547 -1;13989 -2;14905 -2;14925 -2;15277 -2;15439 -1;15532 -1;15544 -1;15721 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03319 B07872.104;12040 B07872.134;13150 B07872.125;13211 B07872.113;14547 B07872.114;13989 B07872.132;14905 B07872.126;14925 B07872.115;15277 B07872.116;13989 B07872.135;14905 B07872.127;14925 B07872.117;15277 B07872.118;15439 B07872.133;15532 B07872.128;15544 B07872.119;15721 B07872.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06824 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1134559) 33554432, degreeTerms% "06824 1;06829 -1;16643 -1;17420 -1;18795 -2;19847 -2;23121 -1;23450 -1;22436 -1;24432 -1;26385 -2;27241 -2;30713 -1;31249 -1;25273 -1;25532 -1;28846 -2;29574 -2;31596 -1;31994 -1;32478 -1;33029 -1;33756 -2;34303 -2;34534 -1;34645 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06829 B07872.121;16643 B07872.136;17420 B07872.137;18795 B07872.138;19847 B07872.139;18795 B07872.140;19847 B07872.141;23121 B07872.142;23450 B07872.143;22436 B07872.144;24432 B07872.145;26385 B07872.146;27241 B07872.147;26385 B07872.148;27241 B07872.149;30713 B07872.150;31249 B07872.151;25273 B07872.152;25532 B07872.153;28846 B07872.154;29574 B07872.155;28846 B07872.156;29574 B07872.157;31596 B07872.158;31994 B07872.159;32478 B07872.160;33029 B07872.161;33756 B07872.162;34303 B07872.163;33756 B07872.164;34303 B07872.165;34534 B07872.166;34645 B07872.167"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06824 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-230201) 67108864, degreeTerms% "06824 1;06828 -1;17256 -1;17420 -1;19663 -2;19847 -2;23372 -1;23450 -1;24365 -1;24432 -1;27120 -2;27241 -2;31187 -1;31249 -1;25454 -1;25532 -1;29417 -2;29574 -2;31932 -1;31994 -1;32960 -1;33029 -1;34198 -2;34303 -2;34595 -1;34645 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06828 B07872.121;17256 B07872.168;17420 B07872.137;19663 B07872.169;19847 B07872.139;19663 B07872.170;19847 B07872.141;23372 B07872.171;23450 B07872.143;24365 B07872.172;24432 B07872.145;27120 B07872.173;27241 B07872.147;27120 B07872.174;27241 B07872.149;31187 B07872.175;31249 B07872.151;25454 B07872.176;25532 B07872.153;29417 B07872.177;29574 B07872.155;29417 B07872.178;29574 B07872.157;31932 B07872.179;31994 B07872.159;32960 B07872.180;33029 B07872.161;34198 B07872.181;34303 B07872.163;34198 B07872.182;34303 B07872.165;34595 B07872.183;34645 B07872.167"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06824 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-36267) 4194304, degreeTerms% "06824 1;06827 -1;18569 -1;18795 -1;19663 -1;19847 -1;22845 -1;23121 -1;23372 -1;23450 -1;26228 -1;26385 -1;27120 -1;27241 -1;30661 -1;30713 -1;31187 -1;31249 -1;28713 -1;28846 -1;29417 -1;29574 -1;31544 -1;31596 -1;31932 -1;31994 -1;33665 -1;33756 -1;34198 -1;34303 -1;34462 -1;34534 -1;34595 -1;34645 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06827 B07872.184;18569 B07872.185;18795 B07872.138;19663 B07872.169;19847 B07872.139;22845 B07872.186;23121 B07872.142;23372 B07872.171;23450 B07872.143;26228 B07872.187;26385 B07872.146;27120 B07872.173;27241 B07872.147;30661 B07872.188;30713 B07872.150;31187 B07872.175;31249 B07872.151;28713 B07872.189;28846 B07872.154;29417 B07872.177;29574 B07872.155;31544 B07872.190;31596 B07872.158;31932 B07872.179;31994 B07872.159;33665 B07872.191;33756 B07872.162;34198 B07872.181;34303 B07872.163;34462 B07872.192;34534 B07872.166;34595 B07872.183;34645 B07872.167"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-36267) 4194304, degreeTerms% "06824 1;06827 -1;18569 -1;18795 -1;19663 -1;19847 -1;22845 -1;23121 -1;23372 -1;23450 -1;26228 -1;26385 -1;27120 -1;27241 -1;30661 -1;30713 -1;31187 -1;31249 -1;28713 -1;28846 -1;29417 -1;29574 -1;31544 -1;31596 -1;31932 -1;31994 -1;33665 -1;33756 -1;34198 -1;34303 -1;34462 -1;34534 -1;34595 -1;34645 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06824 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-432541) 67108864, degreeTerms% "06824 1;06826 -1;21990 -1;22436 -1;24365 -1;24432 -1;26228 -2;26385 -2;27120 -2;27241 -2;30661 -1;30713 -1;31187 -1;31249 -1;32420 -1;32478 -1;32960 -1;33029 -1;33665 -2;33756 -2;34198 -2;34303 -2;34462 -1;34534 -1;34595 -1;34645 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06826 B07872.121;21990 B07872.193;22436 B07872.144;24365 B07872.172;24432 B07872.145;26228 B07872.187;26385 B07872.146;27120 B07872.173;27241 B07872.147;26228 B07872.194;26385 B07872.148;27120 B07872.174;27241 B07872.149;30661 B07872.188;30713 B07872.150;31187 B07872.175;31249 B07872.151;32420 B07872.195;32478 B07872.160;32960 B07872.180;33029 B07872.161;33665 B07872.191;33756 B07872.162;34198 B07872.181;34303 B07872.163;33665 B07872.196;33756 B07872.164;34198 B07872.182;34303 B07872.165;34462 B07872.192;34534 B07872.166;34595 B07872.183;34645 B07872.167"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06824 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-288429) 33554432, degreeTerms% "06824 1;06825 -1;25089 -1;25273 -1;25454 -1;25532 -1;28713 -2;28846 -2;29417 -2;29574 -2;31544 -1;31596 -1;31932 -1;31994 -1;32420 -1;32478 -1;32960 -1;33029 -1;33665 -2;33756 -2;34198 -2;34303 -2;34462 -1;34534 -1;34595 -1;34645 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06825 B07872.121;25089 B07872.197;25273 B07872.152;25454 B07872.176;25532 B07872.153;28713 B07872.189;28846 B07872.154;29417 B07872.177;29574 B07872.155;28713 B07872.198;28846 B07872.156;29417 B07872.178;29574 B07872.157;31544 B07872.190;31596 B07872.158;31932 B07872.179;31994 B07872.159;32420 B07872.195;32478 B07872.160;32960 B07872.180;33029 B07872.161;33665 B07872.191;33756 B07872.162;34198 B07872.181;34303 B07872.163;33665 B07872.196;33756 B07872.164;34198 B07872.182;34303 B07872.165;34462 B07872.192;34534 B07872.166;34595 B07872.183;34645 B07872.167"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06830 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (132009) 16777216, degreeTerms% "06830 1;06835 -1;16644 -1;17421 -1;18796 -2;19848 -2;23122 -1;23451 -1;22447 -1;24433 -1;26387 -2;27242 -2;30714 -1;31250 -1;25271 -1;25531 -1;28845 -2;29573 -2;31595 -1;31993 -1;32479 -1;33030 -1;33757 -2;34304 -2;34535 -1;34646 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06835 B07872.121;16644 B07872.136;17421 B07872.137;18796 B07872.138;19848 B07872.139;18796 B07872.140;19848 B07872.141;23122 B07872.142;23451 B07872.143;22447 B07872.144;24433 B07872.145;26387 B07872.146;27242 B07872.147;26387 B07872.148;27242 B07872.149;30714 B07872.150;31250 B07872.151;25271 B07872.152;25531 B07872.153;28845 B07872.154;29573 B07872.155;28845 B07872.156;29573 B07872.157;31595 B07872.158;31993 B07872.159;32479 B07872.160;33030 B07872.161;33757 B07872.162;34304 B07872.163;33757 B07872.164;34304 B07872.165;34535 B07872.166;34646 B07872.167"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06830 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-30713) 8388608, degreeTerms% "06830 1;06834 -1;17257 -1;17421 -1;19664 -2;19848 -2;23373 -1;23451 -1;24367 -1;24433 -1;27122 -2;27242 -2;31188 -1;31250 -1;25453 -1;25531 -1;29416 -2;29573 -2;31931 -1;31993 -1;32961 -1;33030 -1;34199 -2;34304 -2;34596 -1;34646 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06834 B07872.121;17257 B07872.168;17421 B07872.137;19664 B07872.169;19848 B07872.139;19664 B07872.170;19848 B07872.141;23373 B07872.171;23451 B07872.143;24367 B07872.172;24433 B07872.145;27122 B07872.173;27242 B07872.147;27122 B07872.174;27242 B07872.149;31188 B07872.175;31250 B07872.151;25453 B07872.176;25531 B07872.153;29416 B07872.177;29573 B07872.155;29416 B07872.178;29573 B07872.157;31931 B07872.179;31993 B07872.159;32961 B07872.180;33030 B07872.161;34199 B07872.181;34304 B07872.163;34199 B07872.182;34304 B07872.165;34596 B07872.183;34646 B07872.167"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06830 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-306147) 67108864, degreeTerms% "06830 1;06833 -1;18570 -1;18796 -1;19664 -1;19848 -1;22846 -1;23122 -1;23373 -1;23451 -1;26230 -1;26387 -1;27122 -1;27242 -1;30662 -1;30714 -1;31188 -1;31250 -1;28712 -1;28845 -1;29416 -1;29573 -1;31543 -1;31595 -1;31931 -1;31993 -1;33666 -1;33757 -1;34199 -1;34304 -1;34463 -1;34535 -1;34596 -1;34646 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06833 B07872.184;18570 B07872.185;18796 B07872.138;19664 B07872.169;19848 B07872.139;22846 B07872.186;23122 B07872.142;23373 B07872.171;23451 B07872.143;26230 B07872.187;26387 B07872.146;27122 B07872.173;27242 B07872.147;30662 B07872.188;30714 B07872.150;31188 B07872.175;31250 B07872.151;28712 B07872.189;28845 B07872.154;29416 B07872.177;29573 B07872.155;31543 B07872.190;31595 B07872.158;31931 B07872.179;31993 B07872.159;33666 B07872.191;33757 B07872.162;34199 B07872.181;34304 B07872.163;34463 B07872.192;34535 B07872.166;34596 B07872.183;34646 B07872.167"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-306147) 67108864, degreeTerms% "06830 1;06833 -1;18570 -1;18796 -1;19664 -1;19848 -1;22846 -1;23122 -1;23373 -1;23451 -1;26230 -1;26387 -1;27122 -1;27242 -1;30662 -1;30714 -1;31188 -1;31250 -1;28712 -1;28845 -1;29416 -1;29573 -1;31543 -1;31595 -1;31931 -1;31993 -1;33666 -1;33757 -1;34199 -1;34304 -1;34463 -1;34535 -1;34596 -1;34646 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06830 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (7967) 67108864, degreeTerms% "06830 1;06832 -1;21999 -1;22447 -1;24367 -1;24433 -1;26230 -2;26387 -2;27122 -2;27242 -2;30662 -1;30714 -1;31188 -1;31250 -1;32421 -1;32479 -1;32961 -1;33030 -1;33666 -2;33757 -2;34199 -2;34304 -2;34463 -1;34535 -1;34596 -1;34646 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06832 B07872.121;21999 B07872.193;22447 B07872.144;24367 B07872.172;24433 B07872.145;26230 B07872.187;26387 B07872.146;27122 B07872.173;27242 B07872.147;26230 B07872.194;26387 B07872.148;27122 B07872.174;27242 B07872.149;30662 B07872.188;30714 B07872.150;31188 B07872.175;31250 B07872.151;32421 B07872.195;32479 B07872.160;32961 B07872.180;33030 B07872.161;33666 B07872.191;33757 B07872.162;34199 B07872.181;34304 B07872.163;33666 B07872.196;33757 B07872.164;34199 B07872.182;34304 B07872.165;34463 B07872.192;34535 B07872.166;34596 B07872.183;34646 B07872.167"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06830 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-474009) 67108864, degreeTerms% "06830 1;06831 -1;25087 -1;25271 -1;25453 -1;25531 -1;28712 -2;28845 -2;29416 -2;29573 -2;31543 -1;31595 -1;31931 -1;31993 -1;32421 -1;32479 -1;32961 -1;33030 -1;33666 -2;33757 -2;34199 -2;34304 -2;34463 -1;34535 -1;34596 -1;34646 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06831 B07872.121;25087 B07872.197;25271 B07872.152;25453 B07872.176;25531 B07872.153;28712 B07872.189;28845 B07872.154;29416 B07872.177;29573 B07872.155;28712 B07872.198;28845 B07872.156;29416 B07872.178;29573 B07872.157;31543 B07872.190;31595 B07872.158;31931 B07872.179;31993 B07872.159;32421 B07872.195;32479 B07872.160;32961 B07872.180;33030 B07872.161;33666 B07872.191;33757 B07872.162;34199 B07872.181;34304 B07872.163;33666 B07872.196;33757 B07872.164;34199 B07872.182;34304 B07872.165;34463 B07872.192;34535 B07872.166;34596 B07872.183;34646 B07872.167"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03296 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-35645) 4194304, degreeTerms% "03296 1;03300 -1;06842 -1;08145 -1;10765 -1;11615 -1;10772 -1;11622 -1;14082 -1;14407 -1;13226 -1;14546 -1;14919 -1;15269 -1;14933 -1;15276 -1;15539 -1;15714 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03300 B07872.104;06842 B07872.105;08145 B07872.106;10765 B07872.107;11615 B07872.108;10772 B07872.109;11622 B07872.110;14082 B07872.111;14407 B07872.112;13226 B07872.113;14546 B07872.199;14919 B07872.115;15269 B07872.116;14933 B07872.117;15276 B07872.200;15539 B07872.119;15714 B07872.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03296 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-21331) 67108864, degreeTerms% "03296 1;03305 -1;06822 -1;08145 -1;10736 -1;11615 -1;10743 -1;11622 -1;14062 -1;14407 -1;13199 -1;14546 -1;14890 -1;15269 -1;14911 -1;15276 -1;15525 -1;15714 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03305 B07872.104;06822 B07872.121;08145 B07872.106;10736 B07872.205;11615 B07872.108;10743 B07872.123;11622 B07872.110;14062 B07872.124;14407 B07872.112;13199 B07872.125;14546 B07872.199;14890 B07872.206;15269 B07872.116;14911 B07872.127;15276 B07872.200;15525 B07872.128;15714 B07872.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03296 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-27115) 67108864, degreeTerms% "03296 1;03299 -1;08939 -1;10765 -1;10736 -1;11615 -1;13399 -1;14082 -1;14062 -1;14407 -1;13877 -1;14919 -1;14890 -1;15269 -1;15432 -1;15539 -1;15525 -1;15714 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03299 B07872.104;08939 B07872.130;10736 B07872.205;10765 B07872.107;11615 B07872.108;13399 B07872.131;14062 B07872.124;14082 B07872.111;14407 B07872.112;13877 B07872.132;14890 B07872.206;14919 B07872.115;15269 B07872.116;15432 B07872.133;15525 B07872.128;15539 B07872.119;15714 B07872.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07952

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03296 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-56479) 16777216, degreeTerms% "03296 1;03298 -1;09038 -1;10772 -1;10743 -1;11622 -1;13399 -1;14082 -1;14062 -1;14407 -1;14034 -1;14933 -1;14911 -1;15276 -1;15432 -1;15539 -1;15525 -1;15714 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03298 B07872.104;09038 B07872.201;10743 B07872.123;10772 B07872.109;11622 B07872.110;13399 B07872.131;14062 B07872.124;14082 B07872.111;14407 B07872.112;14034 B07872.135;14911 B07872.127;14933 B07872.117;15276 B07872.200;15432 B07872.133;15525 B07872.128;15539 B07872.119;15714 B07872.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03296 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-28289) 67108864, degreeTerms% "03296 1;03297 -1;12093 -1;13226 -1;13199 -1;14546 -1;13877 -1;14919 -1;14890 -1;15269 -1;14034 -1;14933 -1;14911 -1;15276 -1;15432 -1;15539 -1;15525 -1;15714 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03297 B07872.104;12093 B07872.134;13199 B07872.125;13226 B07872.113;14546 B07872.199;13877 B07872.132;14890 B07872.206;14919 B07872.115;15269 B07872.116;14034 B07872.135;14911 B07872.127;14933 B07872.117;15276 B07872.200;15432 B07872.133;15525 B07872.128;15539 B07872.119;15714 B07872.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-70887) 33554432, degreeTerms% "06836 1;06842 -1;16645 -1;17422 -1;18797 -1;19849 -1;18798 -1;19850 -1;23123 -1;23452 -1;22450 -1;24434 -1;26388 -1;27243 -1;26390 -1;27244 -1;30715 -1;31252 -1;25274 -1;25534 -1;28847 -1;29576 -1;28848 -1;29577 -1;31597 -1;31996 -1;32482 -1;33034 -1;33761 -1;34309 -1;33762 -1;34310 -1;34539 -1;34651 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06842 B07872.121;16645 B07872.136;17422 B07872.137;18797 B07872.138;19849 B07872.139;18798 B07872.140;19850 B07872.141;23123 B07872.142;23452 B07872.143;22450 B07872.144;24434 B07872.202;26388 B07872.146;27243 B07872.147;26390 B07872.148;27244 B07872.203;30715 B07872.150;31252 B07872.151;25274 B07872.152;25534 B07872.153;28847 B07872.154;29576 B07872.155;28848 B07872.156;29577 B07872.157;31597 B07872.158;31996 B07872.159;32482 B07872.160;33034 B07872.161;33761 B07872.162;34309 B07872.163;33762 B07872.164;34310 B07872.165;34539 B07872.166;34651 B07872.167"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-219469) 67108864, degreeTerms% "06836 1;06841 -1;17255 -1;17422 -1;19665 -1;19849 -1;19666 -1;19850 -1;23374 -1;23452 -1;24369 -1;24434 -1;27123 -1;27243 -1;27126 -1;27244 -1;31190 -1;31252 -1;25452 -1;25534 -1;29419 -1;29576 -1;29420 -1;29577 -1;31934 -1;31996 -1;32965 -1;33034 -1;34204 -1;34309 -1;34205 -1;34310 -1;34601 -1;34651 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06841 B07872.121;17255 B07872.207;17422 B07872.137;19665 B07872.169;19849 B07872.139;19666 B07872.170;19850 B07872.141;23374 B07872.171;23452 B07872.143;24369 B07872.172;24434 B07872.202;27123 B07872.173;27243 B07872.147;27126 B07872.174;27244 B07872.203;31190 B07872.175;31252 B07872.151;25452 B07872.208;25534 B07872.153;29419 B07872.177;29576 B07872.155;29420 B07872.178;29577 B07872.157;31934 B07872.179;31996 B07872.159;32965 B07872.180;33034 B07872.161;34204 B07872.181;34309 B07872.163;34205 B07872.182;34310 B07872.165;34601 B07872.183;34651 B07872.167"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (266661) 67108864, degreeTerms% "06836 1;06840 -1;18571 -1;18797 -1;19665 -1;19849 -1;22847 -1;23123 -1;23374 -1;23452 -1;26231 -1;26388 -1;27123 -1;27243 -1;30663 -1;30715 -1;31190 -1;31252 -1;28714 -1;28847 -1;29419 -1;29576 -1;31545 -1;31597 -1;31934 -1;31996 -1;33670 -1;33761 -1;34204 -1;34309 -1;34467 -1;34539 -1;34601 -1;34651 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06840 B07872.121;18571 B07872.185;18797 B07872.138;19665 B07872.169;19849 B07872.139;22847 B07872.186;23123 B07872.142;23374 B07872.171;23452 B07872.143;26231 B07872.187;26388 B07872.146;27123 B07872.173;27243 B07872.147;30663 B07872.188;30715 B07872.150;31190 B07872.175;31252 B07872.151;28714 B07872.189;28847 B07872.154;29419 B07872.177;29576 B07872.155;31545 B07872.190;31597 B07872.158;31934 B07872.179;31996 B07872.159;33670 B07872.191;33761 B07872.162;34204 B07872.181;34309 B07872.163;34467 B07872.192;34539 B07872.166;34601 B07872.183;34651 B07872.167"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-200911) 16777216, degreeTerms% "06836 1;06839 -1;18574 -1;18798 -1;19666 -1;19850 -1;22847 -1;23123 -1;23374 -1;23452 -1;26235 -1;26390 -1;27126 -1;27244 -1;30663 -1;30715 -1;31190 -1;31252 -1;28715 -1;28848 -1;29420 -1;29577 -1;31545 -1;31597 -1;31934 -1;31996 -1;33671 -1;33762 -1;34205 -1;34310 -1;34467 -1;34539 -1;34601 -1;34651 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06839 B07872.121;18574 B07872.204;18798 B07872.140;19666 B07872.170;19850 B07872.141;22847 B07872.186;23123 B07872.142;23374 B07872.171;23452 B07872.143;26235 B07872.194;26390 B07872.148;27126 B07872.174;27244 B07872.203;30663 B07872.188;30715 B07872.150;31190 B07872.175;31252 B07872.151;28715 B07872.198;28848 B07872.156;29420 B07872.178;29577 B07872.157;31545 B07872.190;31597 B07872.158;31934 B07872.179;31996 B07872.159;33671 B07872.196;33762 B07872.164;34205 B07872.182;34310 B07872.165;34467 B07872.192;34539 B07872.166;34601 B07872.183;34651 B07872.167"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-558901) 33554432, degreeTerms% "06836 1;06838 -1;22002 -1;22450 -1;24369 -1;24434 -1;26231 -1;26388 -1;27123 -1;27243 -1;26235 -1;26390 -1;27126 -1;27244 -1;30663 -1;30715 -1;31190 -1;31252 -1;32424 -1;32482 -1;32965 -1;33034 -1;33670 -1;33761 -1;34204 -1;34309 -1;33671 -1;33762 -1;34205 -1;34310 -1;34467 -1;34539 -1;34601 -1;34651 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06838 B07872.121;22002 B07872.193;22450 B07872.144;24369 B07872.172;24434 B07872.202;26231 B07872.187;26388 B07872.146;27123 B07872.173;27243 B07872.147;26235 B07872.194;26390 B07872.148;27126 B07872.174;27244 B07872.203;30663 B07872.188;30715 B07872.150;31190 B07872.175;31252 B07872.151;32424 B07872.195;32482 B07872.160;32965 B07872.180;33034 B07872.161;33670 B07872.191;33761 B07872.162;34204 B07872.181;34309 B07872.163;33671 B07872.196;33762 B07872.164;34205 B07872.182;34310 B07872.165;34467 B07872.192;34539 B07872.166;34601 B07872.183;34651 B07872.167"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-313737) 33554432, degreeTerms% "06836 1;06837 -1;25090 -1;25274 -1;25452 -1;25534 -1;28714 -1;28847 -1;29419 -1;29576 -1;28715 -1;28848 -1;29420 -1;29577 -1;31545 -1;31597 -1;31934 -1;31996 -1;32424 -1;32482 -1;32965 -1;33034 -1;33670 -1;33761 -1;34204 -1;34309 -1;33671 -1;33762 -1;34205 -1;34310 -1;34467 -1;34539 -1;34601 -1;34651 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06837 B07872.121;25090 B07872.197;25274 B07872.152;25452 B07872.208;25534 B07872.153;28714 B07872.189;28847 B07872.154;29419 B07872.177;29576 B07872.155;28715 B07872.198;28848 B07872.156;29420 B07872.178;29577 B07872.157;31545 B07872.190;31597 B07872.158;31934 B07872.179;31996 B07872.159;32424 B07872.195;32482 B07872.160;32965 B07872.180;33034 B07872.161;33670 B07872.191;33761 B07872.162;34204 B07872.181;34309 B07872.163;33671 B07872.196;33762 B07872.164;34205 B07872.182;34310 B07872.165;34467 B07872.192;34539 B07872.166;34601 B07872.183;34651 B07872.167"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03314 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-310767) 33554432, degreeTerms% "03314 1;03317 -1;06848 -1;08151 -1;10779 -2;11628 -2;14088 -1;14412 -1;13213 -1;14546 -1;14926 -2;15276 -2;15545 -1;15720 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03317 B07872.104;06848 B07872.105;08151 B07872.106;10779 B07872.107;11628 B07872.108;10779 B07872.109;11628 B07872.110;14088 B07872.111;14412 B07872.112;13213 B07872.113;14546 B07872.114;14926 B07872.115;15276 B07872.116;14926 B07872.117;15276 B07872.118;15545 B07872.119;15720 B07872.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03314 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-409479) 67108864, degreeTerms% "03314 1;03321 -1;06828 -1;08151 -1;10757 -2;11628 -2;14074 -1;14412 -1;13148 -1;14546 -1;14904 -2;15276 -2;15531 -1;15720 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03321 B07872.104;06828 B07872.121;08151 B07872.106;10757 B07872.122;11628 B07872.108;10757 B07872.123;11628 B07872.110;14074 B07872.124;14412 B07872.112;13148 B07872.125;14546 B07872.114;14904 B07872.126;15276 B07872.116;14904 B07872.127;15276 B07872.118;15531 B07872.128;15720 B07872.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03314 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-557327) 67108864, degreeTerms% "03314 1;03316 -1;09045 -1;10779 -1;10757 -1;11628 -1;13405 -1;14088 -1;14074 -1;14412 -1;13988 -1;14926 -1;14904 -1;15276 -1;15438 -1;15545 -1;15531 -1;15720 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03316 B07872.129;09045 B07872.130;10757 B07872.122;10779 B07872.107;11628 B07872.108;13405 B07872.131;14074 B07872.124;14088 B07872.111;14412 B07872.112;13988 B07872.132;14904 B07872.126;14926 B07872.115;15276 B07872.116;15438 B07872.133;15531 B07872.128;15545 B07872.119;15720 B07872.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-557327) 67108864, degreeTerms% "03314 1;03316 -1;09045 -1;10779 -1;10757 -1;11628 -1;13405 -1;14088 -1;14074 -1;14412 -1;13988 -1;14926 -1;14904 -1;15276 -1;15438 -1;15545 -1;15531 -1;15720 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03314 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1096223) 67108864, degreeTerms% "03314 1;03315 -1;12039 -1;13213 -1;13148 -1;14546 -1;13988 -2;14926 -2;14904 -2;15276 -2;15438 -1;15545 -1;15531 -1;15720 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03315 B07872.104;12039 B07872.134;13148 B07872.125;13213 B07872.113;14546 B07872.114;13988 B07872.132;14904 B07872.126;14926 B07872.115;15276 B07872.116;13988 B07872.135;14904 B07872.127;14926 B07872.117;15276 B07872.118;15438 B07872.133;15531 B07872.128;15545 B07872.119;15720 B07872.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-823375) 67108864, degreeTerms% "06843 1;06848 -1;16646 -1;17423 -1;18799 -2;19851 -2;23124 -1;23453 -1;22448 -1;24434 -1;26389 -2;27244 -2;30716 -1;31253 -1;25275 -1;25535 -1;28849 -2;29578 -2;31598 -1;31997 -1;32483 -1;33035 -1;33763 -2;34311 -2;34540 -1;34652 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06848 B07872.121;16646 B07872.136;17423 B07872.137;18799 B07872.138;19851 B07872.139;18799 B07872.140;19851 B07872.141;23124 B07872.142;23453 B07872.143;22448 B07872.144;24434 B07872.145;26389 B07872.146;27244 B07872.147;26389 B07872.148;27244 B07872.149;30716 B07872.150;31253 B07872.151;25275 B07872.152;25535 B07872.153;28849 B07872.154;29578 B07872.155;28849 B07872.156;29578 B07872.157;31598 B07872.158;31997 B07872.159;32483 B07872.160;33035 B07872.161;33763 B07872.162;34311 B07872.163;33763 B07872.164;34311 B07872.165;34540 B07872.166;34652 B07872.167"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (143341) 67108864, degreeTerms% "06843 1;06847 -1;17256 -1;17423 -1;19668 -2;19851 -2;23376 -1;23453 -1;24368 -1;24434 -1;27125 -2;27244 -2;31191 -1;31253 -1;25454 -1;25535 -1;29421 -2;29578 -2;31935 -1;31997 -1;32966 -1;33035 -1;34206 -2;34311 -2;34602 -1;34652 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06847 B07872.121;17256 B07872.207;17423 B07872.137;19668 B07872.169;19851 B07872.139;19668 B07872.170;19851 B07872.141;23376 B07872.171;23453 B07872.143;24368 B07872.172;24434 B07872.145;27125 B07872.173;27244 B07872.147;27125 B07872.174;27244 B07872.149;31191 B07872.175;31253 B07872.151;25454 B07872.208;25535 B07872.153;29421 B07872.177;29578 B07872.155;29421 B07872.178;29578 B07872.157;31935 B07872.179;31997 B07872.159;32966 B07872.180;33035 B07872.161;34206 B07872.181;34311 B07872.163;34206 B07872.182;34311 B07872.165;34602 B07872.183;34652 B07872.167"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (120471) 67108864, degreeTerms% "06843 1;06846 -1;18575 -1;18799 -1;19668 -1;19851 -1;22848 -1;23124 -1;23376 -1;23453 -1;26234 -1;26389 -1;27125 -1;27244 -1;30664 -1;30716 -1;31191 -1;31253 -1;28716 -1;28849 -1;29421 -1;29578 -1;31546 -1;31598 -1;31935 -1;31997 -1;33672 -1;33763 -1;34206 -1;34311 -1;34468 -1;34540 -1;34602 -1;34652 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06846 B07872.184;18575 B07872.185;18799 B07872.138;19668 B07872.169;19851 B07872.139;22848 B07872.186;23124 B07872.142;23376 B07872.171;23453 B07872.143;26234 B07872.187;26389 B07872.146;27125 B07872.173;27244 B07872.147;30664 B07872.188;30716 B07872.150;31191 B07872.175;31253 B07872.151;28716 B07872.189;28849 B07872.154;29421 B07872.177;29578 B07872.155;31546 B07872.190;31598 B07872.158;31935 B07872.179;31997 B07872.159;33672 B07872.191;33763 B07872.162;34206 B07872.181;34311 B07872.163;34468 B07872.192;34540 B07872.166;34602 B07872.183;34652 B07872.167"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (120471) 67108864, degreeTerms% "06843 1;06846 -1;18575 -1;18799 -1;19668 -1;19851 -1;22848 -1;23124 -1;23376 -1;23453 -1;26234 -1;26389 -1;27125 -1;27244 -1;30664 -1;30716 -1;31191 -1;31253 -1;28716 -1;28849 -1;29421 -1;29578 -1;31546 -1;31598 -1;31935 -1;31997 -1;33672 -1;33763 -1;34206 -1;34311 -1;34468 -1;34540 -1;34602 -1;34652 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06846 B07872.184;18575 B07872.185;18799 B07872.138;19668 B07872.169;19851 B07872.139;22848 B07872.186;23124 B07872.142;23376 B07872.171;23453 B07872.143;26234 B07872.187;26389 B07872.146;27125 B07872.173;27244 B07872.147;30664 B07872.188;30716 B07872.150;31191 B07872.175;31253 B07872.151;28716 B07872.189;28849 B07872.154;29421 B07872.177;29578 B07872.155;31546 B07872.190;31598 B07872.158;31935 B07872.179;31997 B07872.159;33672 B07872.191;33763 B07872.162;34206 B07872.181;34311 B07872.163;34468 B07872.192;34540 B07872.166;34602 B07872.183;34652 B07872.167"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (445987) 67108864, degreeTerms% "06843 1;06845 -1;22000 -1;22448 -1;24368 -1;24434 -1;26234 -2;26389 -2;27125 -2;27244 -2;30664 -1;30716 -1;31191 -1;31253 -1;32425 -1;32483 -1;32966 -1;33035 -1;33672 -2;33763 -2;34206 -2;34311 -2;34468 -1;34540 -1;34602 -1;34652 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06845 B07872.121;22000 B07872.193;22448 B07872.144;24368 B07872.172;24434 B07872.145;26234 B07872.187;26389 B07872.146;27125 B07872.173;27244 B07872.147;26234 B07872.194;26389 B07872.148;27125 B07872.174;27244 B07872.149;30664 B07872.188;30716 B07872.150;31191 B07872.175;31253 B07872.151;32425 B07872.195;32483 B07872.160;32966 B07872.180;33035 B07872.161;33672 B07872.191;33763 B07872.162;34206 B07872.181;34311 B07872.163;33672 B07872.196;33763 B07872.164;34206 B07872.182;34311 B07872.165;34468 B07872.192;34540 B07872.166;34602 B07872.183;34652 B07872.167"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1068057) 67108864, degreeTerms% "06843 1;06844 -1;25091 -1;25275 -1;25454 -1;25535 -1;28716 -2;28849 -2;29421 -2;29578 -2;31546 -1;31598 -1;31935 -1;31997 -1;32425 -1;32483 -1;32966 -1;33035 -1;33672 -2;33763 -2;34206 -2;34311 -2;34468 -1;34540 -1;34602 -1;34652 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06844 B07872.121;25091 B07872.197;25275 B07872.152;25454 B07872.208;25535 B07872.153;28716 B07872.189;28849 B07872.154;29421 B07872.177;29578 B07872.155;28716 B07872.198;28849 B07872.156;29421 B07872.178;29578 B07872.157;31546 B07872.190;31598 B07872.158;31935 B07872.179;31997 B07872.159;32425 B07872.195;32483 B07872.160;32966 B07872.180;33035 B07872.161;33672 B07872.191;33763 B07872.162;34206 B07872.181;34311 B07872.163;33672 B07872.196;33763 B07872.164;34206 B07872.182;34311 B07872.165;34468 B07872.192;34540 B07872.166;34602 B07872.183;34652 B07872.167"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03330 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-29641) 2097152, degreeTerms% "03330 1;03333 -1;06854 -1;08156 -1;10786 -2;11635 -2;14094 -1;14418 -1;13232 -1;14551 -1;14947 -2;15287 -2;15564 -1;15737 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03333 B07872.104;06854 B07872.105;08156 B07872.106;10786 B07872.107;11635 B07872.108;10786 B07872.109;11635 B07872.110;14094 B07872.111;14418 B07872.112;13232 B07872.113;14551 B07872.199;14947 B07872.115;15287 B07872.116;14947 B07872.117;15287 B07872.118;15564 B07872.119;15737 B07872.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03330 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-971207) 67108864, degreeTerms% "03330 1;03334 -1;06853 -1;08156 -1;10785 -2;11635 -2;14093 -1;14418 -1;13230 -1;14551 -1;14946 -2;15287 -2;15563 -1;15737 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03334 B07872.104;06853 B07872.121;08156 B07872.106;10785 B07872.122;11635 B07872.108;10785 B07872.123;11635 B07872.110;14093 B07872.124;14418 B07872.112;13230 B07872.125;14551 B07872.199;14946 B07872.126;15287 B07872.116;14946 B07872.127;15287 B07872.118;15563 B07872.128;15737 B07872.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03330 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-561435) 67108864, degreeTerms% "03330 1;03332 -1;08986 -1;10786 -1;10785 -1;11635 -1;13409 -1;14094 -1;14093 -1;14418 -1;13923 -1;14947 -1;14946 -1;15287 -1;15453 -1;15564 -1;15563 -1;15737 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03332 B07872.129;08986 B07872.130;10785 B07872.122;10786 B07872.107;11635 B07872.108;13409 B07872.209;14093 B07872.124;14094 B07872.111;14418 B07872.112;13923 B07872.132;14946 B07872.126;14947 B07872.115;15287 B07872.116;15453 B07872.210;15563 B07872.128;15564 B07872.119;15737 B07872.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-561435) 67108864, degreeTerms% "03330 1;03332 -1;08986 -1;10786 -1;10785 -1;11635 -1;13409 -1;14094 -1;14093 -1;14418 -1;13923 -1;14947 -1;14946 -1;15287 -1;15453 -1;15564 -1;15563 -1;15737 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03330 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-58601) 16777216, degreeTerms% "03330 1;03331 -1;12099 -1;13232 -1;13230 -1;14551 -1;13923 -2;14947 -2;14946 -2;15287 -2;15453 -1;15564 -1;15563 -1;15737 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03331 B07872.104;12099 B07872.134;13230 B07872.125;13232 B07872.113;14551 B07872.199;13923 B07872.132;14946 B07872.126;14947 B07872.115;15287 B07872.116;13923 B07872.135;14946 B07872.127;14947 B07872.117;15287 B07872.118;15453 B07872.210;15563 B07872.128;15564 B07872.119;15737 B07872.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06849 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (253323) 67108864, degreeTerms% "06849 1;06854 -1;16647 -1;17424 -1;18800 -2;19852 -2;23125 -1;23454 -1;22451 -1;24435 -1;26392 -2;27246 -2;30719 -1;31256 -1;25277 -1;25537 -1;28852 -2;29581 -2;31601 -1;32000 -1;32484 -1;33036 -1;33764 -2;34312 -2;34541 -1;34653 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06854 B07872.121;16647 B07872.136;17424 B07872.137;18800 B07872.138;19852 B07872.139;18800 B07872.140;19852 B07872.141;23125 B07872.142;23454 B07872.143;22451 B07872.144;24435 B07872.202;26392 B07872.146;27246 B07872.147;26392 B07872.148;27246 B07872.149;30719 B07872.150;31256 B07872.151;25277 B07872.152;25537 B07872.153;28852 B07872.154;29581 B07872.155;28852 B07872.156;29581 B07872.157;31601 B07872.158;32000 B07872.159;32484 B07872.160;33036 B07872.161;33764 B07872.162;34312 B07872.163;33764 B07872.164;34312 B07872.165;34541 B07872.166;34653 B07872.167"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06849 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-359003) 67108864, degreeTerms% "06849 1;06853 -1;17258 -1;17424 -1;19669 -2;19852 -2;23377 -1;23454 -1;24372 -1;24435 -1;27128 -2;27246 -2;31194 -1;31256 -1;25456 -1;25537 -1;29424 -2;29581 -2;31938 -1;32000 -1;32967 -1;33036 -1;34207 -2;34312 -2;34603 -1;34653 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06853 B07872.121;17258 B07872.168;17424 B07872.137;19669 B07872.169;19852 B07872.139;19669 B07872.170;19852 B07872.141;23377 B07872.171;23454 B07872.143;24372 B07872.172;24435 B07872.202;27128 B07872.173;27246 B07872.147;27128 B07872.174;27246 B07872.149;31194 B07872.175;31256 B07872.151;25456 B07872.176;25537 B07872.153;29424 B07872.177;29581 B07872.155;29424 B07872.178;29581 B07872.157;31938 B07872.179;32000 B07872.159;32967 B07872.180;33036 B07872.161;34207 B07872.181;34312 B07872.163;34207 B07872.182;34312 B07872.165;34603 B07872.183;34653 B07872.167"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06849 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (72667) 16777216, degreeTerms% "06849 1;06852 -1;18572 -1;18800 -1;19669 -1;19852 -1;22849 -1;23125 -1;23377 -1;23454 -1;26233 -1;26392 -1;27128 -1;27246 -1;30667 -1;30719 -1;31194 -1;31256 -1;28719 -1;28852 -1;29424 -1;29581 -1;31549 -1;31601 -1;31938 -1;32000 -1;33673 -1;33764 -1;34207 -1;34312 -1;34469 -1;34541 -1;34603 -1;34653 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06852 B07872.184;18572 B07872.185;18800 B07872.138;19669 B07872.169;19852 B07872.139;22849 B07872.186;23125 B07872.142;23377 B07872.171;23454 B07872.143;26233 B07872.187;26392 B07872.146;27128 B07872.173;27246 B07872.147;30667 B07872.188;30719 B07872.150;31194 B07872.175;31256 B07872.151;28719 B07872.189;28852 B07872.154;29424 B07872.177;29581 B07872.155;31549 B07872.190;31601 B07872.158;31938 B07872.179;32000 B07872.159;33673 B07872.191;33764 B07872.162;34207 B07872.181;34312 B07872.163;34469 B07872.192;34541 B07872.166;34603 B07872.183;34653 B07872.167"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (72667) 16777216, degreeTerms% "06849 1;06852 -1;18572 -1;18800 -1;19669 -1;19852 -1;22849 -1;23125 -1;23377 -1;23454 -1;26233 -1;26392 -1;27128 -1;27246 -1;30667 -1;30719 -1;31194 -1;31256 -1;28719 -1;28852 -1;29424 -1;29581 -1;31549 -1;31601 -1;31938 -1;32000 -1;33673 -1;33764 -1;34207 -1;34312 -1;34469 -1;34541 -1;34603 -1;34653 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06849 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (22413) 67108864, degreeTerms% "06849 1;06851 -1;22003 -1;22451 -1;24372 -1;24435 -1;26233 -2;26392 -2;27128 -2;27246 -2;30667 -1;30719 -1;31194 -1;31256 -1;32426 -1;32484 -1;32967 -1;33036 -1;33673 -2;33764 -2;34207 -2;34312 -2;34469 -1;34541 -1;34603 -1;34653 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06851 B07872.121;22003 B07872.193;22451 B07872.144;24372 B07872.172;24435 B07872.202;26233 B07872.187;26392 B07872.146;27128 B07872.173;27246 B07872.147;26233 B07872.194;26392 B07872.148;27128 B07872.174;27246 B07872.149;30667 B07872.188;30719 B07872.150;31194 B07872.175;31256 B07872.151;32426 B07872.195;32484 B07872.160;32967 B07872.180;33036 B07872.161;33673 B07872.191;33764 B07872.162;34207 B07872.181;34312 B07872.163;33673 B07872.196;33764 B07872.164;34207 B07872.182;34312 B07872.165;34469 B07872.192;34541 B07872.166;34603 B07872.183;34653 B07872.167"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06849 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1665455) 67108864, degreeTerms% "06849 1;06850 -1;25093 -1;25277 -1;25456 -1;25537 -1;28719 -2;28852 -2;29424 -2;29581 -2;31549 -1;31601 -1;31938 -1;32000 -1;32426 -1;32484 -1;32967 -1;33036 -1;33673 -2;33764 -2;34207 -2;34312 -2;34469 -1;34541 -1;34603 -1;34653 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06850 B07872.121;25093 B07872.197;25277 B07872.152;25456 B07872.176;25537 B07872.153;28719 B07872.189;28852 B07872.154;29424 B07872.177;29581 B07872.155;28719 B07872.198;28852 B07872.156;29424 B07872.178;29581 B07872.157;31549 B07872.190;31601 B07872.158;31938 B07872.179;32000 B07872.159;32426 B07872.195;32484 B07872.160;32967 B07872.180;33036 B07872.161;33673 B07872.191;33764 B07872.162;34207 B07872.181;34312 B07872.163;33673 B07872.196;33764 B07872.164;34207 B07872.182;34312 B07872.165;34469 B07872.192;34541 B07872.166;34603 B07872.183;34653 B07872.167"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03350 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-361817) 33554432, degreeTerms% "03350 1;03355 -1;06861 -1;08162 -1;10732 -1;11641 -1;10798 -1;11686 -1;14108 -1;14424 -1;13239 -1;14557 -1;14886 -1;15294 -1;15020 -1;15365 -1;15570 -1;15743 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03355 B07872.104;06861 B07872.121;08162 B07872.106;10732 B07872.205;11641 B07872.108;10798 B07872.123;11686 B07872.110;14108 B07872.124;14424 B07872.112;13239 B07872.125;14557 B07872.199;14886 B07872.206;15294 B07872.116;15020 B07872.127;15365 B07872.200;15570 B07872.128;15743 B07872.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03350 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-191) 16384, degreeTerms% "03350 1;03354 -1;06971 -1;08162 -1;10875 -1;11641 -1;10896 -1;11686 -1;14246 -1;14424 -1;13367 -1;14557 -1;15048 -1;15294 -1;15107 -1;15365 -1;15637 -1;15743 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03354 B07872.104;06971 B07872.105;08162 B07872.106;10875 B07872.211;11641 B07872.108;10896 B07872.109;11686 B07872.110;14246 B07872.111;14424 B07872.112;13367 B07872.113;14557 B07872.199;15048 B07872.212;15294 B07872.116;15107 B07872.117;15365 B07872.200;15637 B07872.119;15743 B07872.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03350 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-45743) 4194304, degreeTerms% "03350 1;03353 -1;08913 -1;10732 -1;10875 -1;11641 -1;13419 -1;14108 -1;14246 -1;14424 -1;13830 -1;14886 -1;15048 -1;15294 -1;15457 -1;15570 -1;15637 -1;15743 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03353 B07872.104;08913 B07872.130;10732 B07872.205;10875 B07872.211;11641 B07872.108;13419 B07872.209;14108 B07872.124;14246 B07872.111;14424 B07872.112;13830 B07872.132;14886 B07872.206;15048 B07872.212;15294 B07872.116;15457 B07872.210;15570 B07872.128;15637 B07872.119;15743 B07872.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03350 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-740013) 67108864, degreeTerms% "03350 1;03352 -1;09053 -1;10798 -1;10896 -1;11686 -1;13419 -1;14108 -1;14246 -1;14424 -1;14042 -1;15020 -1;15107 -1;15365 -1;15457 -1;15570 -1;15637 -1;15743 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03352 B07872.104;09053 B07872.201;10798 B07872.123;10896 B07872.109;11686 B07872.110;13419 B07872.209;14108 B07872.124;14246 B07872.111;14424 B07872.112;14042 B07872.135;15020 B07872.127;15107 B07872.117;15365 B07872.200;15457 B07872.210;15570 B07872.128;15637 B07872.119;15743 B07872.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03350 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-83299) 8388608, degreeTerms% "03350 1;03351 -1;12106 -1;13239 -1;13367 -1;14557 -1;13830 -1;14886 -1;15048 -1;15294 -1;14042 -1;15020 -1;15107 -1;15365 -1;15457 -1;15570 -1;15637 -1;15743 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03351 B07872.104;12106 B07872.134;13239 B07872.125;13367 B07872.113;14557 B07872.199;13830 B07872.132;14886 B07872.206;15048 B07872.212;15294 B07872.116;14042 B07872.135;15020 B07872.127;15107 B07872.117;15365 B07872.200;15457 B07872.210;15570 B07872.128;15637 B07872.119;15743 B07872.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1773263) 67108864, degreeTerms% "06855 1;06861 -1;16648 -1;17425 -1;18791 -1;19853 -1;18802 -1;19861 -1;23127 -1;23455 -1;22452 -1;24436 -1;26382 -1;27247 -1;26404 -1;27259 -1;30720 -1;31257 -1;25286 -1;25547 -1;28864 -1;29594 -1;28874 -1;29605 -1;31602 -1;32001 -1;32485 -1;33037 -1;33765 -1;34313 -1;33776 -1;34325 -1;34542 -1;34654 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06861 B07872.121;16648 B07872.136;17425 B07872.137;18791 B07872.213;19853 B07872.139;18802 B07872.140;19861 B07872.141;23127 B07872.142;23455 B07872.143;22452 B07872.144;24436 B07872.202;26382 B07872.214;27247 B07872.147;26404 B07872.148;27259 B07872.203;30720 B07872.150;31257 B07872.151;25286 B07872.152;25547 B07872.153;28864 B07872.154;29594 B07872.155;28874 B07872.156;29605 B07872.157;31602 B07872.158;32001 B07872.159;32485 B07872.160;33037 B07872.161;33765 B07872.162;34313 B07872.163;33776 B07872.164;34325 B07872.165;34542 B07872.166;34654 B07872.167"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1730803) 67108864, degreeTerms% "06855 1;06860 -1;17259 -1;17425 -1;19671 -1;19853 -1;19681 -1;19861 -1;23379 -1;23455 -1;24381 -1;24436 -1;27130 -1;27247 -1;27151 -1;27259 -1;31195 -1;31257 -1;25457 -1;25547 -1;29425 -1;29594 -1;29436 -1;29605 -1;31939 -1;32001 -1;32968 -1;33037 -1;34208 -1;34313 -1;34220 -1;34325 -1;34604 -1;34654 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06860 B07872.121;17259 B07872.168;17425 B07872.137;19671 B07872.169;19853 B07872.139;19681 B07872.170;19861 B07872.141;23379 B07872.171;23455 B07872.143;24381 B07872.172;24436 B07872.202;27130 B07872.173;27247 B07872.147;27151 B07872.174;27259 B07872.203;31195 B07872.175;31257 B07872.151;25457 B07872.176;25547 B07872.153;29425 B07872.177;29594 B07872.155;29436 B07872.178;29605 B07872.157;31939 B07872.179;32001 B07872.159;32968 B07872.180;33037 B07872.161;34208 B07872.181;34313 B07872.163;34220 B07872.182;34325 B07872.165;34604 B07872.183;34654 B07872.167"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1570479) 67108864, degreeTerms% "06855 1;06859 -1;18557 -1;18791 -1;19671 -1;19853 -1;22851 -1;23127 -1;23379 -1;23455 -1;26216 -1;26382 -1;27130 -1;27247 -1;30668 -1;30720 -1;31195 -1;31257 -1;28720 -1;28864 -1;29425 -1;29594 -1;31550 -1;31602 -1;31939 -1;32001 -1;33674 -1;33765 -1;34208 -1;34313 -1;34470 -1;34542 -1;34604 -1;34654 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06859 B07872.121;18557 B07872.185;18791 B07872.213;19671 B07872.169;19853 B07872.139;22851 B07872.186;23127 B07872.142;23379 B07872.171;23455 B07872.143;26216 B07872.187;26382 B07872.214;27130 B07872.173;27247 B07872.147;30668 B07872.188;30720 B07872.150;31195 B07872.175;31257 B07872.151;28720 B07872.189;28864 B07872.154;29425 B07872.177;29594 B07872.155;31550 B07872.190;31602 B07872.158;31939 B07872.179;32001 B07872.159;33674 B07872.191;33765 B07872.162;34208 B07872.181;34313 B07872.163;34470 B07872.192;34542 B07872.166;34604 B07872.183;34654 B07872.167"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2091725) 67108864, degreeTerms% "06855 1;06858 -1;18576 -1;18802 -1;19681 -1;19861 -1;22851 -1;23127 -1;23379 -1;23455 -1;26246 -1;26404 -1;27151 -1;27259 -1;30668 -1;30720 -1;31195 -1;31257 -1;28730 -1;28874 -1;29436 -1;29605 -1;31550 -1;31602 -1;31939 -1;32001 -1;33685 -1;33776 -1;34220 -1;34325 -1;34470 -1;34542 -1;34604 -1;34654 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06858 B07872.121;18576 B07872.204;18802 B07872.140;19681 B07872.170;19861 B07872.141;22851 B07872.186;23127 B07872.142;23379 B07872.171;23455 B07872.143;26246 B07872.194;26404 B07872.148;27151 B07872.174;27259 B07872.203;30668 B07872.188;30720 B07872.150;31195 B07872.175;31257 B07872.151;28730 B07872.198;28874 B07872.156;29436 B07872.178;29605 B07872.157;31550 B07872.190;31602 B07872.158;31939 B07872.179;32001 B07872.159;33685 B07872.196;33776 B07872.164;34220 B07872.182;34325 B07872.165;34470 B07872.192;34542 B07872.166;34604 B07872.183;34654 B07872.167"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2398013) 67108864, degreeTerms% "06855 1;06857 -1;22004 -1;22452 -1;24381 -1;24436 -1;26216 -1;26382 -1;27130 -1;27247 -1;26246 -1;26404 -1;27151 -1;27259 -1;30668 -1;30720 -1;31195 -1;31257 -1;32427 -1;32485 -1;32968 -1;33037 -1;33674 -1;33765 -1;34208 -1;34313 -1;33685 -1;33776 -1;34220 -1;34325 -1;34470 -1;34542 -1;34604 -1;34654 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06857 B07872.121;22004 B07872.193;22452 B07872.144;24381 B07872.172;24436 B07872.202;26216 B07872.187;26382 B07872.214;27130 B07872.173;27247 B07872.147;26246 B07872.194;26404 B07872.148;27151 B07872.174;27259 B07872.203;30668 B07872.188;30720 B07872.150;31195 B07872.175;31257 B07872.151;32427 B07872.195;32485 B07872.160;32968 B07872.180;33037 B07872.161;33674 B07872.191;33765 B07872.162;34208 B07872.181;34313 B07872.163;33685 B07872.196;33776 B07872.164;34220 B07872.182;34325 B07872.165;34470 B07872.192;34542 B07872.166;34604 B07872.183;34654 B07872.167"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1366155) 67108864, degreeTerms% "06855 1;06856 -1;25101 -1;25286 -1;25457 -1;25547 -1;28720 -1;28864 -1;29425 -1;29594 -1;28730 -1;28874 -1;29436 -1;29605 -1;31550 -1;31602 -1;31939 -1;32001 -1;32427 -1;32485 -1;32968 -1;33037 -1;33674 -1;33765 -1;34208 -1;34313 -1;33685 -1;33776 -1;34220 -1;34325 -1;34470 -1;34542 -1;34604 -1;34654 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06856 B07872.121;25101 B07872.197;25286 B07872.152;25457 B07872.176;25547 B07872.153;28720 B07872.189;28864 B07872.154;29425 B07872.177;29594 B07872.155;28730 B07872.198;28874 B07872.156;29436 B07872.178;29605 B07872.157;31550 B07872.190;31602 B07872.158;31939 B07872.179;32001 B07872.159;32427 B07872.195;32485 B07872.160;32968 B07872.180;33037 B07872.161;33674 B07872.191;33765 B07872.162;34208 B07872.181;34313 B07872.163;33685 B07872.196;33776 B07872.164;34220 B07872.182;34325 B07872.165;34470 B07872.192;34542 B07872.166;34604 B07872.183;34654 B07872.167"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03367 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-544137) 33554432, degreeTerms% "03367 1;03371 -1;06867 -1;08167 -1;10744 -2;11648 -2;14114 -1;14430 -1;13245 -1;14567 -1;14912 -2;15313 -2;15575 -1;15748 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03371 B07872.104;06867 B07872.121;08167 B07872.106;10744 B07872.205;11648 B07872.108;10744 B07872.215;11648 B07872.110;14114 B07872.124;14430 B07872.112;13245 B07872.125;14567 B07872.199;14912 B07872.206;15313 B07872.116;14912 B07872.216;15313 B07872.118;15575 B07872.128;15748 B07872.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03367 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-163337) 33554432, degreeTerms% "03367 1;03370 -1;06977 -1;08167 -1;10882 -2;11648 -2;14252 -1;14430 -1;13373 -1;14567 -1;15062 -2;15313 -2;15643 -1;15748 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03370 B07872.104;06977 B07872.105;08167 B07872.106;10882 B07872.107;11648 B07872.108;10882 B07872.109;11648 B07872.110;14252 B07872.111;14430 B07872.112;13373 B07872.113;14567 B07872.199;15062 B07872.115;15313 B07872.116;15062 B07872.117;15313 B07872.118;15643 B07872.119;15748 B07872.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03367 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-495087) 67108864, degreeTerms% "03367 1;03369 -1;08947 -1;10744 -1;10882 -1;11648 -1;13425 -1;14114 -1;14252 -1;14430 -1;13885 -1;14912 -1;15062 -1;15313 -1;15463 -1;15575 -1;15643 -1;15748 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03369 B07872.129;08947 B07872.130;10744 B07872.205;10882 B07872.107;11648 B07872.108;13425 B07872.131;14114 B07872.124;14252 B07872.111;14430 B07872.112;13885 B07872.132;14912 B07872.206;15062 B07872.115;15313 B07872.116;15463 B07872.133;15575 B07872.128;15643 B07872.119;15748 B07872.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-495087) 67108864, degreeTerms% "03367 1;03369 -1;08947 -1;10744 -1;10882 -1;11648 -1;13425 -1;14114 -1;14252 -1;14430 -1;13885 -1;14912 -1;15062 -1;15313 -1;15463 -1;15575 -1;15643 -1;15748 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03367 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-7049) 1048576, degreeTerms% "03367 1;03368 -1;12112 -1;13245 -1;13373 -1;14567 -1;13885 -2;14912 -2;15062 -2;15313 -2;15463 -1;15575 -1;15643 -1;15748 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03368 B07872.104;12112 B07872.134;13245 B07872.125;13373 B07872.113;14567 B07872.199;13885 B07872.132;14912 B07872.206;15062 B07872.115;15313 B07872.116;13885 B07872.135;14912 B07872.216;15062 B07872.117;15313 B07872.118;15463 B07872.133;15575 B07872.128;15643 B07872.119;15748 B07872.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06862 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1298799) 67108864, degreeTerms% "06862 1;06867 -1;16649 -1;17426 -1;18793 -2;19854 -2;23128 -1;23456 -1;22453 -1;24438 -1;26386 -2;27250 -2;30721 -1;31258 -1;25287 -1;25548 -1;28865 -2;29595 -2;31603 -1;32002 -1;32486 -1;33038 -1;33766 -2;34314 -2;34543 -1;34655 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06867 B07872.121;16649 B07872.136;17426 B07872.137;18793 B07872.213;19854 B07872.139;18793 B07872.217;19854 B07872.141;23128 B07872.142;23456 B07872.143;22453 B07872.144;24438 B07872.202;26386 B07872.214;27250 B07872.147;26386 B07872.218;27250 B07872.149;30721 B07872.150;31258 B07872.151;25287 B07872.152;25548 B07872.153;28865 B07872.154;29595 B07872.155;28865 B07872.156;29595 B07872.157;31603 B07872.158;32002 B07872.159;32486 B07872.160;33038 B07872.161;33766 B07872.162;34314 B07872.163;33766 B07872.164;34314 B07872.165;34543 B07872.166;34655 B07872.167"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06862 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-298389) 33554432, degreeTerms% "06862 1;06866 -1;17260 -1;17426 -1;19672 -2;19854 -2;23380 -1;23456 -1;24382 -1;24438 -1;27132 -2;27250 -2;31196 -1;31258 -1;25458 -1;25548 -1;29426 -2;29595 -2;31940 -1;32002 -1;32969 -1;33038 -1;34209 -2;34314 -2;34605 -1;34655 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06866 B07872.121;17260 B07872.168;17426 B07872.137;19672 B07872.169;19854 B07872.139;19672 B07872.170;19854 B07872.141;23380 B07872.171;23456 B07872.143;24382 B07872.172;24438 B07872.202;27132 B07872.173;27250 B07872.147;27132 B07872.174;27250 B07872.149;31196 B07872.175;31258 B07872.151;25458 B07872.176;25548 B07872.153;29426 B07872.177;29595 B07872.155;29426 B07872.178;29595 B07872.157;31940 B07872.179;32002 B07872.159;32969 B07872.180;33038 B07872.161;34209 B07872.181;34314 B07872.163;34209 B07872.182;34314 B07872.165;34605 B07872.183;34655 B07872.167"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07984
end
