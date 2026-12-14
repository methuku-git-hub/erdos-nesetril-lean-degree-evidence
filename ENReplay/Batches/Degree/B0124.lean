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
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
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

/- ENReplay.Batches.Degree.B0124 -/
section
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
end

/- ENReplay.Batches.Degree.B0125 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06862 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-89363) 67108864, degreeTerms% "06862 1;06865 -1;18559 -1;18793 -1;19672 -1;19854 -1;22852 -1;23128 -1;23380 -1;23456 -1;26219 -1;26386 -1;27132 -1;27250 -1;30669 -1;30721 -1;31196 -1;31258 -1;28721 -1;28865 -1;29426 -1;29595 -1;31551 -1;31603 -1;31940 -1;32002 -1;33675 -1;33766 -1;34209 -1;34314 -1;34471 -1;34543 -1;34605 -1;34655 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06865 B07872.184;18559 B07872.185;18793 B07872.213;19672 B07872.169;19854 B07872.139;22852 B07872.186;23128 B07872.142;23380 B07872.171;23456 B07872.143;26219 B07872.187;26386 B07872.214;27132 B07872.173;27250 B07872.147;30669 B07872.188;30721 B07872.150;31196 B07872.175;31258 B07872.151;28721 B07872.189;28865 B07872.154;29426 B07872.177;29595 B07872.155;31551 B07872.190;31603 B07872.158;31940 B07872.179;32002 B07872.159;33675 B07872.191;33766 B07872.162;34209 B07872.181;34314 B07872.163;34471 B07872.192;34543 B07872.166;34605 B07872.183;34655 B07872.167"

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-89363) 67108864, degreeTerms% "06862 1;06865 -1;18559 -1;18793 -1;19672 -1;19854 -1;22852 -1;23128 -1;23380 -1;23456 -1;26219 -1;26386 -1;27132 -1;27250 -1;30669 -1;30721 -1;31196 -1;31258 -1;28721 -1;28865 -1;29426 -1;29595 -1;31551 -1;31603 -1;31940 -1;32002 -1;33675 -1;33766 -1;34209 -1;34314 -1;34471 -1;34543 -1;34605 -1;34655 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06862 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-279225) 67108864, degreeTerms% "06862 1;06864 -1;22005 -1;22453 -1;24382 -1;24438 -1;26219 -2;26386 -2;27132 -2;27250 -2;30669 -1;30721 -1;31196 -1;31258 -1;32428 -1;32486 -1;32969 -1;33038 -1;33675 -2;33766 -2;34209 -2;34314 -2;34471 -1;34543 -1;34605 -1;34655 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06864 B07872.121;22005 B07872.193;22453 B07872.144;24382 B07872.172;24438 B07872.202;26219 B07872.187;26386 B07872.214;27132 B07872.173;27250 B07872.147;26219 B07872.194;26386 B07872.218;27132 B07872.174;27250 B07872.149;30669 B07872.188;30721 B07872.150;31196 B07872.175;31258 B07872.151;32428 B07872.195;32486 B07872.160;32969 B07872.180;33038 B07872.161;33675 B07872.191;33766 B07872.162;34209 B07872.181;34314 B07872.163;33675 B07872.196;33766 B07872.164;34209 B07872.182;34314 B07872.165;34471 B07872.192;34543 B07872.166;34605 B07872.183;34655 B07872.167"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06862 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-238659) 16777216, degreeTerms% "06862 1;06863 -1;25102 -1;25287 -1;25458 -1;25548 -1;28721 -2;28865 -2;29426 -2;29595 -2;31551 -1;31603 -1;31940 -1;32002 -1;32428 -1;32486 -1;32969 -1;33038 -1;33675 -2;33766 -2;34209 -2;34314 -2;34471 -1;34543 -1;34605 -1;34655 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06863 B07872.121;25102 B07872.197;25287 B07872.152;25458 B07872.176;25548 B07872.153;28721 B07872.189;28865 B07872.154;29426 B07872.177;29595 B07872.155;28721 B07872.198;28865 B07872.156;29426 B07872.178;29595 B07872.157;31551 B07872.190;31603 B07872.158;31940 B07872.179;32002 B07872.159;32428 B07872.195;32486 B07872.160;32969 B07872.180;33038 B07872.161;33675 B07872.191;33766 B07872.162;34209 B07872.181;34314 B07872.163;33675 B07872.196;33766 B07872.164;34209 B07872.182;34314 B07872.165;34471 B07872.192;34543 B07872.166;34605 B07872.183;34655 B07872.167"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03387 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2573643) 67108864, degreeTerms% "03387 1;03392 -1;06874 -1;08174 -1;10751 -1;11654 -1;10805 -1;11699 -1;14128 -1;14436 -1;13157 -1;14562 -1;14898 -1;15306 -1;14973 -1;15370 -1;15581 -1;15754 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03392 B07872.104;06874 B07872.121;08174 B07872.106;10751 B07872.205;11654 B07872.108;10805 B07872.215;11699 B07872.110;14128 B07872.124;14436 B07872.112;13157 B07872.125;14562 B07872.114;14898 B07872.206;15306 B07872.116;14973 B07872.216;15370 B07872.118;15581 B07872.128;15754 B07872.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03387 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-10645) 4194304, degreeTerms% "03387 1;03391 -1;06984 -1;08174 -1;10889 -1;11654 -1;10903 -1;11699 -1;14259 -1;14436 -1;13335 -1;14562 -1;15055 -1;15306 -1;15081 -1;15370 -1;15650 -1;15754 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03391 B07872.104;06984 B07872.105;08174 B07872.106;10889 B07872.107;11654 B07872.108;10903 B07872.109;11699 B07872.110;14259 B07872.111;14436 B07872.112;13335 B07872.113;14562 B07872.114;15055 B07872.115;15306 B07872.116;15081 B07872.117;15370 B07872.118;15650 B07872.119;15754 B07872.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03387 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-255697) 33554432, degreeTerms% "03387 1;03390 -1;08954 -1;10751 -1;10889 -1;11654 -1;13432 -1;14128 -1;14259 -1;14436 -1;13857 -1;14898 -1;15055 -1;15306 -1;15470 -1;15581 -1;15650 -1;15754 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03390 B07872.104;08954 B07872.130;10751 B07872.205;10889 B07872.107;11654 B07872.108;13432 B07872.131;14128 B07872.124;14259 B07872.111;14436 B07872.112;13857 B07872.132;14898 B07872.206;15055 B07872.115;15306 B07872.116;15470 B07872.133;15581 B07872.128;15650 B07872.119;15754 B07872.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03387 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-75007) 8388608, degreeTerms% "03387 1;03389 -1;09060 -1;10805 -1;10903 -1;11699 -1;13432 -1;14128 -1;14259 -1;14436 -1;13996 -1;14973 -1;15081 -1;15370 -1;15470 -1;15581 -1;15650 -1;15754 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03389 B07872.104;09060 B07872.201;10805 B07872.215;10903 B07872.109;11699 B07872.110;13432 B07872.131;14128 B07872.124;14259 B07872.111;14436 B07872.112;13996 B07872.135;14973 B07872.216;15081 B07872.117;15370 B07872.118;15470 B07872.133;15581 B07872.128;15650 B07872.119;15754 B07872.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03387 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1008063) 67108864, degreeTerms% "03387 1;03388 -1;12047 -1;13157 -1;13335 -1;14562 -1;13857 -1;14898 -1;15055 -1;15306 -1;13996 -1;14973 -1;15081 -1;15370 -1;15470 -1;15581 -1;15650 -1;15754 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03388 B07872.104;12047 B07872.134;13157 B07872.125;13335 B07872.113;14562 B07872.114;13857 B07872.132;14898 B07872.206;15055 B07872.115;15306 B07872.116;13996 B07872.135;14973 B07872.216;15081 B07872.117;15370 B07872.118;15470 B07872.133;15581 B07872.128;15650 B07872.119;15754 B07872.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06868 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-515941) 67108864, degreeTerms% "06868 1;06874 -1;16650 -1;17427 -1;18794 -1;19855 -1;18803 -1;19863 -1;23130 -1;23457 -1;22437 -1;24437 -1;26384 -1;27249 -1;26396 -1;27260 -1;30722 -1;31259 -1;25288 -1;25550 -1;28867 -1;29597 -1;28876 -1;29607 -1;31604 -1;32003 -1;32487 -1;33039 -1;33767 -1;34315 -1;33777 -1;34326 -1;34544 -1;34656 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06874 B07872.121;16650 B07872.136;17427 B07872.137;18794 B07872.213;19855 B07872.139;18803 B07872.217;19863 B07872.141;23130 B07872.142;23457 B07872.143;22437 B07872.144;24437 B07872.145;26384 B07872.214;27249 B07872.147;26396 B07872.218;27260 B07872.149;30722 B07872.150;31259 B07872.151;25288 B07872.152;25550 B07872.153;28867 B07872.154;29597 B07872.155;28876 B07872.156;29607 B07872.157;31604 B07872.219;32003 B07872.220;32487 B07872.160;33039 B07872.161;33767 B07872.162;34315 B07872.163;33777 B07872.164;34326 B07872.165;34544 B07872.166;34656 B07872.167"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06868 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-802943) 67108864, degreeTerms% "06868 1;06873 -1;17261 -1;17427 -1;19673 -1;19855 -1;19682 -1;19863 -1;23381 -1;23457 -1;24374 -1;24437 -1;27131 -1;27249 -1;27142 -1;27260 -1;31197 -1;31259 -1;25460 -1;25550 -1;29428 -1;29597 -1;29438 -1;29607 -1;31942 -1;32003 -1;32970 -1;33039 -1;34210 -1;34315 -1;34221 -1;34326 -1;34606 -1;34656 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06873 B07872.121;17261 B07872.168;17427 B07872.137;19673 B07872.169;19855 B07872.139;19682 B07872.170;19863 B07872.141;23381 B07872.171;23457 B07872.143;24374 B07872.172;24437 B07872.145;27131 B07872.173;27249 B07872.147;27142 B07872.174;27260 B07872.149;31197 B07872.175;31259 B07872.151;25460 B07872.176;25550 B07872.153;29428 B07872.177;29597 B07872.155;29438 B07872.178;29607 B07872.157;31942 B07872.179;32003 B07872.220;32970 B07872.180;33039 B07872.161;34210 B07872.181;34315 B07872.163;34221 B07872.182;34326 B07872.165;34606 B07872.183;34656 B07872.167"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06868 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-239657) 67108864, degreeTerms% "06868 1;06872 -1;18560 -1;18794 -1;19673 -1;19855 -1;22853 -1;23130 -1;23381 -1;23457 -1;26218 -1;26384 -1;27131 -1;27249 -1;30670 -1;30722 -1;31197 -1;31259 -1;28723 -1;28867 -1;29428 -1;29597 -1;31553 -1;31604 -1;31942 -1;32003 -1;33676 -1;33767 -1;34210 -1;34315 -1;34472 -1;34544 -1;34606 -1;34656 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06872 B07872.121;18560 B07872.185;18794 B07872.213;19673 B07872.169;19855 B07872.139;22853 B07872.186;23130 B07872.142;23381 B07872.171;23457 B07872.143;26218 B07872.187;26384 B07872.214;27131 B07872.173;27249 B07872.147;30670 B07872.188;30722 B07872.150;31197 B07872.175;31259 B07872.151;28723 B07872.189;28867 B07872.154;29428 B07872.177;29597 B07872.155;31553 B07872.190;31604 B07872.219;31942 B07872.179;32003 B07872.220;33676 B07872.191;33767 B07872.162;34210 B07872.181;34315 B07872.163;34472 B07872.192;34544 B07872.166;34606 B07872.183;34656 B07872.167"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06868 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (50867) 16777216, degreeTerms% "06868 1;06871 -1;18577 -1;18803 -1;19682 -1;19863 -1;22853 -1;23130 -1;23381 -1;23457 -1;26238 -1;26396 -1;27142 -1;27260 -1;30670 -1;30722 -1;31197 -1;31259 -1;28732 -1;28876 -1;29438 -1;29607 -1;31553 -1;31604 -1;31942 -1;32003 -1;33686 -1;33777 -1;34221 -1;34326 -1;34472 -1;34544 -1;34606 -1;34656 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06871 B07872.121;18577 B07872.204;18803 B07872.217;19682 B07872.170;19863 B07872.141;22853 B07872.186;23130 B07872.142;23381 B07872.171;23457 B07872.143;26238 B07872.194;26396 B07872.218;27142 B07872.174;27260 B07872.149;30670 B07872.188;30722 B07872.150;31197 B07872.175;31259 B07872.151;28732 B07872.198;28876 B07872.156;29438 B07872.178;29607 B07872.157;31553 B07872.190;31604 B07872.219;31942 B07872.179;32003 B07872.220;33686 B07872.196;33777 B07872.164;34221 B07872.182;34326 B07872.165;34472 B07872.192;34544 B07872.166;34606 B07872.183;34656 B07872.167"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06868 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-24295) 67108864, degreeTerms% "06868 1;06870 -1;21991 -1;22437 -1;24374 -1;24437 -1;26218 -1;26384 -1;27131 -1;27249 -1;26238 -1;26396 -1;27142 -1;27260 -1;30670 -1;30722 -1;31197 -1;31259 -1;32429 -1;32487 -1;32970 -1;33039 -1;33676 -1;33767 -1;34210 -1;34315 -1;33686 -1;33777 -1;34221 -1;34326 -1;34472 -1;34544 -1;34606 -1;34656 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06870 B07872.121;21991 B07872.193;22437 B07872.144;24374 B07872.172;24437 B07872.145;26218 B07872.187;26384 B07872.214;27131 B07872.173;27249 B07872.147;26238 B07872.194;26396 B07872.218;27142 B07872.174;27260 B07872.149;30670 B07872.188;30722 B07872.150;31197 B07872.175;31259 B07872.151;32429 B07872.195;32487 B07872.160;32970 B07872.180;33039 B07872.161;33676 B07872.191;33767 B07872.162;34210 B07872.181;34315 B07872.163;33686 B07872.196;33777 B07872.164;34221 B07872.182;34326 B07872.165;34472 B07872.192;34544 B07872.166;34606 B07872.183;34656 B07872.167"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06868 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (496353) 67108864, degreeTerms% "06868 1;06869 -1;25103 -1;25288 -1;25460 -1;25550 -1;28723 -1;28867 -1;29428 -1;29597 -1;28732 -1;28876 -1;29438 -1;29607 -1;31553 -1;31604 -1;31942 -1;32003 -1;32429 -1;32487 -1;32970 -1;33039 -1;33676 -1;33767 -1;34210 -1;34315 -1;33686 -1;33777 -1;34221 -1;34326 -1;34472 -1;34544 -1;34606 -1;34656 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06869 B07872.121;25103 B07872.197;25288 B07872.152;25460 B07872.176;25550 B07872.153;28723 B07872.189;28867 B07872.154;29428 B07872.177;29597 B07872.155;28732 B07872.198;28876 B07872.156;29438 B07872.178;29607 B07872.157;31553 B07872.190;31604 B07872.219;31942 B07872.179;32003 B07872.220;32429 B07872.195;32487 B07872.160;32970 B07872.180;33039 B07872.161;33676 B07872.191;33767 B07872.162;34210 B07872.181;34315 B07872.163;33686 B07872.196;33777 B07872.164;34221 B07872.182;34326 B07872.165;34472 B07872.192;34544 B07872.166;34606 B07872.183;34656 B07872.167"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06875 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-633107) 33554432, degreeTerms% "06875 1;06881 -1;16651 -1;17428 -1;18796 -1;19856 -1;18804 -1;19864 -1;23131 -1;23458 -1;22455 -1;24439 -1;26387 -1;27251 -1;26405 -1;27261 -1;30723 -1;31260 -1;25279 -1;25549 -1;28866 -1;29596 -1;28875 -1;29606 -1;31604 -1;32003 -1;32488 -1;33040 -1;33768 -1;34316 -1;33778 -1;34327 -1;34545 -1;34657 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06881 B07872.121;16651 B07872.136;17428 B07872.137;18796 B07872.213;19856 B07872.139;18804 B07872.140;19864 B07872.141;23131 B07872.142;23458 B07872.143;22455 B07872.144;24439 B07872.202;26387 B07872.214;27251 B07872.147;26405 B07872.148;27261 B07872.203;30723 B07872.150;31260 B07872.151;25279 B07872.152;25549 B07872.153;28866 B07872.154;29596 B07872.155;28875 B07872.156;29606 B07872.157;31604 B07872.158;32003 B07872.159;32488 B07872.160;33040 B07872.161;33768 B07872.162;34316 B07872.163;33778 B07872.164;34327 B07872.165;34545 B07872.166;34657 B07872.167"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows08000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08016

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06875 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (238507) 67108864, degreeTerms% "06875 1;06880 -1;17262 -1;17428 -1;19674 -1;19856 -1;19683 -1;19864 -1;23382 -1;23458 -1;24383 -1;24439 -1;27133 -1;27251 -1;27152 -1;27261 -1;31198 -1;31260 -1;25459 -1;25549 -1;29427 -1;29596 -1;29437 -1;29606 -1;31941 -1;32003 -1;32971 -1;33040 -1;34211 -1;34316 -1;34222 -1;34327 -1;34607 -1;34657 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06880 B07872.121;17262 B07872.168;17428 B07872.137;19674 B07872.169;19856 B07872.139;19683 B07872.170;19864 B07872.141;23382 B07872.171;23458 B07872.143;24383 B07872.172;24439 B07872.202;27133 B07872.173;27251 B07872.147;27152 B07872.174;27261 B07872.203;31198 B07872.175;31260 B07872.151;25459 B07872.176;25549 B07872.153;29427 B07872.177;29596 B07872.155;29437 B07872.178;29606 B07872.157;31941 B07872.179;32003 B07872.159;32971 B07872.180;33040 B07872.161;34211 B07872.181;34316 B07872.163;34222 B07872.182;34327 B07872.165;34607 B07872.183;34657 B07872.167"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06875 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-75149) 33554432, degreeTerms% "06875 1;06879 -1;18561 -1;18796 -1;19674 -1;19856 -1;22854 -1;23131 -1;23382 -1;23458 -1;26220 -1;26387 -1;27133 -1;27251 -1;30671 -1;30723 -1;31198 -1;31260 -1;28722 -1;28866 -1;29427 -1;29596 -1;31552 -1;31604 -1;31941 -1;32003 -1;33677 -1;33768 -1;34211 -1;34316 -1;34473 -1;34545 -1;34607 -1;34657 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06879 B07872.121;18561 B07872.185;18796 B07872.213;19674 B07872.169;19856 B07872.139;22854 B07872.186;23131 B07872.142;23382 B07872.171;23458 B07872.143;26220 B07872.187;26387 B07872.214;27133 B07872.173;27251 B07872.147;30671 B07872.188;30723 B07872.150;31198 B07872.175;31260 B07872.151;28722 B07872.189;28866 B07872.154;29427 B07872.177;29596 B07872.155;31552 B07872.190;31604 B07872.158;31941 B07872.179;32003 B07872.159;33677 B07872.191;33768 B07872.162;34211 B07872.181;34316 B07872.163;34473 B07872.192;34545 B07872.166;34607 B07872.183;34657 B07872.167"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06875 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-226815) 67108864, degreeTerms% "06875 1;06878 -1;18578 -1;18804 -1;19683 -1;19864 -1;22854 -1;23131 -1;23382 -1;23458 -1;26247 -1;26405 -1;27152 -1;27261 -1;30671 -1;30723 -1;31198 -1;31260 -1;28731 -1;28875 -1;29437 -1;29606 -1;31552 -1;31604 -1;31941 -1;32003 -1;33687 -1;33778 -1;34222 -1;34327 -1;34473 -1;34545 -1;34607 -1;34657 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06878 B07872.121;18578 B07872.204;18804 B07872.140;19683 B07872.170;19864 B07872.141;22854 B07872.186;23131 B07872.142;23382 B07872.171;23458 B07872.143;26247 B07872.194;26405 B07872.148;27152 B07872.174;27261 B07872.203;30671 B07872.188;30723 B07872.150;31198 B07872.175;31260 B07872.151;28731 B07872.198;28875 B07872.156;29437 B07872.178;29606 B07872.157;31552 B07872.190;31604 B07872.158;31941 B07872.179;32003 B07872.159;33687 B07872.196;33778 B07872.164;34222 B07872.182;34327 B07872.165;34473 B07872.192;34545 B07872.166;34607 B07872.183;34657 B07872.167"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06875 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-230627) 33554432, degreeTerms% "06875 1;06877 -1;22006 -1;22455 -1;24383 -1;24439 -1;26220 -1;26387 -1;27133 -1;27251 -1;26247 -1;26405 -1;27152 -1;27261 -1;30671 -1;30723 -1;31198 -1;31260 -1;32430 -1;32488 -1;32971 -1;33040 -1;33677 -1;33768 -1;34211 -1;34316 -1;33687 -1;33778 -1;34222 -1;34327 -1;34473 -1;34545 -1;34607 -1;34657 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06877 B07872.121;22006 B07872.193;22455 B07872.144;24383 B07872.172;24439 B07872.202;26220 B07872.187;26387 B07872.214;27133 B07872.173;27251 B07872.147;26247 B07872.194;26405 B07872.148;27152 B07872.174;27261 B07872.203;30671 B07872.188;30723 B07872.150;31198 B07872.175;31260 B07872.151;32430 B07872.195;32488 B07872.160;32971 B07872.180;33040 B07872.161;33677 B07872.191;33768 B07872.162;34211 B07872.181;34316 B07872.163;33687 B07872.196;33778 B07872.164;34222 B07872.182;34327 B07872.165;34473 B07872.192;34545 B07872.166;34607 B07872.183;34657 B07872.167"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06875 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (604461) 67108864, degreeTerms% "06875 1;06876 -1;25095 -1;25279 -1;25459 -1;25549 -1;28722 -1;28866 -1;29427 -1;29596 -1;28731 -1;28875 -1;29437 -1;29606 -1;31552 -1;31604 -1;31941 -1;32003 -1;32430 -1;32488 -1;32971 -1;33040 -1;33677 -1;33768 -1;34211 -1;34316 -1;33687 -1;33778 -1;34222 -1;34327 -1;34473 -1;34545 -1;34607 -1;34657 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06876 B07872.121;25095 B07872.197;25279 B07872.152;25459 B07872.176;25549 B07872.153;28722 B07872.189;28866 B07872.154;29427 B07872.177;29596 B07872.155;28731 B07872.198;28875 B07872.156;29437 B07872.178;29606 B07872.157;31552 B07872.190;31604 B07872.158;31941 B07872.179;32003 B07872.159;32430 B07872.195;32488 B07872.160;32971 B07872.180;33040 B07872.161;33677 B07872.191;33768 B07872.162;34211 B07872.181;34316 B07872.163;33687 B07872.196;33778 B07872.164;34222 B07872.182;34327 B07872.165;34473 B07872.192;34545 B07872.166;34607 B07872.183;34657 B07872.167"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03403 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-553307) 33554432, degreeTerms% "03403 1;03407 -1;06888 -1;08179 -1;10765 -1;11659 -1;10817 -1;11705 -1;14135 -1;14441 -1;13273 -1;14572 -1;14919 -1;15319 -1;15039 -1;15376 -1;15588 -1;15760 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03407 B07872.104;06888 B07872.105;08179 B07872.106;10765 B07872.211;11659 B07872.108;10817 B07872.109;11705 B07872.110;14135 B07872.111;14441 B07872.112;13273 B07872.113;14572 B07872.199;14919 B07872.212;15319 B07872.116;15039 B07872.117;15376 B07872.200;15588 B07872.119;15760 B07872.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03403 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-128561) 33554432, degreeTerms% "03403 1;03408 -1;06887 -1;08179 -1;10763 -1;11659 -1;10816 -1;11705 -1;14134 -1;14441 -1;13271 -1;14572 -1;14917 -1;15319 -1;15038 -1;15376 -1;15587 -1;15760 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03408 B07872.104;06887 B07872.121;08179 B07872.106;10763 B07872.205;11659 B07872.108;10816 B07872.123;11705 B07872.110;14134 B07872.124;14441 B07872.112;13271 B07872.125;14572 B07872.199;14917 B07872.206;15319 B07872.116;15038 B07872.127;15376 B07872.200;15587 B07872.128;15760 B07872.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03403 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-376945) 67108864, degreeTerms% "03403 1;03406 -1;08919 -1;10765 -1;10763 -1;11659 -1;13423 -1;14135 -1;14134 -1;14441 -1;13836 -1;14919 -1;14917 -1;15319 -1;15460 -1;15588 -1;15587 -1;15760 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03406 B07872.104;08919 B07872.130;10763 B07872.205;10765 B07872.211;11659 B07872.108;13423 B07872.209;14134 B07872.124;14135 B07872.111;14441 B07872.112;13836 B07872.132;14917 B07872.206;14919 B07872.212;15319 B07872.116;15460 B07872.210;15587 B07872.128;15588 B07872.119;15760 B07872.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03403 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-19705) 16777216, degreeTerms% "03403 1;03405 -1;09066 -1;10817 -1;10816 -1;11705 -1;13423 -1;14135 -1;14134 -1;14441 -1;14048 -1;15039 -1;15038 -1;15376 -1;15460 -1;15588 -1;15587 -1;15760 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03405 B07872.104;09066 B07872.201;10816 B07872.123;10817 B07872.109;11705 B07872.110;13423 B07872.209;14134 B07872.124;14135 B07872.111;14441 B07872.112;14048 B07872.135;15038 B07872.127;15039 B07872.117;15376 B07872.200;15460 B07872.210;15587 B07872.128;15588 B07872.119;15760 B07872.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03403 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-237599) 67108864, degreeTerms% "03403 1;03404 -1;12118 -1;13273 -1;13271 -1;14572 -1;13836 -1;14919 -1;14917 -1;15319 -1;14048 -1;15039 -1;15038 -1;15376 -1;15460 -1;15588 -1;15587 -1;15760 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03404 B07872.104;12118 B07872.134;13271 B07872.125;13273 B07872.113;14572 B07872.199;13836 B07872.132;14917 B07872.206;14919 B07872.212;15319 B07872.116;14048 B07872.135;15038 B07872.127;15039 B07872.117;15376 B07872.200;15460 B07872.210;15587 B07872.128;15588 B07872.119;15760 B07872.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06882 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-224327) 67108864, degreeTerms% "06882 1;06888 -1;16652 -1;17429 -1;18797 -1;19857 -1;18806 -1;19866 -1;23132 -1;23459 -1;22458 -1;24440 -1;26388 -1;27252 -1;26408 -1;27264 -1;30724 -1;31262 -1;25289 -1;25552 -1;28868 -1;29599 -1;28878 -1;29610 -1;31605 -1;32005 -1;32491 -1;33044 -1;33772 -1;34321 -1;33783 -1;34333 -1;34550 -1;34662 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06888 B07872.121;16652 B07872.136;17429 B07872.137;18797 B07872.213;19857 B07872.139;18806 B07872.140;19866 B07872.141;23132 B07872.142;23459 B07872.143;22458 B07872.144;24440 B07872.202;26388 B07872.214;27252 B07872.147;26408 B07872.148;27264 B07872.203;30724 B07872.150;31262 B07872.151;25289 B07872.152;25552 B07872.153;28868 B07872.154;29599 B07872.155;28878 B07872.156;29610 B07872.157;31605 B07872.158;32005 B07872.159;32491 B07872.160;33044 B07872.161;33772 B07872.162;34321 B07872.163;33783 B07872.164;34333 B07872.165;34550 B07872.166;34662 B07872.167"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06882 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1492211) 67108864, degreeTerms% "06882 1;06887 -1;17263 -1;17429 -1;19675 -1;19857 -1;19685 -1;19866 -1;23383 -1;23459 -1;24385 -1;24440 -1;27134 -1;27252 -1;27156 -1;27264 -1;31200 -1;31262 -1;25462 -1;25552 -1;29430 -1;29599 -1;29441 -1;29610 -1;31944 -1;32005 -1;32975 -1;33044 -1;34216 -1;34321 -1;34228 -1;34333 -1;34612 -1;34662 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06887 B07872.121;17263 B07872.168;17429 B07872.137;19675 B07872.169;19857 B07872.139;19685 B07872.170;19866 B07872.141;23383 B07872.171;23459 B07872.143;24385 B07872.172;24440 B07872.202;27134 B07872.173;27252 B07872.147;27156 B07872.174;27264 B07872.203;31200 B07872.175;31262 B07872.151;25462 B07872.176;25552 B07872.153;29430 B07872.177;29599 B07872.155;29441 B07872.178;29610 B07872.157;31944 B07872.179;32005 B07872.159;32975 B07872.180;33044 B07872.161;34216 B07872.181;34321 B07872.163;34228 B07872.182;34333 B07872.165;34612 B07872.183;34662 B07872.167"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06882 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-140475) 33554432, degreeTerms% "06882 1;06886 -1;18562 -1;18797 -1;19675 -1;19857 -1;22855 -1;23132 -1;23383 -1;23459 -1;26221 -1;26388 -1;27134 -1;27252 -1;30672 -1;30724 -1;31200 -1;31262 -1;28724 -1;28868 -1;29430 -1;29599 -1;31554 -1;31605 -1;31944 -1;32005 -1;33681 -1;33772 -1;34216 -1;34321 -1;34478 -1;34550 -1;34612 -1;34662 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06886 B07872.121;18562 B07872.185;18797 B07872.213;19675 B07872.169;19857 B07872.139;22855 B07872.186;23132 B07872.142;23383 B07872.171;23459 B07872.143;26221 B07872.187;26388 B07872.214;27134 B07872.173;27252 B07872.147;30672 B07872.188;30724 B07872.150;31200 B07872.175;31262 B07872.151;28724 B07872.189;28868 B07872.154;29430 B07872.177;29599 B07872.155;31554 B07872.190;31605 B07872.158;31944 B07872.179;32005 B07872.159;33681 B07872.191;33772 B07872.162;34216 B07872.181;34321 B07872.163;34478 B07872.192;34550 B07872.166;34612 B07872.183;34662 B07872.167"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06882 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-78139) 16777216, degreeTerms% "06882 1;06885 -1;18582 -1;18806 -1;19685 -1;19866 -1;22855 -1;23132 -1;23383 -1;23459 -1;26252 -1;26408 -1;27156 -1;27264 -1;30672 -1;30724 -1;31200 -1;31262 -1;28734 -1;28878 -1;29441 -1;29610 -1;31554 -1;31605 -1;31944 -1;32005 -1;33692 -1;33783 -1;34228 -1;34333 -1;34478 -1;34550 -1;34612 -1;34662 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06885 B07872.121;18582 B07872.204;18806 B07872.140;19685 B07872.170;19866 B07872.141;22855 B07872.186;23132 B07872.142;23383 B07872.171;23459 B07872.143;26252 B07872.194;26408 B07872.148;27156 B07872.174;27264 B07872.203;30672 B07872.188;30724 B07872.150;31200 B07872.175;31262 B07872.151;28734 B07872.198;28878 B07872.156;29441 B07872.178;29610 B07872.157;31554 B07872.190;31605 B07872.158;31944 B07872.179;32005 B07872.159;33692 B07872.196;33783 B07872.164;34228 B07872.182;34333 B07872.165;34478 B07872.192;34550 B07872.166;34612 B07872.183;34662 B07872.167"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06882 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (92681) 16777216, degreeTerms% "06882 1;06884 -1;22009 -1;22458 -1;24385 -1;24440 -1;26221 -1;26388 -1;27134 -1;27252 -1;26252 -1;26408 -1;27156 -1;27264 -1;30672 -1;30724 -1;31200 -1;31262 -1;32433 -1;32491 -1;32975 -1;33044 -1;33681 -1;33772 -1;34216 -1;34321 -1;33692 -1;33783 -1;34228 -1;34333 -1;34478 -1;34550 -1;34612 -1;34662 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06884 B07872.121;22009 B07872.193;22458 B07872.144;24385 B07872.172;24440 B07872.202;26221 B07872.187;26388 B07872.214;27134 B07872.173;27252 B07872.147;26252 B07872.194;26408 B07872.148;27156 B07872.174;27264 B07872.203;30672 B07872.188;30724 B07872.150;31200 B07872.175;31262 B07872.151;32433 B07872.195;32491 B07872.160;32975 B07872.180;33044 B07872.161;33681 B07872.191;33772 B07872.162;34216 B07872.181;34321 B07872.163;33692 B07872.196;33783 B07872.164;34228 B07872.182;34333 B07872.165;34478 B07872.192;34550 B07872.166;34612 B07872.183;34662 B07872.167"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06882 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-25263) 4194304, degreeTerms% "06882 1;06883 -1;25104 -1;25289 -1;25462 -1;25552 -1;28724 -1;28868 -1;29430 -1;29599 -1;28734 -1;28878 -1;29441 -1;29610 -1;31554 -1;31605 -1;31944 -1;32005 -1;32433 -1;32491 -1;32975 -1;33044 -1;33681 -1;33772 -1;34216 -1;34321 -1;33692 -1;33783 -1;34228 -1;34333 -1;34478 -1;34550 -1;34612 -1;34662 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06883 B07872.121;25104 B07872.197;25289 B07872.152;25462 B07872.176;25552 B07872.153;28724 B07872.189;28868 B07872.154;29430 B07872.177;29599 B07872.155;28734 B07872.198;28878 B07872.156;29441 B07872.178;29610 B07872.157;31554 B07872.190;31605 B07872.158;31944 B07872.179;32005 B07872.159;32433 B07872.195;32491 B07872.160;32975 B07872.180;33044 B07872.161;33681 B07872.191;33772 B07872.162;34216 B07872.181;34321 B07872.163;33692 B07872.196;33783 B07872.164;34228 B07872.182;34333 B07872.165;34478 B07872.192;34550 B07872.166;34612 B07872.183;34662 B07872.167"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08032

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03416 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-426943) 16777216, degreeTerms% "03416 1;03420 -1;06895 -1;08183 -1;10786 -1;11666 -1;10810 -1;11665 -1;14142 -1;14446 -1;13280 -1;14580 -1;14947 -1;15337 -1;15025 -1;15336 -1;15595 -1;15765 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03420 B07872.104;06895 B07872.221;08183 B07872.106;10810 B07872.107;11665 B07872.108;10786 B07872.222;11666 B07872.223;14142 B07872.224;14446 B07872.112;13280 B07872.225;14580 B07872.199;15025 B07872.115;15336 B07872.116;14947 B07872.226;15337 B07872.227;15595 B07872.228;15765 B07872.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03416 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-16091) 8388608, degreeTerms% "03416 1;03421 -1;06894 -1;08183 -1;10809 -1;11666 -1;10784 -1;11665 -1;14141 -1;14446 -1;13278 -1;14580 -1;15024 -1;15337 -1;14945 -1;15336 -1;15594 -1;15765 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03421 B07872.104;06894 B07872.121;08183 B07872.106;10784 B07872.205;11665 B07872.108;10809 B07872.215;11666 B07872.223;14141 B07872.124;14446 B07872.112;13278 B07872.125;14580 B07872.199;14945 B07872.206;15336 B07872.116;15024 B07872.216;15337 B07872.227;15594 B07872.128;15765 B07872.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03416 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3477471) 67108864, degreeTerms% "03416 1;03418 -1;08961 -1;10786 -1;10809 -1;11666 -1;13435 -1;14142 -1;14141 -1;14446 -1;13892 -1;14947 -1;15024 -1;15337 -1;15473 -1;15595 -1;15594 -1;15765 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03418 B07872.104;08961 B07872.229;10809 B07872.215;10786 B07872.222;11666 B07872.223;13435 B07872.209;14141 B07872.124;14142 B07872.224;14446 B07872.112;13892 B07872.230;15024 B07872.216;14947 B07872.226;15337 B07872.227;15473 B07872.210;15594 B07872.128;15595 B07872.228;15765 B07872.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03416 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-79119) 8388608, degreeTerms% "03416 1;03419 -1;08960 -1;10810 -1;10784 -1;11665 -1;13435 -1;14142 -1;14141 -1;14446 -1;13891 -1;15025 -1;14945 -1;15336 -1;15473 -1;15595 -1;15594 -1;15765 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03419 B07872.104;08960 B07872.130;10784 B07872.205;10810 B07872.107;11665 B07872.108;13435 B07872.209;14141 B07872.124;14142 B07872.224;14446 B07872.112;13891 B07872.132;14945 B07872.206;15025 B07872.115;15336 B07872.116;15473 B07872.210;15594 B07872.128;15595 B07872.228;15765 B07872.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03416 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-810293) 67108864, degreeTerms% "03416 1;03417 -1;12123 -1;13280 -1;13278 -1;14580 -1;13892 -1;14947 -1;15024 -1;15337 -1;13891 -1;15025 -1;14945 -1;15336 -1;15473 -1;15595 -1;15594 -1;15765 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03417 B07872.104;12123 B07872.134;13278 B07872.125;13280 B07872.225;14580 B07872.199;13891 B07872.132;14945 B07872.206;15025 B07872.115;15336 B07872.116;13892 B07872.230;15024 B07872.216;14947 B07872.226;15337 B07872.227;15473 B07872.210;15594 B07872.128;15595 B07872.228;15765 B07872.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06889 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-728109) 67108864, degreeTerms% "06889 1;06895 -1;16653 -1;17430 -1;18800 -1;19858 -1;18805 -1;19865 -1;23133 -1;23460 -1;22459 -1;24442 -1;26392 -1;27255 -1;26406 -1;27263 -1;30725 -1;31263 -1;25290 -1;25553 -1;28869 -1;29600 -1;28877 -1;29609 -1;31606 -1;32006 -1;32492 -1;33045 -1;33773 -1;34322 -1;33782 -1;34332 -1;34551 -1;34663 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06895 B07872.121;16653 B07872.136;17430 B07872.137;18800 B07872.213;19858 B07872.139;18805 B07872.140;19865 B07872.141;23133 B07872.142;23460 B07872.143;22459 B07872.144;24442 B07872.202;26392 B07872.214;27255 B07872.147;26406 B07872.148;27263 B07872.203;30725 B07872.150;31263 B07872.151;25290 B07872.152;25553 B07872.153;28869 B07872.154;29600 B07872.155;28877 B07872.156;29609 B07872.157;31606 B07872.158;32006 B07872.159;32492 B07872.160;33045 B07872.161;33773 B07872.162;34322 B07872.163;33782 B07872.164;34332 B07872.165;34551 B07872.166;34663 B07872.167"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06889 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-775553) 67108864, degreeTerms% "06889 1;06894 -1;17264 -1;17430 -1;19676 -1;19858 -1;19684 -1;19865 -1;23384 -1;23460 -1;24386 -1;24442 -1;27137 -1;27255 -1;27153 -1;27263 -1;31201 -1;31263 -1;25463 -1;25553 -1;29431 -1;29600 -1;29440 -1;29609 -1;31945 -1;32006 -1;32976 -1;33045 -1;34217 -1;34322 -1;34227 -1;34332 -1;34613 -1;34663 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06894 B07872.121;17264 B07872.168;17430 B07872.137;19676 B07872.169;19858 B07872.139;19684 B07872.170;19865 B07872.141;23384 B07872.171;23460 B07872.143;24386 B07872.172;24442 B07872.202;27137 B07872.173;27255 B07872.147;27153 B07872.174;27263 B07872.203;31201 B07872.175;31263 B07872.151;25463 B07872.176;25553 B07872.153;29431 B07872.177;29600 B07872.155;29440 B07872.178;29609 B07872.157;31945 B07872.179;32006 B07872.159;32976 B07872.180;33045 B07872.161;34217 B07872.181;34322 B07872.163;34227 B07872.182;34332 B07872.165;34613 B07872.183;34663 B07872.167"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06889 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-33827) 4194304, degreeTerms% "06889 1;06893 -1;18565 -1;18800 -1;19676 -1;19858 -1;22856 -1;23133 -1;23384 -1;23460 -1;26225 -1;26392 -1;27137 -1;27255 -1;30673 -1;30725 -1;31201 -1;31263 -1;28725 -1;28869 -1;29431 -1;29600 -1;31555 -1;31606 -1;31945 -1;32006 -1;33682 -1;33773 -1;34217 -1;34322 -1;34479 -1;34551 -1;34613 -1;34663 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06893 B07872.121;18565 B07872.185;18800 B07872.213;19676 B07872.169;19858 B07872.139;22856 B07872.186;23133 B07872.142;23384 B07872.171;23460 B07872.143;26225 B07872.187;26392 B07872.214;27137 B07872.173;27255 B07872.147;30673 B07872.188;30725 B07872.150;31201 B07872.175;31263 B07872.151;28725 B07872.189;28869 B07872.154;29431 B07872.177;29600 B07872.155;31555 B07872.190;31606 B07872.158;31945 B07872.179;32006 B07872.159;33682 B07872.191;33773 B07872.162;34217 B07872.181;34322 B07872.163;34479 B07872.192;34551 B07872.166;34613 B07872.183;34663 B07872.167"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06889 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-837713) 67108864, degreeTerms% "06889 1;06892 -1;18579 -1;18805 -1;19684 -1;19865 -1;22856 -1;23133 -1;23384 -1;23460 -1;26248 -1;26406 -1;27153 -1;27263 -1;30673 -1;30725 -1;31201 -1;31263 -1;28733 -1;28877 -1;29440 -1;29609 -1;31555 -1;31606 -1;31945 -1;32006 -1;33691 -1;33782 -1;34227 -1;34332 -1;34479 -1;34551 -1;34613 -1;34663 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06892 B07872.121;18579 B07872.204;18805 B07872.140;19684 B07872.170;19865 B07872.141;22856 B07872.186;23133 B07872.142;23384 B07872.171;23460 B07872.143;26248 B07872.194;26406 B07872.148;27153 B07872.174;27263 B07872.203;30673 B07872.188;30725 B07872.150;31201 B07872.175;31263 B07872.151;28733 B07872.198;28877 B07872.156;29440 B07872.178;29609 B07872.157;31555 B07872.190;31606 B07872.158;31945 B07872.179;32006 B07872.159;33691 B07872.196;33782 B07872.164;34227 B07872.182;34332 B07872.165;34479 B07872.192;34551 B07872.166;34613 B07872.183;34663 B07872.167"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06889 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1022253) 67108864, degreeTerms% "06889 1;06891 -1;22010 -1;22459 -1;24386 -1;24442 -1;26225 -1;26392 -1;27137 -1;27255 -1;26248 -1;26406 -1;27153 -1;27263 -1;30673 -1;30725 -1;31201 -1;31263 -1;32434 -1;32492 -1;32976 -1;33045 -1;33682 -1;33773 -1;34217 -1;34322 -1;33691 -1;33782 -1;34227 -1;34332 -1;34479 -1;34551 -1;34613 -1;34663 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06891 B07872.121;22010 B07872.193;22459 B07872.144;24386 B07872.172;24442 B07872.202;26225 B07872.187;26392 B07872.214;27137 B07872.173;27255 B07872.147;26248 B07872.194;26406 B07872.148;27153 B07872.174;27263 B07872.203;30673 B07872.188;30725 B07872.150;31201 B07872.175;31263 B07872.151;32434 B07872.195;32492 B07872.160;32976 B07872.180;33045 B07872.161;33682 B07872.191;33773 B07872.162;34217 B07872.181;34322 B07872.163;33691 B07872.196;33782 B07872.164;34227 B07872.182;34332 B07872.165;34479 B07872.192;34551 B07872.166;34613 B07872.183;34663 B07872.167"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06889 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-845569) 67108864, degreeTerms% "06889 1;06890 -1;25105 -1;25290 -1;25463 -1;25553 -1;28725 -1;28869 -1;29431 -1;29600 -1;28733 -1;28877 -1;29440 -1;29609 -1;31555 -1;31606 -1;31945 -1;32006 -1;32434 -1;32492 -1;32976 -1;33045 -1;33682 -1;33773 -1;34217 -1;34322 -1;33691 -1;33782 -1;34227 -1;34332 -1;34479 -1;34551 -1;34613 -1;34663 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06890 B07872.121;25105 B07872.197;25290 B07872.152;25463 B07872.176;25553 B07872.153;28725 B07872.189;28869 B07872.154;29431 B07872.177;29600 B07872.155;28733 B07872.198;28877 B07872.156;29440 B07872.178;29609 B07872.157;31555 B07872.190;31606 B07872.158;31945 B07872.179;32006 B07872.159;32434 B07872.195;32492 B07872.160;32976 B07872.180;33045 B07872.161;33682 B07872.191;33773 B07872.162;34217 B07872.181;34322 B07872.163;33691 B07872.196;33782 B07872.164;34227 B07872.182;34332 B07872.165;34479 B07872.192;34551 B07872.166;34613 B07872.183;34663 B07872.167"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03437 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3922887) 67108864, degreeTerms% "03437 1;03442 -1;06902 -1;08190 -1;10793 -1;11672 -1;10824 -1;11717 -1;14149 -1;14452 -1;13259 -1;14576 -1;14940 -1;15330 -1;15032 -1;15380 -1;15602 -1;15772 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03442 B07872.104;06902 B07872.121;08190 B07872.106;10793 B07872.205;11672 B07872.108;10824 B07872.123;11717 B07872.110;14149 B07872.124;14452 B07872.112;13259 B07872.125;14576 B07872.231;14940 B07872.206;15330 B07872.116;15032 B07872.127;15380 B07872.227;15602 B07872.128;15772 B07872.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03437 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-250991) 67108864, degreeTerms% "03437 1;03441 -1;06927 -1;08190 -1;10841 -1;11672 -1;10862 -1;11717 -1;14220 -1;14452 -1;13180 -1;14576 -1;14978 -1;15330 -1;15006 -1;15380 -1;15619 -1;15772 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03441 B07872.104;06927 B07872.105;08190 B07872.106;10841 B07872.211;11672 B07872.108;10862 B07872.222;11717 B07872.110;14220 B07872.111;14452 B07872.112;13180 B07872.113;14576 B07872.231;14978 B07872.212;15330 B07872.116;15006 B07872.226;15380 B07872.227;15619 B07872.119;15772 B07872.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03437 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3248317) 33554432, degreeTerms% "03437 1;03440 -1;08968 -1;10793 -1;10841 -1;11672 -1;13442 -1;14149 -1;14220 -1;14452 -1;13864 -1;14940 -1;14978 -1;15330 -1;15480 -1;15602 -1;15619 -1;15772 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03440 B07872.104;08968 B07872.130;10793 B07872.205;10841 B07872.211;11672 B07872.108;13442 B07872.131;14149 B07872.124;14220 B07872.111;14452 B07872.112;13864 B07872.132;14940 B07872.206;14978 B07872.212;15330 B07872.116;15480 B07872.133;15602 B07872.128;15619 B07872.119;15772 B07872.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03437 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1427819) 67108864, degreeTerms% "03437 1;03439 -1;09073 -1;10824 -1;10862 -1;11717 -1;13442 -1;14149 -1;14220 -1;14452 -1;14002 -1;15032 -1;15006 -1;15380 -1;15480 -1;15602 -1;15619 -1;15772 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03439 B07872.104;09073 B07872.201;10824 B07872.123;10862 B07872.222;11717 B07872.110;13442 B07872.131;14149 B07872.124;14220 B07872.111;14452 B07872.112;14002 B07872.230;15032 B07872.127;15006 B07872.226;15380 B07872.227;15480 B07872.133;15602 B07872.128;15619 B07872.119;15772 B07872.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03437 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-592549) 67108864, degreeTerms% "03437 1;03438 -1;12053 -1;13259 -1;13180 -1;14576 -1;13864 -1;14940 -1;14978 -1;15330 -1;14002 -1;15032 -1;15006 -1;15380 -1;15480 -1;15602 -1;15619 -1;15772 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03438 B07872.104;12053 B07872.232;13259 B07872.125;13180 B07872.113;14576 B07872.231;13864 B07872.132;14940 B07872.206;14978 B07872.212;15330 B07872.116;14002 B07872.230;15032 B07872.127;15006 B07872.226;15380 B07872.227;15480 B07872.133;15602 B07872.128;15619 B07872.119;15772 B07872.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06896 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-294065) 67108864, degreeTerms% "06896 1;06902 -1;16654 -1;17431 -1;18801 -1;19859 -1;18807 -1;19868 -1;23134 -1;23461 -1;22456 -1;24441 -1;26391 -1;27254 -1;26407 -1;27265 -1;30726 -1;31264 -1;25291 -1;25554 -1;28870 -1;29601 -1;28879 -1;29611 -1;31607 -1;32007 -1;32493 -1;33046 -1;33774 -1;34323 -1;33784 -1;34334 -1;34552 -1;34664 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06902 B07872.121;16654 B07872.136;17431 B07872.137;18801 B07872.213;19859 B07872.139;18807 B07872.140;19868 B07872.141;23134 B07872.142;23461 B07872.143;22456 B07872.144;24441 B07872.202;26391 B07872.214;27254 B07872.147;26407 B07872.148;27265 B07872.203;30726 B07872.150;31264 B07872.151;25291 B07872.152;25554 B07872.153;28870 B07872.154;29601 B07872.155;28879 B07872.156;29611 B07872.157;31607 B07872.158;32007 B07872.159;32493 B07872.160;33046 B07872.161;33774 B07872.162;34323 B07872.163;33784 B07872.164;34334 B07872.165;34552 B07872.166;34664 B07872.167"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06896 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-55499) 16777216, degreeTerms% "06896 1;06901 -1;17265 -1;17431 -1;19678 -1;19859 -1;19687 -1;19868 -1;23386 -1;23461 -1;24384 -1;24441 -1;27136 -1;27254 -1;27155 -1;27265 -1;31202 -1;31264 -1;25464 -1;25554 -1;29432 -1;29601 -1;29442 -1;29611 -1;31946 -1;32007 -1;32977 -1;33046 -1;34218 -1;34323 -1;34229 -1;34334 -1;34614 -1;34664 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06901 B07872.121;17265 B07872.168;17431 B07872.137;19678 B07872.169;19859 B07872.139;19687 B07872.170;19868 B07872.141;23386 B07872.171;23461 B07872.143;24384 B07872.172;24441 B07872.202;27136 B07872.173;27254 B07872.147;27155 B07872.174;27265 B07872.203;31202 B07872.175;31264 B07872.151;25464 B07872.176;25554 B07872.153;29432 B07872.177;29601 B07872.155;29442 B07872.178;29611 B07872.157;31946 B07872.179;32007 B07872.159;32977 B07872.180;33046 B07872.161;34218 B07872.181;34323 B07872.163;34229 B07872.182;34334 B07872.165;34614 B07872.183;34664 B07872.167"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06896 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-12761) 67108864, degreeTerms% "06896 1;06900 -1;18566 -1;18801 -1;19678 -1;19859 -1;22857 -1;23134 -1;23386 -1;23461 -1;26224 -1;26391 -1;27136 -1;27254 -1;30674 -1;30726 -1;31202 -1;31264 -1;28726 -1;28870 -1;29432 -1;29601 -1;31556 -1;31607 -1;31946 -1;32007 -1;33683 -1;33774 -1;34218 -1;34323 -1;34480 -1;34552 -1;34614 -1;34664 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06900 B07872.121;18566 B07872.185;18801 B07872.213;19678 B07872.169;19859 B07872.139;22857 B07872.186;23134 B07872.142;23386 B07872.171;23461 B07872.143;26224 B07872.187;26391 B07872.214;27136 B07872.173;27254 B07872.147;30674 B07872.188;30726 B07872.150;31202 B07872.175;31264 B07872.151;28726 B07872.189;28870 B07872.154;29432 B07872.177;29601 B07872.155;31556 B07872.190;31607 B07872.158;31946 B07872.179;32007 B07872.159;33683 B07872.191;33774 B07872.162;34218 B07872.181;34323 B07872.163;34480 B07872.192;34552 B07872.166;34614 B07872.183;34664 B07872.167"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06896 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (382753) 33554432, degreeTerms% "06896 1;06899 -1;18583 -1;18807 -1;19687 -1;19868 -1;22857 -1;23134 -1;23386 -1;23461 -1;26251 -1;26407 -1;27155 -1;27265 -1;30674 -1;30726 -1;31202 -1;31264 -1;28735 -1;28879 -1;29442 -1;29611 -1;31556 -1;31607 -1;31946 -1;32007 -1;33693 -1;33784 -1;34229 -1;34334 -1;34480 -1;34552 -1;34614 -1;34664 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06899 B07872.121;18583 B07872.204;18807 B07872.140;19687 B07872.170;19868 B07872.141;22857 B07872.186;23134 B07872.142;23386 B07872.171;23461 B07872.143;26251 B07872.194;26407 B07872.148;27155 B07872.174;27265 B07872.203;30674 B07872.188;30726 B07872.150;31202 B07872.175;31264 B07872.151;28735 B07872.198;28879 B07872.156;29442 B07872.178;29611 B07872.157;31556 B07872.190;31607 B07872.158;31946 B07872.179;32007 B07872.159;33693 B07872.196;33784 B07872.164;34229 B07872.182;34334 B07872.165;34480 B07872.192;34552 B07872.166;34614 B07872.183;34664 B07872.167"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06896 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-398823) 67108864, degreeTerms% "06896 1;06898 -1;22007 -1;22456 -1;24384 -1;24441 -1;26224 -1;26391 -1;27136 -1;27254 -1;26251 -1;26407 -1;27155 -1;27265 -1;30674 -1;30726 -1;31202 -1;31264 -1;32435 -1;32493 -1;32977 -1;33046 -1;33683 -1;33774 -1;34218 -1;34323 -1;33693 -1;33784 -1;34229 -1;34334 -1;34480 -1;34552 -1;34614 -1;34664 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06898 B07872.121;22007 B07872.193;22456 B07872.144;24384 B07872.172;24441 B07872.202;26224 B07872.187;26391 B07872.214;27136 B07872.173;27254 B07872.147;26251 B07872.194;26407 B07872.148;27155 B07872.174;27265 B07872.203;30674 B07872.188;30726 B07872.150;31202 B07872.175;31264 B07872.151;32435 B07872.195;32493 B07872.160;32977 B07872.180;33046 B07872.161;33683 B07872.191;33774 B07872.162;34218 B07872.181;34323 B07872.163;33693 B07872.196;33784 B07872.164;34229 B07872.182;34334 B07872.165;34480 B07872.192;34552 B07872.166;34614 B07872.183;34664 B07872.167"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06896 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (83245) 16777216, degreeTerms% "06896 1;06897 -1;25106 -1;25291 -1;25464 -1;25554 -1;28726 -1;28870 -1;29432 -1;29601 -1;28735 -1;28879 -1;29442 -1;29611 -1;31556 -1;31607 -1;31946 -1;32007 -1;32435 -1;32493 -1;32977 -1;33046 -1;33683 -1;33774 -1;34218 -1;34323 -1;33693 -1;33784 -1;34229 -1;34334 -1;34480 -1;34552 -1;34614 -1;34664 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06897 B07872.121;25106 B07872.197;25291 B07872.152;25464 B07872.176;25554 B07872.153;28726 B07872.189;28870 B07872.154;29432 B07872.177;29601 B07872.155;28735 B07872.198;28879 B07872.156;29442 B07872.178;29611 B07872.157;31556 B07872.190;31607 B07872.158;31946 B07872.179;32007 B07872.159;32435 B07872.195;32493 B07872.160;32977 B07872.180;33046 B07872.161;33683 B07872.191;33774 B07872.162;34218 B07872.181;34323 B07872.163;33693 B07872.196;33784 B07872.164;34229 B07872.182;34334 B07872.165;34480 B07872.192;34552 B07872.166;34614 B07872.183;34664 B07872.167"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03458 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1490899) 67108864, degreeTerms% "03458 1;03463 -1;06909 -1;08196 -1;10772 -1;11679 -1;10817 -1;11724 -1;14156 -1;14459 -1;13287 -1;14586 -1;14933 -1;15351 -1;15039 -1;15401 -1;15608 -1;15778 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03463 B07872.104;06909 B07872.121;08196 B07872.106;10772 B07872.205;11679 B07872.108;10817 B07872.215;11724 B07872.110;14156 B07872.124;14459 B07872.112;13287 B07872.125;14586 B07872.199;14933 B07872.206;15351 B07872.116;15039 B07872.216;15401 B07872.200;15608 B07872.128;15778 B07872.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03458 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-312571) 33554432, degreeTerms% "03458 1;03462 -1;06991 -1;08196 -1;10881 -1;11679 -1;10908 -1;11724 -1;14266 -1;14459 -1;13380 -1;14586 -1;15061 -1;15351 -1;15112 -1;15401 -1;15675 -1;15778 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03462 B07872.104;06991 B07872.105;08196 B07872.106;10881 B07872.211;11679 B07872.108;10908 B07872.222;11724 B07872.110;14266 B07872.111;14459 B07872.112;13380 B07872.113;14586 B07872.199;15061 B07872.212;15351 B07872.116;15112 B07872.226;15401 B07872.200;15675 B07872.119;15778 B07872.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03458 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-101689) 8388608, degreeTerms% "03458 1;03461 -1;08926 -1;10772 -1;10881 -1;11679 -1;13398 -1;14156 -1;14266 -1;14459 -1;13843 -1;14933 -1;15061 -1;15351 -1;15430 -1;15608 -1;15675 -1;15778 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03461 B07872.104;08926 B07872.130;10772 B07872.205;10881 B07872.211;11679 B07872.108;13398 B07872.209;14156 B07872.124;14266 B07872.111;14459 B07872.112;13843 B07872.132;14933 B07872.206;15061 B07872.212;15351 B07872.116;15430 B07872.210;15608 B07872.128;15675 B07872.119;15778 B07872.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03458 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-917557) 67108864, degreeTerms% "03458 1;03460 -1;08993 -1;10817 -1;10908 -1;11724 -1;13398 -1;14156 -1;14266 -1;14459 -1;13930 -1;15039 -1;15112 -1;15401 -1;15430 -1;15608 -1;15675 -1;15778 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03460 B07872.104;08993 B07872.201;10817 B07872.215;10908 B07872.222;11724 B07872.110;13398 B07872.209;14156 B07872.124;14266 B07872.111;14459 B07872.112;13930 B07872.135;15039 B07872.216;15112 B07872.226;15401 B07872.200;15430 B07872.210;15608 B07872.128;15675 B07872.119;15778 B07872.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03458 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-780635) 67108864, degreeTerms% "03458 1;03459 -1;12130 -1;13287 -1;13380 -1;14586 -1;13843 -1;14933 -1;15061 -1;15351 -1;13930 -1;15039 -1;15112 -1;15401 -1;15430 -1;15608 -1;15675 -1;15778 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03459 B07872.104;12130 B07872.134;13287 B07872.125;13380 B07872.113;14586 B07872.199;13843 B07872.132;14933 B07872.206;15061 B07872.212;15351 B07872.116;13930 B07872.135;15039 B07872.216;15112 B07872.226;15401 B07872.200;15430 B07872.210;15608 B07872.128;15675 B07872.119;15778 B07872.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06903 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-338147) 33554432, degreeTerms% "06903 1;06909 -1;16655 -1;17432 -1;18798 -1;19860 -1;18806 -1;19869 -1;23135 -1;23462 -1;22460 -1;24443 -1;26390 -1;27257 -1;26408 -1;27268 -1;30727 -1;31265 -1;25293 -1;25556 -1;28873 -1;29604 -1;28882 -1;29614 -1;31608 -1;32008 -1;32494 -1;33047 -1;33775 -1;34324 -1;33785 -1;34335 -1;34553 -1;34665 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06909 B07872.121;16655 B07872.136;17432 B07872.137;18798 B07872.213;19860 B07872.139;18806 B07872.217;19869 B07872.141;23135 B07872.142;23462 B07872.143;22460 B07872.144;24443 B07872.202;26390 B07872.214;27257 B07872.147;26408 B07872.218;27268 B07872.203;30727 B07872.150;31265 B07872.151;25293 B07872.152;25556 B07872.153;28873 B07872.154;29604 B07872.155;28882 B07872.156;29614 B07872.157;31608 B07872.158;32008 B07872.159;32494 B07872.160;33047 B07872.161;33775 B07872.162;34324 B07872.163;33785 B07872.164;34335 B07872.165;34553 B07872.166;34665 B07872.167"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06903 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-66499) 33554432, degreeTerms% "06903 1;06908 -1;17267 -1;17432 -1;19679 -1;19860 -1;19688 -1;19869 -1;23387 -1;23462 -1;24389 -1;24443 -1;27139 -1;27257 -1;27158 -1;27268 -1;31206 -1;31265 -1;25466 -1;25556 -1;29435 -1;29604 -1;29445 -1;29614 -1;31950 -1;32008 -1;32978 -1;33047 -1;34219 -1;34324 -1;34230 -1;34335 -1;34615 -1;34665 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06908 B07872.121;17267 B07872.168;17432 B07872.137;19679 B07872.169;19860 B07872.139;19688 B07872.170;19869 B07872.141;23387 B07872.171;23462 B07872.143;24389 B07872.172;24443 B07872.202;27139 B07872.173;27257 B07872.147;27158 B07872.174;27268 B07872.203;31206 B07872.175;31265 B07872.151;25466 B07872.176;25556 B07872.153;29435 B07872.177;29604 B07872.155;29445 B07872.178;29614 B07872.157;31950 B07872.179;32008 B07872.159;32978 B07872.180;33047 B07872.161;34219 B07872.181;34324 B07872.163;34230 B07872.182;34335 B07872.165;34615 B07872.183;34665 B07872.167"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06903 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-817817) 67108864, degreeTerms% "06903 1;06907 -1;18563 -1;18798 -1;19679 -1;19860 -1;22858 -1;23135 -1;23387 -1;23462 -1;26223 -1;26390 -1;27139 -1;27257 -1;30678 -1;30727 -1;31206 -1;31265 -1;28729 -1;28873 -1;29435 -1;29604 -1;31560 -1;31608 -1;31950 -1;32008 -1;33684 -1;33775 -1;34219 -1;34324 -1;34481 -1;34553 -1;34615 -1;34665 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06907 B07872.121;18563 B07872.185;18798 B07872.213;19679 B07872.169;19860 B07872.139;22858 B07872.186;23135 B07872.142;23387 B07872.171;23462 B07872.143;26223 B07872.187;26390 B07872.214;27139 B07872.173;27257 B07872.147;30678 B07872.188;30727 B07872.150;31206 B07872.175;31265 B07872.151;28729 B07872.189;28873 B07872.154;29435 B07872.177;29604 B07872.155;31560 B07872.190;31608 B07872.158;31950 B07872.179;32008 B07872.159;33684 B07872.191;33775 B07872.162;34219 B07872.181;34324 B07872.163;34481 B07872.192;34553 B07872.166;34615 B07872.183;34665 B07872.167"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06903 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-290125) 33554432, degreeTerms% "06903 1;06906 -1;18580 -1;18806 -1;19688 -1;19869 -1;22858 -1;23135 -1;23387 -1;23462 -1;26250 -1;26408 -1;27158 -1;27268 -1;30678 -1;30727 -1;31206 -1;31265 -1;28738 -1;28882 -1;29445 -1;29614 -1;31560 -1;31608 -1;31950 -1;32008 -1;33694 -1;33785 -1;34230 -1;34335 -1;34481 -1;34553 -1;34615 -1;34665 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06906 B07872.121;18580 B07872.204;18806 B07872.217;19688 B07872.170;19869 B07872.141;22858 B07872.186;23135 B07872.142;23387 B07872.171;23462 B07872.143;26250 B07872.194;26408 B07872.218;27158 B07872.174;27268 B07872.203;30678 B07872.188;30727 B07872.150;31206 B07872.175;31265 B07872.151;28738 B07872.198;28882 B07872.156;29445 B07872.178;29614 B07872.157;31560 B07872.190;31608 B07872.158;31950 B07872.179;32008 B07872.159;33694 B07872.196;33785 B07872.164;34230 B07872.182;34335 B07872.165;34481 B07872.192;34553 B07872.166;34615 B07872.183;34665 B07872.167"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06903 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (408673) 67108864, degreeTerms% "06903 1;06905 -1;22011 -1;22460 -1;24389 -1;24443 -1;26223 -1;26390 -1;27139 -1;27257 -1;26250 -1;26408 -1;27158 -1;27268 -1;30678 -1;30727 -1;31206 -1;31265 -1;32436 -1;32494 -1;32978 -1;33047 -1;33684 -1;33775 -1;34219 -1;34324 -1;33694 -1;33785 -1;34230 -1;34335 -1;34481 -1;34553 -1;34615 -1;34665 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06905 B07872.121;22011 B07872.193;22460 B07872.144;24389 B07872.172;24443 B07872.202;26223 B07872.187;26390 B07872.214;27139 B07872.173;27257 B07872.147;26250 B07872.194;26408 B07872.218;27158 B07872.174;27268 B07872.203;30678 B07872.188;30727 B07872.150;31206 B07872.175;31265 B07872.151;32436 B07872.195;32494 B07872.160;32978 B07872.180;33047 B07872.161;33684 B07872.191;33775 B07872.162;34219 B07872.181;34324 B07872.163;33694 B07872.196;33785 B07872.164;34230 B07872.182;34335 B07872.165;34481 B07872.192;34553 B07872.166;34615 B07872.183;34665 B07872.167"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08048
end
end
