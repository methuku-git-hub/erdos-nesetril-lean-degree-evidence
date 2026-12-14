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
