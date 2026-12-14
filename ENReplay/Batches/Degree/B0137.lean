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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08640
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07402 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-582085) 67108864, degreeTerms% "07402 1;07403 -1;24211 -1;24626 -1;25235 -1;25307 -1;27600 -2;27722 -2;28651 -2;28916 -2;32417 -1;32523 -1;32957 -1;33084 -1;32551 -1;34715 -1;34833 -1;34862 -1;35086 -2;35137 -2;35393 -2;35454 -2;35534 -1;35579 -1;35606 -1;35639 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07403 B08640.123;24211 B08640.124;24626 B08640.74;25235 B08640.102;25307 B08640.75;27600 B08640.117;27722 B08640.133;28651 B08640.103;28916 B08640.77;27600 B08640.125;27722 B08640.136;28651 B08640.104;28916 B08640.79;32417 B08640.118;32523 B08640.80;32957 B08640.105;33084 B08640.81;32551 B08640.126;34715 B08640.130;34833 B08640.110;34862 B08640.91;35086 B08640.121;35137 B08640.92;35393 B08640.111;35454 B08640.93;35086 B08640.127;35137 B08640.94;35393 B08640.112;35454 B08640.95;35534 B08640.122;35579 B08640.96;35606 B08640.113;35639 B08640.97"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-582085) 67108864, degreeTerms% "07402 1;07403 -1;24211 -1;24626 -1;25235 -1;25307 -1;27600 -2;27722 -2;28651 -2;28916 -2;32417 -1;32523 -1;32957 -1;33084 -1;32551 -1;34715 -1;34833 -1;34862 -1;35086 -2;35137 -2;35393 -2;35454 -2;35534 -1;35579 -1;35606 -1;35639 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (7144177) 67108864, degreeTerms% "01698 1;01707 -1;04321 -1;04450 -1;07714 -1;08070 -1;07783 -2;08109 -2;11118 -2;11528 -2;11171 -1;11578 -1;11789 -1;11884 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01707 B08640.141;04321 B08640.142;04450 B08640.143;07714 B08640.144;08070 B08640.145;07783 B08640.146;08109 B08640.147;11118 B08640.148;11528 B08640.149;07783 B08640.150;08109 B08640.151;11118 B08640.152;11528 B08640.153;11171 B08640.154;11578 B08640.155;11789 B08640.156;11884 B08640.157"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-913481) 16777216, degreeTerms% "01698 1;01703 -1;04363 -1;04450 -1;07825 -1;08070 -1;07843 -2;08109 -2;11199 -2;11528 -2;11231 -1;11578 -1;11824 -1;11884 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01703 B08640.141;04363 B08640.158;04450 B08640.143;07825 B08640.159;08070 B08640.145;07843 B08640.160;08109 B08640.147;11199 B08640.161;11528 B08640.149;07843 B08640.162;08109 B08640.151;11199 B08640.163;11528 B08640.153;11231 B08640.164;11578 B08640.155;11824 B08640.165;11884 B08640.157"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2464953) 33554432, degreeTerms% "01698 1;01700 -1;07410 -1;07714 -1;07825 -1;08070 -1;10932 -2;11118 -2;11199 -2;11528 -2;11763 -1;11789 -1;11824 -1;11884 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01700 B08640.141;07410 B08640.166;07714 B08640.144;07825 B08640.159;08070 B08640.145;10932 B08640.167;11118 B08640.148;11199 B08640.161;11528 B08640.149;10932 B08640.168;11118 B08640.152;11199 B08640.163;11528 B08640.153;11763 B08640.169;11789 B08640.156;11824 B08640.165;11884 B08640.157"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-193061) 67108864, degreeTerms% "01698 1;01699 -1;07440 -1;07783 -1;07843 -1;08109 -1;10932 -1;11118 -1;11199 -1;11528 -1;10957 -1;11171 -1;11231 -1;11578 -1;11763 -1;11789 -1;11824 -1;11884 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01699 B08640.170;07440 B08640.171;07783 B08640.146;07843 B08640.160;08109 B08640.147;10932 B08640.167;11118 B08640.148;11199 B08640.161;11528 B08640.149;10957 B08640.172;11171 B08640.154;11231 B08640.164;11578 B08640.155;11763 B08640.169;11789 B08640.156;11824 B08640.165;11884 B08640.157"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-193061) 67108864, degreeTerms% "01698 1;01699 -1;07440 -1;07783 -1;07843 -1;08109 -1;10932 -1;11118 -1;11199 -1;11528 -1;10957 -1;11171 -1;11231 -1;11578 -1;11763 -1;11789 -1;11824 -1;11884 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (381729) 67108864, degreeTerms% "07407 1;07412 -1;17056 -1;17516 -1;18986 -1;20362 -1;20205 -1;20656 -1;23689 -1;23913 -1;24756 -2;25310 -2;26106 -2;28919 -2;29709 -2;29915 -2;33172 -2;33843 -2;30485 -1;35146 -1;30631 -1;35660 -1;35708 -1;35746 -1;35807 -1;35852 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07412 B08640.173;17056 B08640.174;17516 B08640.175;18986 B08640.176;20362 B08640.177;20205 B08640.178;20656 B08640.179;23689 B08640.180;23913 B08640.181;24756 B08640.182;25310 B08640.183;26106 B08640.184;28919 B08640.185;29709 B08640.186;29915 B08640.187;33172 B08640.188;33843 B08640.189;24756 B08640.190;25310 B08640.191;26106 B08640.192;28919 B08640.193;29709 B08640.194;29915 B08640.195;33172 B08640.196;33843 B08640.197;30485 B08640.198;35146 B08640.199;30631 B08640.200;35660 B08640.201;35708 B08640.202;35746 B08640.203;35807 B08640.204;35852 B08640.205"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1310337) 16777216, degreeTerms% "07407 1;07411 -1;17073 -1;17516 -1;18993 -1;20362 -1;20225 -1;20656 -1;23712 -1;23913 -1;24786 -2;25310 -2;26116 -2;28919 -2;29733 -2;29915 -2;33199 -2;33843 -2;30492 -1;35146 -1;30639 -1;35660 -1;35719 -1;35746 -1;35818 -1;35852 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07411 B08640.173;17073 B08640.206;17516 B08640.175;18993 B08640.207;20362 B08640.177;20225 B08640.208;20656 B08640.179;23712 B08640.209;23913 B08640.181;24786 B08640.210;25310 B08640.183;26116 B08640.211;28919 B08640.185;29733 B08640.212;29915 B08640.187;33199 B08640.213;33843 B08640.189;24786 B08640.214;25310 B08640.191;26116 B08640.215;28919 B08640.193;29733 B08640.216;29915 B08640.195;33199 B08640.217;33843 B08640.197;30492 B08640.218;35146 B08640.199;30639 B08640.219;35660 B08640.201;35719 B08640.220;35746 B08640.203;35818 B08640.221;35852 B08640.205"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2950045968590316679310688059566503665) 48576533260022579878717058408018608128, degreeTerms% "07407 1;07410 -1;17667 -1;18986 -1;18993 -1;20362 -1;23611 -1;23689 -1;23712 -1;23913 -1;19198 -2;26106 -2;26116 -2;28919 -2;33085 -2;33172 -2;33199 -2;33843 -2;20882 -1;30631 -1;30639 -1;35660 -1;35766 -1;35807 -1;35818 -1;35852 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07410 B08640.173;17667 B08640.222;18986 B08640.176;18993 B08640.207;20362 B08640.177;23611 B08640.223;23689 B08640.180;23712 B08640.209;23913 B08640.181;19198 B08640.224;26106 B08640.184;26116 B08640.211;28919 B08640.185;33085 B08640.225;33172 B08640.188;33199 B08640.213;33843 B08640.189;19198 B08640.226;26106 B08640.192;26116 B08640.215;28919 B08640.193;33085 B08640.227;33172 B08640.196;33199 B08640.217;33843 B08640.197;20882 B08640.228;30631 B08640.200;30639 B08640.219;35660 B08640.201;35766 B08640.229;35807 B08640.204;35818 B08640.221;35852 B08640.205"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (27493530663838006390765978938811273) 3469752375715898562765504172001329152, degreeTerms% "07407 1;07409 -1;19998 -1;20205 -1;20225 -1;20656 -1;23611 -1;23689 -1;23712 -1;23913 -1;29660 -2;29709 -2;29733 -2;29915 -2;33085 -2;33172 -2;33199 -2;33843 -2;35676 -1;35708 -1;35719 -1;35746 -1;35766 -1;35807 -1;35818 -1;35852 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07409 B08640.173;19998 B08640.230;20205 B08640.178;20225 B08640.208;20656 B08640.179;23611 B08640.223;23689 B08640.180;23712 B08640.209;23913 B08640.181;29660 B08640.231;29709 B08640.186;29733 B08640.212;29915 B08640.187;33085 B08640.225;33172 B08640.188;33199 B08640.213;33843 B08640.189;29660 B08640.232;29709 B08640.194;29733 B08640.216;29915 B08640.195;33085 B08640.227;33172 B08640.196;33199 B08640.217;33843 B08640.197;35676 B08640.233;35708 B08640.202;35719 B08640.220;35746 B08640.203;35766 B08640.229;35807 B08640.204;35818 B08640.221;35852 B08640.205"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1175157) 67108864, degreeTerms% "07407 1;07408 -1;18829 -1;24756 -1;24786 -1;25310 -1;19198 -1;26106 -1;26116 -1;28919 -1;29660 -1;29709 -1;29733 -1;29915 -1;33085 -1;33172 -1;33199 -1;33843 -1;20806 -1;30485 -1;30492 -1;35146 -1;20882 -1;30631 -1;30639 -1;35660 -1;35676 -1;35708 -1;35719 -1;35746 -1;35766 -1;35807 -1;35818 -1;35852 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07408 B08640.234;18829 B08640.235;24756 B08640.182;24786 B08640.210;25310 B08640.183;19198 B08640.224;26106 B08640.184;26116 B08640.211;28919 B08640.185;29660 B08640.231;29709 B08640.186;29733 B08640.212;29915 B08640.187;33085 B08640.225;33172 B08640.188;33199 B08640.213;33843 B08640.189;20806 B08640.236;30485 B08640.198;30492 B08640.218;35146 B08640.199;20882 B08640.228;30631 B08640.200;30639 B08640.219;35660 B08640.201;35676 B08640.233;35708 B08640.202;35719 B08640.220;35746 B08640.203;35766 B08640.229;35807 B08640.204;35818 B08640.221;35852 B08640.205"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1175157) 67108864, degreeTerms% "07407 1;07408 -1;18829 -1;24756 -1;24786 -1;25310 -1;19198 -1;26106 -1;26116 -1;28919 -1;29660 -1;29709 -1;29733 -1;29915 -1;33085 -1;33172 -1;33199 -1;33843 -1;20806 -1;30485 -1;30492 -1;35146 -1;20882 -1;30631 -1;30639 -1;35660 -1;35676 -1;35708 -1;35719 -1;35746 -1;35766 -1;35807 -1;35818 -1;35852 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1610817) 16777216, degreeTerms% "01713 1;01723 -1;04327 -1;04455 -1;07727 -1;08082 -1;07725 -1;08080 -1;11124 -1;11534 -1;07789 -1;08114 -1;11131 -1;11541 -1;11129 -1;11539 -1;11795 -1;11890 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01723 B08640.141;04327 B08640.142;04455 B08640.143;07725 B08640.144;08080 B08640.145;07727 B08640.146;08082 B08640.147;11124 B08640.148;11534 B08640.149;07789 B08640.150;08114 B08640.151;11129 B08640.152;11539 B08640.153;11131 B08640.154;11541 B08640.155;11795 B08640.156;11890 B08640.157"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2434507) 67108864, degreeTerms% "01713 1;01719 -1;04369 -1;04455 -1;07832 -1;08082 -1;07830 -1;08080 -1;11205 -1;11534 -1;07849 -1;08114 -1;11212 -1;11541 -1;11210 -1;11539 -1;11829 -1;11890 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01719 B08640.141;04369 B08640.158;04455 B08640.143;07830 B08640.159;08080 B08640.145;07832 B08640.160;08082 B08640.147;11205 B08640.161;11534 B08640.149;07849 B08640.162;08114 B08640.151;11210 B08640.163;11539 B08640.153;11212 B08640.164;11541 B08640.155;11829 B08640.165;11890 B08640.157"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-222367) 4194304, degreeTerms% "01713 1;01715 -1;07417 -1;07727 -1;07832 -1;08082 -1;10935 -1;11124 -1;11205 -1;11534 -1;10942 -1;11131 -1;11212 -1;11541 -1;11766 -1;11795 -1;11829 -1;11890 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01715 B08640.141;07417 B08640.171;07727 B08640.146;07832 B08640.160;08082 B08640.147;10935 B08640.167;11124 B08640.148;11205 B08640.161;11534 B08640.149;10942 B08640.172;11131 B08640.154;11212 B08640.164;11541 B08640.155;11766 B08640.169;11795 B08640.156;11829 B08640.165;11890 B08640.157"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows08768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1383093) 67108864, degreeTerms% "01713 1;01716 -1;07415 -1;07725 -1;07830 -1;08080 -1;10935 -1;11124 -1;11205 -1;11534 -1;10940 -1;11129 -1;11210 -1;11539 -1;11766 -1;11795 -1;11829 -1;11890 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01716 B08640.141;07415 B08640.166;07725 B08640.144;07830 B08640.159;08080 B08640.145;10935 B08640.167;11124 B08640.148;11205 B08640.161;11534 B08640.149;10940 B08640.168;11129 B08640.152;11210 B08640.163;11539 B08640.153;11766 B08640.169;11795 B08640.156;11829 B08640.165;11890 B08640.157"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (449821) 67108864, degreeTerms% "01713 1;01714 -1;07446 -1;07789 -1;07849 -1;08114 -1;10942 -1;11131 -1;11212 -1;11541 -1;10940 -1;11129 -1;11210 -1;11539 -1;11766 -1;11795 -1;11829 -1;11890 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01714 B08640.141;07446 B08640.237;07789 B08640.150;07849 B08640.162;08114 B08640.151;10940 B08640.168;11129 B08640.152;11210 B08640.163;11539 B08640.153;10942 B08640.172;11131 B08640.154;11212 B08640.164;11541 B08640.155;11766 B08640.169;11795 B08640.156;11829 B08640.165;11890 B08640.157"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2142603) 67108864, degreeTerms% "07413 1;07419 -1;17057 -1;17517 -1;18990 -1;20364 -1;20207 -1;20658 -1;23691 -1;23915 -1;24757 -1;25311 -1;26110 -1;28921 -1;29710 -1;29916 -1;33173 -1;33844 -1;24759 -1;25312 -1;26111 -1;28922 -1;29711 -1;29917 -1;33174 -1;33845 -1;30488 -1;35147 -1;30635 -1;35661 -1;35709 -1;35747 -1;35808 -1;35853 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07419 B08640.173;17057 B08640.174;17517 B08640.175;18990 B08640.176;20364 B08640.177;20207 B08640.178;20658 B08640.179;23691 B08640.180;23915 B08640.181;24757 B08640.182;25311 B08640.183;26110 B08640.184;28921 B08640.185;29710 B08640.186;29916 B08640.187;33173 B08640.188;33844 B08640.189;24759 B08640.190;25312 B08640.191;26111 B08640.192;28922 B08640.193;29711 B08640.194;29917 B08640.195;33174 B08640.196;33845 B08640.197;30488 B08640.198;35147 B08640.199;30635 B08640.200;35661 B08640.201;35709 B08640.202;35747 B08640.203;35808 B08640.204;35853 B08640.205"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-431621) 33554432, degreeTerms% "07413 1;07418 -1;17074 -1;17517 -1;18998 -1;20364 -1;20226 -1;20658 -1;23713 -1;23915 -1;24787 -1;25311 -1;26122 -1;28921 -1;29734 -1;29916 -1;33200 -1;33844 -1;24788 -1;25312 -1;26124 -1;28922 -1;29735 -1;29917 -1;33201 -1;33845 -1;30496 -1;35147 -1;30642 -1;35661 -1;35720 -1;35747 -1;35819 -1;35853 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07418 B08640.173;17074 B08640.206;17517 B08640.175;18998 B08640.207;20364 B08640.177;20226 B08640.208;20658 B08640.179;23713 B08640.209;23915 B08640.181;24787 B08640.210;25311 B08640.183;26122 B08640.211;28921 B08640.185;29734 B08640.212;29916 B08640.187;33200 B08640.213;33844 B08640.189;24788 B08640.214;25312 B08640.191;26124 B08640.215;28922 B08640.193;29735 B08640.216;29917 B08640.195;33201 B08640.217;33845 B08640.197;30496 B08640.218;35147 B08640.199;30642 B08640.219;35661 B08640.201;35720 B08640.220;35747 B08640.203;35819 B08640.221;35853 B08640.205"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (5674372657570125208882196867587591) 72168616321593328056608810185261056, degreeTerms% "07413 1;07417 -1;17670 -1;18990 -1;18998 -1;20364 -1;23612 -1;23691 -1;23713 -1;23915 -1;19202 -1;26110 -1;26122 -1;28921 -1;33086 -1;33173 -1;33200 -1;33844 -1;19205 -1;26111 -1;26124 -1;28922 -1;33087 -1;33174 -1;33201 -1;33845 -1;20885 -1;30635 -1;30642 -1;35661 -1;35769 -1;35808 -1;35819 -1;35853 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07417 B08640.173;17670 B08640.222;18990 B08640.176;18998 B08640.207;20364 B08640.177;23612 B08640.223;23691 B08640.180;23713 B08640.209;23915 B08640.181;19202 B08640.224;26110 B08640.184;26122 B08640.211;28921 B08640.185;33086 B08640.225;33173 B08640.188;33200 B08640.213;33844 B08640.189;19205 B08640.226;26111 B08640.192;26124 B08640.215;28922 B08640.193;33087 B08640.227;33174 B08640.196;33201 B08640.217;33845 B08640.197;20885 B08640.228;30635 B08640.200;30642 B08640.219;35661 B08640.201;35769 B08640.229;35808 B08640.204;35819 B08640.221;35853 B08640.205"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1990587215944993484835100786136823011) 13856374333745918986868891555570122752, degreeTerms% "07413 1;07416 -1;19999 -1;20207 -1;20226 -1;20658 -1;23612 -1;23691 -1;23713 -1;23915 -1;29661 -1;29710 -1;29734 -1;29916 -1;33086 -1;33173 -1;33200 -1;33844 -1;29662 -1;29711 -1;29735 -1;29917 -1;33087 -1;33174 -1;33201 -1;33845 -1;35679 -1;35709 -1;35720 -1;35747 -1;35769 -1;35808 -1;35819 -1;35853 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07416 B08640.173;19999 B08640.230;20207 B08640.178;20226 B08640.208;20658 B08640.179;23612 B08640.223;23691 B08640.180;23713 B08640.209;23915 B08640.181;29661 B08640.238;29710 B08640.186;29734 B08640.212;29916 B08640.187;33086 B08640.225;33173 B08640.188;33200 B08640.213;33844 B08640.189;29662 B08640.232;29711 B08640.194;29735 B08640.216;29917 B08640.195;33087 B08640.227;33174 B08640.196;33201 B08640.217;33845 B08640.197;35679 B08640.233;35709 B08640.202;35720 B08640.220;35747 B08640.203;35769 B08640.229;35808 B08640.204;35819 B08640.221;35853 B08640.205"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (889761) 67108864, degreeTerms% "07413 1;07415 -1;18832 -1;24757 -1;24787 -1;25311 -1;19202 -1;26110 -1;26122 -1;28921 -1;29661 -1;29710 -1;29734 -1;29916 -1;33086 -1;33173 -1;33200 -1;33844 -1;20809 -1;30488 -1;30496 -1;35147 -1;20885 -1;30635 -1;30642 -1;35661 -1;35679 -1;35709 -1;35720 -1;35747 -1;35769 -1;35808 -1;35819 -1;35853 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07415 B08640.173;18832 B08640.235;24757 B08640.182;24787 B08640.210;25311 B08640.183;19202 B08640.224;26110 B08640.184;26122 B08640.211;28921 B08640.185;29661 B08640.238;29710 B08640.186;29734 B08640.212;29916 B08640.187;33086 B08640.225;33173 B08640.188;33200 B08640.213;33844 B08640.189;20809 B08640.236;30488 B08640.198;30496 B08640.218;35147 B08640.199;20885 B08640.228;30635 B08640.200;30642 B08640.219;35661 B08640.201;35679 B08640.233;35709 B08640.202;35720 B08640.220;35747 B08640.203;35769 B08640.229;35808 B08640.204;35819 B08640.221;35853 B08640.205"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1766625) 67108864, degreeTerms% "07413 1;07414 -1;18835 -1;24759 -1;24788 -1;25312 -1;19205 -1;26111 -1;26124 -1;28922 -1;29662 -1;29711 -1;29735 -1;29917 -1;33087 -1;33174 -1;33201 -1;33845 -1;20809 -1;30488 -1;30496 -1;35147 -1;20885 -1;30635 -1;30642 -1;35661 -1;35679 -1;35709 -1;35720 -1;35747 -1;35769 -1;35808 -1;35819 -1;35853 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07414 B08640.173;18835 B08640.239;24759 B08640.190;24788 B08640.214;25312 B08640.191;19205 B08640.226;26111 B08640.192;26124 B08640.215;28922 B08640.193;29662 B08640.232;29711 B08640.194;29735 B08640.216;29917 B08640.195;33087 B08640.227;33174 B08640.196;33201 B08640.217;33845 B08640.197;20809 B08640.236;30488 B08640.198;30496 B08640.218;35147 B08640.199;20885 B08640.228;30635 B08640.200;30642 B08640.219;35661 B08640.201;35679 B08640.233;35709 B08640.202;35720 B08640.220;35747 B08640.203;35769 B08640.229;35808 B08640.204;35819 B08640.221;35853 B08640.205"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01730 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-107) 32768, degreeTerms% "01730 1;01735 -1;04339 -1;04460 -1;07733 -1;08088 -1;07803 -2;08120 -2;11138 -2;11548 -2;11184 -1;11584 -1;11811 -1;11896 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01735 B08640.240;04339 B08640.142;04460 B08640.143;07733 B08640.144;08088 B08640.145;07803 B08640.146;08120 B08640.147;11138 B08640.148;11548 B08640.149;07803 B08640.150;08120 B08640.151;11138 B08640.152;11548 B08640.153;11184 B08640.154;11584 B08640.155;11811 B08640.156;11896 B08640.157"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-107) 32768, degreeTerms% "01730 1;01735 -1;04339 -1;04460 -1;07733 -1;08088 -1;07803 -2;08120 -2;11138 -2;11548 -2;11184 -1;11584 -1;11811 -1;11896 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01730 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3238011) 67108864, degreeTerms% "01730 1;01732 -1;07423 -1;07733 -2;08088 -1;10938 -2;11138 -4;11548 -2;11768 -1;11811 -2;11896 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01732 B08640.141;07423 B08640.166;07733 B08640.144;07733 B08640.159;08088 B08640.145;10938 B08640.241;11138 B08640.148;11138 B08640.161;11548 B08640.149;10938 B08640.242;11138 B08640.152;11138 B08640.163;11548 B08640.153;11768 B08640.243;11811 B08640.156;11811 B08640.165;11896 B08640.157"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01730 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (103417) 67108864, degreeTerms% "01730 1;01731 -1;07453 -1;07803 -2;08120 -1;10938 -1;11138 -2;11548 -1;10963 -1;11184 -2;11584 -1;11768 -1;11811 -2;11896 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01731 B08640.170;07453 B08640.171;07803 B08640.146;07803 B08640.160;08120 B08640.147;10938 B08640.241;11138 B08640.148;11138 B08640.161;11548 B08640.149;10963 B08640.172;11184 B08640.154;11184 B08640.164;11584 B08640.155;11768 B08640.243;11811 B08640.156;11811 B08640.165;11896 B08640.157"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (103417) 67108864, degreeTerms% "01730 1;01731 -1;07453 -1;07803 -2;08120 -1;10938 -1;11138 -2;11548 -1;10963 -1;11184 -2;11584 -1;11768 -1;11811 -2;11896 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-105378912607421984098598058392686453) 6928187166872959493434445777785061376, degreeTerms% "07420 1;07424 -1;17059 -1;17518 -1;18987 -1;20365 -1;20208 -1;20659 -1;23692 -1;23916 -1;24760 -2;25313 -2;26107 -2;28923 -2;29712 -2;29918 -2;33175 -2;33846 -2;30486 -1;35148 -1;30633 -1;35662 -1;35710 -1;35748 -1;35809 -1;35854 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07424 B08640.244;17059 B08640.174;17518 B08640.175;18987 B08640.176;20365 B08640.177;20208 B08640.178;20659 B08640.179;23692 B08640.180;23916 B08640.181;24760 B08640.182;25313 B08640.183;26107 B08640.184;28923 B08640.185;29712 B08640.186;29918 B08640.187;33175 B08640.188;33846 B08640.189;24760 B08640.190;25313 B08640.191;26107 B08640.192;28923 B08640.193;29712 B08640.194;29918 B08640.195;33175 B08640.196;33846 B08640.197;30486 B08640.198;35148 B08640.199;30633 B08640.200;35662 B08640.201;35710 B08640.202;35748 B08640.203;35809 B08640.204;35854 B08640.205"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1020737) 67108864, degreeTerms% "07420 1;07424 -1;17059 -1;17518 -1;18987 -1;20365 -1;20208 -1;20659 -1;23692 -1;23916 -1;24760 -2;25313 -2;26107 -2;28923 -2;29712 -2;29918 -2;33175 -2;33846 -2;30486 -1;35148 -1;30633 -1;35662 -1;35710 -1;35748 -1;35809 -1;35854 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (24533790496744580331539111980277603) 1154697861145493248905740962964176896, degreeTerms% "07420 1;07423 -1;17668 -1;18987 -2;20365 -1;23613 -1;23692 -2;23916 -1;19199 -2;26107 -4;28923 -2;33088 -2;33175 -4;33846 -2;20883 -1;30633 -2;35662 -1;35767 -1;35809 -2;35854 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07423 B08640.173;17668 B08640.222;18987 B08640.176;18987 B08640.207;20365 B08640.177;23613 B08640.223;23692 B08640.180;23692 B08640.209;23916 B08640.181;19199 B08640.224;26107 B08640.184;26107 B08640.211;28923 B08640.185;33088 B08640.225;33175 B08640.188;33175 B08640.213;33846 B08640.189;19199 B08640.226;26107 B08640.192;26107 B08640.215;28923 B08640.193;33088 B08640.227;33175 B08640.196;33175 B08640.217;33846 B08640.197;20883 B08640.228;30633 B08640.200;30633 B08640.219;35662 B08640.201;35767 B08640.229;35809 B08640.204;35809 B08640.221;35854 B08640.205"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-189708922198169912237822891632832401) 13856374333745918986868891555570122752, degreeTerms% "07420 1;07422 -1;20000 -1;20208 -2;20659 -1;23613 -1;23692 -2;23916 -1;29663 -2;29712 -4;29918 -2;33088 -2;33175 -4;33846 -2;35677 -1;35710 -2;35748 -1;35767 -1;35809 -2;35854 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07422 B08640.173;20000 B08640.230;20208 B08640.178;20208 B08640.208;20659 B08640.179;23613 B08640.223;23692 B08640.180;23692 B08640.209;23916 B08640.181;29663 B08640.231;29712 B08640.186;29712 B08640.212;29918 B08640.187;33088 B08640.225;33175 B08640.188;33175 B08640.213;33846 B08640.189;29663 B08640.232;29712 B08640.194;29712 B08640.216;29918 B08640.195;33088 B08640.227;33175 B08640.196;33175 B08640.217;33846 B08640.197;35677 B08640.233;35710 B08640.202;35710 B08640.220;35748 B08640.203;35767 B08640.229;35809 B08640.204;35809 B08640.221;35854 B08640.205"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-489180618627917735675076092637598675) 13856374333745918986868891555570122752, degreeTerms% "07420 1;07421 -1;18830 -1;24760 -2;25313 -1;19199 -1;26107 -2;28923 -1;29663 -1;29712 -2;29918 -1;33088 -1;33175 -2;33846 -1;20807 -1;30486 -2;35148 -1;20883 -1;30633 -2;35662 -1;35677 -1;35710 -2;35748 -1;35767 -1;35809 -2;35854 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07421 B08640.234;18830 B08640.235;24760 B08640.182;24760 B08640.210;25313 B08640.183;19199 B08640.224;26107 B08640.184;26107 B08640.211;28923 B08640.185;29663 B08640.231;29712 B08640.186;29712 B08640.212;29918 B08640.187;33088 B08640.225;33175 B08640.188;33175 B08640.213;33846 B08640.189;20807 B08640.236;30486 B08640.198;30486 B08640.218;35148 B08640.199;20883 B08640.228;30633 B08640.200;30633 B08640.219;35662 B08640.201;35677 B08640.233;35710 B08640.202;35710 B08640.220;35748 B08640.203;35767 B08640.229;35809 B08640.204;35809 B08640.221;35854 B08640.205"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2369187) 67108864, degreeTerms% "07420 1;07421 -1;18830 -1;24760 -2;25313 -1;19199 -1;26107 -2;28923 -1;29663 -1;29712 -2;29918 -1;33088 -1;33175 -2;33846 -1;20807 -1;30486 -2;35148 -1;20883 -1;30633 -2;35662 -1;35677 -1;35710 -2;35748 -1;35767 -1;35809 -2;35854 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2851937) 67108864, degreeTerms% "01741 1;01747 -1;04346 -1;04464 -1;07740 -1;08098 -1;07796 -1;08096 -1;11145 -1;11553 -1;07810 -1;08124 -1;11152 -1;11559 -1;11177 -1;11557 -1;11818 -1;11901 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01747 B08640.141;04346 B08640.245;04464 B08640.143;07796 B08640.159;08096 B08640.145;07740 B08640.160;08098 B08640.246;11145 B08640.247;11553 B08640.149;07810 B08640.248;08124 B08640.151;11177 B08640.163;11557 B08640.153;11152 B08640.164;11559 B08640.249;11818 B08640.250;11901 B08640.157"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-383283) 67108864, degreeTerms% "01741 1;01748 -1;04345 -1;04464 -1;07798 -1;08098 -1;07738 -1;08096 -1;11144 -1;11553 -1;07809 -1;08124 -1;11179 -1;11559 -1;11150 -1;11557 -1;11817 -1;11901 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01748 B08640.251;04345 B08640.142;04464 B08640.143;07738 B08640.144;08096 B08640.145;07798 B08640.146;08098 B08640.246;11144 B08640.148;11553 B08640.149;07809 B08640.150;08124 B08640.151;11150 B08640.152;11557 B08640.153;11179 B08640.154;11559 B08640.249;11817 B08640.156;11901 B08640.157"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3467351) 33554432, degreeTerms% "01741 1;01743 -1;07429 -1;07740 -1;07798 -1;08098 -1;10948 -1;11145 -1;11144 -1;11553 -1;10952 -1;11152 -1;11179 -1;11559 -1;11771 -1;11818 -1;11817 -1;11901 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01743 B08640.141;07429 B08640.252;07798 B08640.146;07740 B08640.160;08098 B08640.246;10948 B08640.167;11144 B08640.148;11145 B08640.247;11553 B08640.149;10952 B08640.253;11179 B08640.154;11152 B08640.164;11559 B08640.249;11771 B08640.169;11817 B08640.156;11818 B08640.250;11901 B08640.157"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-218409) 67108864, degreeTerms% "01741 1;01744 -1;07427 -1;07796 -1;07738 -1;08096 -1;10948 -1;11145 -1;11144 -1;11553 -1;10950 -1;11177 -1;11150 -1;11557 -1;11771 -1;11818 -1;11817 -1;11901 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01744 B08640.141;07427 B08640.166;07738 B08640.144;07796 B08640.159;08096 B08640.145;10948 B08640.167;11144 B08640.148;11145 B08640.247;11553 B08640.149;10950 B08640.168;11150 B08640.152;11177 B08640.163;11557 B08640.153;11771 B08640.169;11817 B08640.156;11818 B08640.250;11901 B08640.157"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-910453) 67108864, degreeTerms% "01741 1;01742 -1;07458 -1;07810 -1;07809 -1;08124 -1;10952 -1;11152 -1;11179 -1;11559 -1;10950 -1;11177 -1;11150 -1;11557 -1;11771 -1;11818 -1;11817 -1;11901 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01742 B08640.141;07458 B08640.237;07809 B08640.150;07810 B08640.248;08124 B08640.151;10950 B08640.168;11150 B08640.152;11177 B08640.163;11557 B08640.153;10952 B08640.253;11179 B08640.154;11152 B08640.164;11559 B08640.249;11771 B08640.169;11817 B08640.156;11818 B08640.250;11901 B08640.157"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (984411778329532011585746360687) 10141204801825835211973625643008, degreeTerms% "07425 1;07431 -1;17060 -1;17519 -1;18992 -1;20367 -1;20209 -1;20661 -1;23693 -1;23918 -1;24761 -1;25314 -1;26113 -1;28925 -1;29713 -1;29919 -1;33176 -1;33847 -1;24762 -1;25315 -1;26115 -1;28926 -1;29714 -1;29920 -1;33177 -1;33848 -1;30490 -1;35149 -1;30637 -1;35663 -1;35711 -1;35749 -1;35810 -1;35855 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07431 B08640.173;17060 B08640.174;17519 B08640.175;18992 B08640.176;20367 B08640.177;20209 B08640.178;20661 B08640.179;23693 B08640.180;23918 B08640.181;24761 B08640.182;25314 B08640.183;26113 B08640.184;28925 B08640.185;29713 B08640.186;29919 B08640.187;33176 B08640.188;33847 B08640.189;24762 B08640.190;25315 B08640.191;26115 B08640.192;28926 B08640.193;29714 B08640.194;29920 B08640.195;33177 B08640.196;33848 B08640.197;30490 B08640.198;35149 B08640.199;30637 B08640.200;35663 B08640.201;35711 B08640.202;35749 B08640.203;35810 B08640.204;35855 B08640.205"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-6872231) 67108864, degreeTerms% "07425 1;07430 -1;17065 -1;17519 -1;18996 -1;20367 -1;20220 -1;20661 -1;23706 -1;23918 -1;24768 -1;25314 -1;26119 -1;28925 -1;29720 -1;29919 -1;33184 -1;33847 -1;24781 -1;25315 -1;26120 -1;28926 -1;29727 -1;29920 -1;33192 -1;33848 -1;30494 -1;35149 -1;30641 -1;35663 -1;35715 -1;35749 -1;35814 -1;35855 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07430 B08640.173;17065 B08640.206;17519 B08640.175;18996 B08640.207;20367 B08640.177;20220 B08640.208;20661 B08640.179;23706 B08640.209;23918 B08640.181;24768 B08640.210;25314 B08640.183;26119 B08640.211;28925 B08640.185;29720 B08640.212;29919 B08640.187;33184 B08640.213;33847 B08640.189;24781 B08640.214;25315 B08640.191;26120 B08640.215;28926 B08640.193;29727 B08640.216;29920 B08640.195;33192 B08640.217;33848 B08640.197;30494 B08640.218;35149 B08640.199;30641 B08640.219;35663 B08640.201;35715 B08640.220;35749 B08640.203;35814 B08640.221;35855 B08640.205"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (13909001884941460301936767578889) 141976867225561692967630759002112, degreeTerms% "07425 1;07429 -1;17671 -1;18992 -1;18996 -1;20367 -1;23614 -1;23693 -1;23706 -1;23918 -1;19203 -1;26113 -1;26119 -1;28925 -1;33089 -1;33176 -1;33184 -1;33847 -1;19206 -1;26115 -1;26120 -1;28926 -1;33090 -1;33177 -1;33192 -1;33848 -1;20886 -1;30637 -1;30641 -1;35663 -1;35770 -1;35810 -1;35814 -1;35855 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07429 B08640.173;17671 B08640.222;18992 B08640.176;18996 B08640.207;20367 B08640.177;23614 B08640.223;23693 B08640.180;23706 B08640.209;23918 B08640.181;19203 B08640.224;26113 B08640.184;26119 B08640.211;28925 B08640.185;33089 B08640.225;33176 B08640.188;33184 B08640.213;33847 B08640.189;19206 B08640.226;26115 B08640.192;26120 B08640.215;28926 B08640.193;33090 B08640.227;33177 B08640.196;33192 B08640.217;33848 B08640.197;20886 B08640.228;30637 B08640.200;30641 B08640.219;35663 B08640.201;35770 B08640.229;35810 B08640.204;35814 B08640.221;35855 B08640.205"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (77116835560605828755290873237) 10141204801825835211973625643008, degreeTerms% "07425 1;07428 -1;20001 -1;20209 -1;20220 -1;20661 -1;23614 -1;23693 -1;23706 -1;23918 -1;29664 -1;29713 -1;29720 -1;29919 -1;33089 -1;33176 -1;33184 -1;33847 -1;29665 -1;29714 -1;29727 -1;29920 -1;33090 -1;33177 -1;33192 -1;33848 -1;35680 -1;35711 -1;35715 -1;35749 -1;35770 -1;35810 -1;35814 -1;35855 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07428 B08640.173;20001 B08640.230;20209 B08640.178;20220 B08640.208;20661 B08640.179;23614 B08640.223;23693 B08640.180;23706 B08640.209;23918 B08640.181;29664 B08640.231;29713 B08640.186;29720 B08640.212;29919 B08640.187;33089 B08640.225;33176 B08640.188;33184 B08640.213;33847 B08640.189;29665 B08640.232;29714 B08640.194;29727 B08640.216;29920 B08640.195;33090 B08640.227;33177 B08640.196;33192 B08640.217;33848 B08640.197;35680 B08640.233;35711 B08640.202;35715 B08640.220;35749 B08640.203;35770 B08640.229;35810 B08640.204;35814 B08640.221;35855 B08640.205"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-674043) 8388608, degreeTerms% "07425 1;07427 -1;18833 -1;24761 -1;24768 -1;25314 -1;19203 -1;26113 -1;26119 -1;28925 -1;29664 -1;29713 -1;29720 -1;29919 -1;33089 -1;33176 -1;33184 -1;33847 -1;20810 -1;30490 -1;30494 -1;35149 -1;20886 -1;30637 -1;30641 -1;35663 -1;35680 -1;35711 -1;35715 -1;35749 -1;35770 -1;35810 -1;35814 -1;35855 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07427 B08640.173;18833 B08640.235;24761 B08640.182;24768 B08640.210;25314 B08640.183;19203 B08640.224;26113 B08640.184;26119 B08640.211;28925 B08640.185;29664 B08640.231;29713 B08640.186;29720 B08640.212;29919 B08640.187;33089 B08640.225;33176 B08640.188;33184 B08640.213;33847 B08640.189;20810 B08640.236;30490 B08640.198;30494 B08640.218;35149 B08640.199;20886 B08640.228;30637 B08640.200;30641 B08640.219;35663 B08640.201;35680 B08640.233;35711 B08640.202;35715 B08640.220;35749 B08640.203;35770 B08640.229;35810 B08640.204;35814 B08640.221;35855 B08640.205"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (872619) 67108864, degreeTerms% "07425 1;07426 -1;18836 -1;24762 -1;24781 -1;25315 -1;19206 -1;26115 -1;26120 -1;28926 -1;29665 -1;29714 -1;29727 -1;29920 -1;33090 -1;33177 -1;33192 -1;33848 -1;20810 -1;30490 -1;30494 -1;35149 -1;20886 -1;30637 -1;30641 -1;35663 -1;35680 -1;35711 -1;35715 -1;35749 -1;35770 -1;35810 -1;35814 -1;35855 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07426 B08640.173;18836 B08640.239;24762 B08640.190;24781 B08640.214;25315 B08640.191;19206 B08640.226;26115 B08640.192;26120 B08640.215;28926 B08640.193;29665 B08640.232;29714 B08640.194;29727 B08640.216;29920 B08640.195;33090 B08640.227;33177 B08640.196;33192 B08640.217;33848 B08640.197;20810 B08640.236;30490 B08640.198;30494 B08640.218;35149 B08640.199;20886 B08640.228;30637 B08640.200;30641 B08640.219;35663 B08640.201;35680 B08640.233;35711 B08640.202;35715 B08640.220;35749 B08640.203;35770 B08640.229;35810 B08640.204;35814 B08640.221;35855 B08640.205"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (68506812525724035623437066355) 1267650600228229401496703205376, degreeTerms% "07432 1;07437 -1;17061 -1;17520 -1;18989 -1;20369 -1;20210 -1;20662 -1;23695 -1;23920 -1;24763 -2;25316 -2;26109 -2;28928 -2;29717 -2;29923 -2;33181 -2;33852 -2;30487 -1;35151 -1;30634 -1;35664 -1;35712 -1;35750 -1;35811 -1;35856 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07437 B08640.173;17061 B08640.174;17520 B08640.175;18989 B08640.176;20369 B08640.177;20210 B08640.178;20662 B08640.179;23695 B08640.180;23920 B08640.181;24763 B08640.182;25316 B08640.183;26109 B08640.184;28928 B08640.185;29717 B08640.186;29923 B08640.187;33181 B08640.188;33852 B08640.189;24763 B08640.190;25316 B08640.191;26109 B08640.192;28928 B08640.193;29717 B08640.194;29923 B08640.195;33181 B08640.196;33852 B08640.197;30487 B08640.198;35151 B08640.199;30634 B08640.200;35664 B08640.201;35712 B08640.202;35750 B08640.203;35811 B08640.204;35856 B08640.205"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-205123) 33554432, degreeTerms% "07432 1;07436 -1;17075 -1;17520 -1;18995 -1;20369 -1;20227 -1;20662 -1;23715 -1;23920 -1;24789 -2;25316 -2;26118 -2;28928 -2;29738 -2;29923 -2;33205 -2;33852 -2;30493 -1;35151 -1;30640 -1;35664 -1;35721 -1;35750 -1;35820 -1;35856 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07436 B08640.173;17075 B08640.206;17520 B08640.175;18995 B08640.207;20369 B08640.177;20227 B08640.208;20662 B08640.179;23715 B08640.209;23920 B08640.181;24789 B08640.210;25316 B08640.183;26118 B08640.211;28928 B08640.185;29738 B08640.212;29923 B08640.187;33205 B08640.213;33852 B08640.189;24789 B08640.214;25316 B08640.191;26118 B08640.215;28928 B08640.193;29738 B08640.216;29923 B08640.195;33205 B08640.217;33852 B08640.197;30493 B08640.218;35151 B08640.199;30640 B08640.219;35664 B08640.201;35721 B08640.220;35750 B08640.203;35820 B08640.221;35856 B08640.205"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08816

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1403427) 67108864, degreeTerms% "07432 1;07435 -1;17669 -1;18989 -1;18995 -1;20369 -1;23615 -1;23695 -1;23715 -1;23920 -1;19201 -2;26109 -2;26118 -2;28928 -2;33094 -2;33181 -2;33205 -2;33852 -2;20884 -1;30634 -1;30640 -1;35664 -1;35762 -1;35811 -1;35820 -1;35856 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07435 B08640.173;17669 B08640.222;18989 B08640.176;18995 B08640.207;20369 B08640.177;23615 B08640.223;23695 B08640.180;23715 B08640.209;23920 B08640.181;19201 B08640.224;26109 B08640.184;26118 B08640.211;28928 B08640.185;33094 B08640.225;33181 B08640.188;33205 B08640.213;33852 B08640.189;19201 B08640.226;26109 B08640.192;26118 B08640.215;28928 B08640.193;33094 B08640.227;33181 B08640.196;33205 B08640.217;33852 B08640.197;20884 B08640.228;30634 B08640.200;30640 B08640.219;35664 B08640.201;35762 B08640.229;35811 B08640.204;35820 B08640.221;35856 B08640.205"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (112697) 8388608, degreeTerms% "07432 1;07434 -1;20002 -1;20210 -1;20227 -1;20662 -1;23615 -1;23695 -1;23715 -1;23920 -1;29668 -2;29717 -2;29738 -2;29923 -2;33094 -2;33181 -2;33205 -2;33852 -2;35672 -1;35712 -1;35721 -1;35750 -1;35762 -1;35811 -1;35820 -1;35856 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07434 B08640.173;20002 B08640.230;20210 B08640.178;20227 B08640.208;20662 B08640.179;23615 B08640.223;23695 B08640.180;23715 B08640.209;23920 B08640.181;29668 B08640.231;29717 B08640.186;29738 B08640.212;29923 B08640.187;33094 B08640.225;33181 B08640.188;33205 B08640.213;33852 B08640.189;29668 B08640.232;29717 B08640.194;29738 B08640.216;29923 B08640.195;33094 B08640.227;33181 B08640.196;33205 B08640.217;33852 B08640.197;35672 B08640.233;35712 B08640.202;35721 B08640.220;35750 B08640.203;35762 B08640.229;35811 B08640.204;35820 B08640.221;35856 B08640.205"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (282218079806500231617979897535170117) 13856374333745918986868891555570122752, degreeTerms% "07432 1;07433 -1;18831 -1;24763 -1;24789 -1;25316 -1;19201 -1;26109 -1;26118 -1;28928 -1;29668 -1;29717 -1;29738 -1;29923 -1;33094 -1;33181 -1;33205 -1;33852 -1;20808 -1;30487 -1;30493 -1;35151 -1;20884 -1;30634 -1;30640 -1;35664 -1;35672 -1;35712 -1;35721 -1;35750 -1;35762 -1;35811 -1;35820 -1;35856 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07433 B08640.234;18831 B08640.235;24763 B08640.182;24789 B08640.210;25316 B08640.183;19201 B08640.224;26109 B08640.184;26118 B08640.211;28928 B08640.185;29668 B08640.231;29717 B08640.186;29738 B08640.212;29923 B08640.187;33094 B08640.225;33181 B08640.188;33205 B08640.213;33852 B08640.189;20808 B08640.236;30487 B08640.198;30493 B08640.218;35151 B08640.199;20884 B08640.228;30634 B08640.200;30640 B08640.219;35664 B08640.201;35672 B08640.233;35712 B08640.202;35721 B08640.220;35750 B08640.203;35762 B08640.229;35811 B08640.204;35820 B08640.221;35856 B08640.205"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (1366833) 67108864, degreeTerms% "07432 1;07433 -1;18831 -1;24763 -1;24789 -1;25316 -1;19201 -1;26109 -1;26118 -1;28928 -1;29668 -1;29717 -1;29738 -1;29923 -1;33094 -1;33181 -1;33205 -1;33852 -1;20808 -1;30487 -1;30493 -1;35151 -1;20884 -1;30634 -1;30640 -1;35664 -1;35672 -1;35712 -1;35721 -1;35750 -1;35762 -1;35811 -1;35820 -1;35856 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2310741) 67108864, degreeTerms% "01695 1;01706 -1;04320 -1;04449 -1;07785 -1;08110 -1;07712 -1;08068 -1;11117 -1;11527 -1;07782 -1;08108 -1;11172 -1;11579 -1;11116 -1;11526 -1;11788 -1;11883 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01706 B08640.141;04320 B08640.142;04449 B08640.254;07712 B08640.144;08068 B08640.145;07782 B08640.146;08108 B08640.147;11116 B08640.148;11526 B08640.149;07785 B08640.150;08110 B08640.255;11117 B08640.152;11527 B08640.153;11172 B08640.154;11579 B08640.155;11788 B08640.156;11883 B08640.157"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1926433) 67108864, degreeTerms% "01695 1;01702 -1;04362 -1;04449 -1;07845 -1;08110 -1;07823 -1;08068 -1;11198 -1;11527 -1;07842 -1;08108 -1;11232 -1;11579 -1;11197 -1;11526 -1;11823 -1;11883 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01702 B08640.141;04362 B08640.158;04449 B08640.254;07823 B08640.159;08068 B08640.145;07842 B08640.160;08108 B08640.147;11197 B08640.161;11526 B08640.149;07845 B08640.162;08110 B08640.255;11198 B08640.163;11527 B08640.153;11232 B08640.164;11579 B08640.155;11823 B08640.165;11883 B08640.157"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-884275) 33554432, degreeTerms% "01695 1;01696 -1;07442 -1;07785 -1;07845 -1;08110 -1;10931 -1;11117 -1;11198 -1;11527 -1;10958 -1;11172 -1;11232 -1;11579 -1;11762 -1;11788 -1;11823 -1;11883 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01696 B08640.141;07442 B08640.237;07785 B08640.150;07845 B08640.162;08110 B08640.255;10931 B08640.168;11117 B08640.152;11198 B08640.163;11527 B08640.153;10958 B08640.172;11172 B08640.154;11232 B08640.164;11579 B08640.155;11762 B08640.169;11788 B08640.156;11823 B08640.165;11883 B08640.157"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1037711) 33554432, degreeTerms% "01695 1;01699 -1;07408 -1;07712 -1;07823 -1;08068 -1;10931 -1;11117 -1;11198 -1;11527 -1;10930 -1;11116 -1;11197 -1;11526 -1;11762 -1;11788 -1;11823 -1;11883 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01699 B08640.141;07408 B08640.166;07712 B08640.144;07823 B08640.159;08068 B08640.145;10930 B08640.167;11116 B08640.148;11197 B08640.161;11526 B08640.149;10931 B08640.168;11117 B08640.152;11198 B08640.163;11527 B08640.153;11762 B08640.169;11788 B08640.156;11823 B08640.165;11883 B08640.157"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2021793) 67108864, degreeTerms% "01695 1;01697 -1;07439 -1;07782 -1;07842 -1;08108 -1;10958 -1;11172 -1;11232 -1;11579 -1;10930 -1;11116 -1;11197 -1;11526 -1;11762 -1;11788 -1;11823 -1;11883 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01697 B08640.141;07439 B08640.171;07782 B08640.146;07842 B08640.160;08108 B08640.147;10930 B08640.167;11116 B08640.148;11197 B08640.161;11526 B08640.149;10958 B08640.172;11172 B08640.154;11232 B08640.164;11579 B08640.155;11762 B08640.169;11788 B08640.156;11823 B08640.165;11883 B08640.157"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1007293) 16777216, degreeTerms% "07438 1;07444 -1;17062 -1;17521 -1;19008 -1;20376 -1;20218 -1;20664 -1;23704 -1;23922 -1;24765 -1;25318 -1;26140 -1;28939 -1;29718 -1;29924 -1;33182 -1;33853 -1;24780 -1;25326 -1;26146 -1;28946 -1;29726 -1;29931 -1;33191 -1;33861 -1;30503 -1;35152 -1;30648 -1;35665 -1;35713 -1;35751 -1;35812 -1;35857 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07444 B08640.173;17062 B08640.174;17521 B08640.175;19008 B08640.176;20376 B08640.177;20218 B08640.178;20664 B08640.179;23704 B08640.180;23922 B08640.181;24765 B08640.182;25318 B08640.183;26140 B08640.184;28939 B08640.185;29718 B08640.186;29924 B08640.187;33182 B08640.188;33853 B08640.189;24780 B08640.190;25326 B08640.191;26146 B08640.192;28946 B08640.193;29726 B08640.194;29931 B08640.195;33191 B08640.196;33861 B08640.197;30503 B08640.198;35152 B08640.199;30648 B08640.200;35665 B08640.201;35713 B08640.202;35751 B08640.203;35812 B08640.204;35857 B08640.205"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1863759) 33554432, degreeTerms% "07438 1;07443 -1;17076 -1;17521 -1;19015 -1;20376 -1;20229 -1;20664 -1;23717 -1;23922 -1;24791 -1;25318 -1;26155 -1;28939 -1;29739 -1;29924 -1;33206 -1;33853 -1;24795 -1;25326 -1;26160 -1;28946 -1;29744 -1;29931 -1;33212 -1;33861 -1;30515 -1;35152 -1;30655 -1;35665 -1;35722 -1;35751 -1;35821 -1;35857 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07443 B08640.173;17076 B08640.206;17521 B08640.175;19015 B08640.207;20376 B08640.177;20229 B08640.208;20664 B08640.179;23717 B08640.209;23922 B08640.181;24791 B08640.210;25318 B08640.183;26155 B08640.211;28939 B08640.185;29739 B08640.212;29924 B08640.187;33206 B08640.213;33853 B08640.189;24795 B08640.214;25326 B08640.191;26160 B08640.215;28946 B08640.193;29744 B08640.216;29931 B08640.195;33212 B08640.217;33861 B08640.197;30515 B08640.218;35152 B08640.199;30655 B08640.219;35665 B08640.201;35722 B08640.220;35751 B08640.203;35821 B08640.221;35857 B08640.205"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-443225545221593910794897971582530085) 6072066657502822484839632301002326016, degreeTerms% "07438 1;07442 -1;17675 -1;19008 -1;19015 -1;20376 -1;23617 -1;23704 -1;23717 -1;23922 -1;19216 -1;26140 -1;26155 -1;28939 -1;33095 -1;33182 -1;33206 -1;33853 -1;19223 -1;26146 -1;26160 -1;28946 -1;33103 -1;33191 -1;33212 -1;33861 -1;20889 -1;30648 -1;30655 -1;35665 -1;35771 -1;35812 -1;35821 -1;35857 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07442 B08640.173;17675 B08640.222;19008 B08640.176;19015 B08640.207;20376 B08640.177;23617 B08640.223;23704 B08640.180;23717 B08640.209;23922 B08640.181;19216 B08640.224;26140 B08640.184;26155 B08640.211;28939 B08640.185;33095 B08640.225;33182 B08640.188;33206 B08640.213;33853 B08640.189;19223 B08640.226;26146 B08640.192;26160 B08640.215;28946 B08640.193;33103 B08640.227;33191 B08640.196;33212 B08640.217;33861 B08640.197;20889 B08640.228;30648 B08640.200;30655 B08640.219;35665 B08640.201;35771 B08640.256;35812 B08640.204;35821 B08640.221;35857 B08640.205"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-15735330323211404055494667696280049) 4048044438335214989893088200668217344, degreeTerms% "07438 1;07441 -1;20004 -1;20218 -1;20229 -1;20664 -1;23617 -1;23704 -1;23717 -1;23922 -1;29660 -1;29718 -1;29739 -1;29924 -1;33095 -1;33182 -1;33206 -1;33853 -1;29669 -1;29726 -1;29744 -1;29931 -1;33103 -1;33191 -1;33212 -1;33861 -1;35681 -1;35713 -1;35722 -1;35751 -1;35771 -1;35812 -1;35821 -1;35857 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07441 B08640.173;20004 B08640.230;20218 B08640.178;20229 B08640.208;20664 B08640.179;23617 B08640.223;23704 B08640.180;23717 B08640.209;23922 B08640.181;29660 B08640.238;29718 B08640.186;29739 B08640.212;29924 B08640.187;33095 B08640.225;33182 B08640.188;33206 B08640.213;33853 B08640.189;29669 B08640.257;29726 B08640.194;29744 B08640.216;29931 B08640.195;33103 B08640.227;33191 B08640.196;33212 B08640.217;33861 B08640.197;35681 B08640.258;35713 B08640.202;35722 B08640.220;35751 B08640.203;35771 B08640.256;35812 B08640.204;35821 B08640.221;35857 B08640.205"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (704679) 8388608, degreeTerms% "07438 1;07440 -1;18829 -1;24765 -1;24791 -1;25318 -1;19216 -1;26140 -1;26155 -1;28939 -1;29660 -1;29718 -1;29739 -1;29924 -1;33095 -1;33182 -1;33206 -1;33853 -1;20815 -1;30503 -1;30515 -1;35152 -1;20889 -1;30648 -1;30655 -1;35665 -1;35681 -1;35713 -1;35722 -1;35751 -1;35771 -1;35812 -1;35821 -1;35857 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07440 B08640.173;18829 B08640.259;24765 B08640.182;24791 B08640.210;25318 B08640.183;19216 B08640.224;26140 B08640.184;26155 B08640.211;28939 B08640.185;29660 B08640.238;29718 B08640.186;29739 B08640.212;29924 B08640.187;33095 B08640.225;33182 B08640.188;33206 B08640.213;33853 B08640.189;20815 B08640.236;30503 B08640.198;30515 B08640.218;35152 B08640.199;20889 B08640.228;30648 B08640.200;30655 B08640.219;35665 B08640.201;35681 B08640.258;35713 B08640.202;35722 B08640.220;35751 B08640.203;35771 B08640.256;35812 B08640.204;35821 B08640.221;35857 B08640.205"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1183657) 67108864, degreeTerms% "07438 1;07439 -1;18840 -1;24780 -1;24795 -1;25326 -1;19223 -1;26146 -1;26160 -1;28946 -1;29669 -1;29726 -1;29744 -1;29931 -1;33103 -1;33191 -1;33212 -1;33861 -1;20815 -1;30503 -1;30515 -1;35152 -1;20889 -1;30648 -1;30655 -1;35665 -1;35681 -1;35713 -1;35722 -1;35751 -1;35771 -1;35812 -1;35821 -1;35857 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07439 B08640.173;18840 B08640.239;24780 B08640.190;24795 B08640.214;25326 B08640.191;19223 B08640.226;26146 B08640.192;26160 B08640.215;28946 B08640.193;29669 B08640.257;29726 B08640.194;29744 B08640.216;29931 B08640.195;33103 B08640.227;33191 B08640.196;33212 B08640.217;33861 B08640.197;20815 B08640.236;30503 B08640.198;30515 B08640.218;35152 B08640.199;20889 B08640.228;30648 B08640.200;30655 B08640.219;35665 B08640.201;35681 B08640.258;35713 B08640.202;35722 B08640.220;35751 B08640.203;35771 B08640.256;35812 B08640.204;35821 B08640.221;35857 B08640.205"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01711 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (3788089) 67108864, degreeTerms% "01711 1;01722 -1;04326 -1;04454 -1;07791 -1;08115 -1;07724 -2;08079 -2;11130 -2;11540 -2;11123 -1;11533 -1;11794 -1;11889 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01722 B08640.141;04326 B08640.142;04454 B08640.254;07724 B08640.144;08079 B08640.145;07724 B08640.146;08079 B08640.147;11123 B08640.148;11533 B08640.149;07791 B08640.150;08115 B08640.255;11130 B08640.152;11540 B08640.153;11130 B08640.154;11540 B08640.155;11794 B08640.156;11889 B08640.157"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08816
end
