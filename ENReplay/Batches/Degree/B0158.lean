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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09984
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P025
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P044
public import ENReplay.Keys.P051
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import ENReplay.Keys.P005
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P017
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P026

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (210631) 67108864, degreeTerms% "08500 1;08504 -1;18898 -1;19307 -1;20861 -1;20918 -1;25937 -1;26401 -1;30590 -1;30715 -1;25939 -1;26403 -1;30592 -1;30716 -1;30608 -1;30731 -1;36971 -1;36996 -1;34974 -1;35102 -1;35731 -1;35831 -1;37414 -1;37469 -1;37705 -1;37770 -1;37415 -1;37470 -1;37706 -1;37771 -1;37723 -1;37788 -1;37824 -1;37844 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08504 B09984.126;18898 B09984.205;19307 B09984.159;20861 B09984.190;20918 B09984.160;25937 B09984.206;26401 B09984.163;30590 B09984.192;30715 B09984.164;25939 B09984.207;26403 B09984.167;30592 B09984.194;30716 B09984.168;30608 B09984.208;30731 B09984.171;36971 B09984.196;36996 B09984.172;34974 B09984.209;35102 B09984.175;35731 B09984.198;35831 B09984.176;37414 B09984.210;37469 B09984.179;37705 B09984.200;37770 B09984.180;37415 B09984.211;37470 B09984.183;37706 B09984.202;37771 B09984.184;37723 B09984.212;37788 B09984.187;37824 B09984.204;37844 B09984.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-43273) 16777216, degreeTerms% "08500 1;08503 -1;18902 -1;19312 -1;25925 -1;26388 -1;25937 -1;26401 -1;30590 -1;30715 -1;20868 -1;20923 -1;30600 -1;30724 -1;30608 -1;30731 -1;36971 -1;36996 -1;34985 -1;35120 -1;37402 -1;37457 -1;37414 -1;37469 -1;37705 -1;37770 -1;35743 -1;35849 -1;37715 -1;37780 -1;37723 -1;37788 -1;37824 -1;37844 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08503 B09984.126;18902 B09984.214;19312 B09984.161;25925 B09984.191;26388 B09984.162;25937 B09984.206;26401 B09984.163;30590 B09984.192;30715 B09984.164;20868 B09984.215;20923 B09984.169;30600 B09984.195;30724 B09984.170;30608 B09984.208;30731 B09984.171;36971 B09984.196;36996 B09984.172;34985 B09984.216;35120 B09984.177;37402 B09984.199;37457 B09984.178;37414 B09984.210;37469 B09984.179;37705 B09984.200;37770 B09984.180;35743 B09984.217;35849 B09984.185;37715 B09984.203;37780 B09984.186;37723 B09984.212;37788 B09984.187;37824 B09984.204;37844 B09984.188"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-327465) 67108864, degreeTerms% "08500 1;08502 -1;18905 -1;19315 -1;25926 -1;26389 -1;25939 -1;26403 -1;30592 -1;30716 -1;20868 -1;20923 -1;30600 -1;30724 -1;30608 -1;30731 -1;36971 -1;36996 -1;34987 -1;35122 -1;37403 -1;37458 -1;37415 -1;37470 -1;37706 -1;37771 -1;35743 -1;35849 -1;37715 -1;37780 -1;37723 -1;37788 -1;37824 -1;37844 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08502 B09984.126;18905 B09984.236;19315 B09984.165;25926 B09984.193;26389 B09984.166;25939 B09984.207;26403 B09984.167;30592 B09984.194;30716 B09984.168;20868 B09984.215;20923 B09984.169;30600 B09984.195;30724 B09984.170;30608 B09984.208;30731 B09984.171;36971 B09984.196;36996 B09984.172;34987 B09984.219;35122 B09984.181;37403 B09984.201;37458 B09984.182;37415 B09984.211;37470 B09984.183;37706 B09984.202;37771 B09984.184;35743 B09984.217;35849 B09984.185;37715 B09984.203;37780 B09984.186;37723 B09984.212;37788 B09984.187;37824 B09984.204;37844 B09984.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-505295) 67108864, degreeTerms% "08500 1;08501 -1;34689 -1;34704 -1;34966 -1;35093 -1;34974 -1;35102 -1;35731 -1;35831 -1;34985 -1;35120 -1;37402 -1;37457 -1;37414 -1;37469 -1;37705 -1;37770 -1;34987 -1;35122 -1;37403 -1;37458 -1;37415 -1;37470 -1;37706 -1;37771 -1;35743 -1;35849 -1;37715 -1;37780 -1;37723 -1;37788 -1;37824 -1;37844 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08501 B09984.126;34689 B09984.218;34704 B09984.173;34966 B09984.197;35093 B09984.174;34974 B09984.209;35102 B09984.175;35731 B09984.198;35831 B09984.176;34985 B09984.216;35120 B09984.177;37402 B09984.199;37457 B09984.178;37414 B09984.210;37469 B09984.179;37705 B09984.200;37770 B09984.180;34987 B09984.219;35122 B09984.181;37403 B09984.201;37458 B09984.182;37415 B09984.211;37470 B09984.183;37706 B09984.202;37771 B09984.184;35743 B09984.217;35849 B09984.185;37715 B09984.203;37780 B09984.186;37723 B09984.212;37788 B09984.187;37824 B09984.204;37844 B09984.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03597 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4271309) 67108864, degreeTerms% "03597 1;03602 -1;08513 -1;11300 -1;11326 -1;11858 -1;11373 -1;14940 -1;14980 -1;15552 -1;11394 -1;14954 -1;14987 -1;15558 -1;11881 -1;15602 -1;15620 -1;15874 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03602 B09984.125;08513 B09984.126;11300 B09984.127;11326 B09984.128;11858 B09984.129;11373 B09984.130;14940 B09984.131;14980 B09984.132;15552 B09984.133;11394 B09984.134;14954 B09984.135;14987 B09984.136;15558 B09984.137;11881 B09984.138;15602 B09984.139;15620 B09984.140;15874 B09984.141"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03597 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-784711) 8388608, degreeTerms% "03597 1;03601 -1;09215 -1;11300 -1;11509 -1;11858 -1;13691 -1;14940 -1;15160 -1;15552 -1;13719 -1;14954 -1;15173 -1;15558 -1;15222 -1;15602 -1;15817 -1;15874 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03601 B09984.125;09215 B09984.142;11300 B09984.127;11509 B09984.143;11858 B09984.129;13691 B09984.144;14940 B09984.131;15160 B09984.237;15552 B09984.133;13719 B09984.146;14954 B09984.135;15173 B09984.147;15558 B09984.137;15222 B09984.148;15602 B09984.139;15817 B09984.238;15874 B09984.141"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03597 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-167065) 8388608, degreeTerms% "03597 1;03600 -1;09242 -1;11326 -1;11509 -1;11858 -1;13653 -1;14980 -1;15160 -1;15552 -1;13752 -1;14987 -1;15173 -1;15558 -1;15193 -1;15620 -1;15817 -1;15874 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03600 B09984.125;09242 B09984.150;11326 B09984.128;11509 B09984.143;11858 B09984.129;13653 B09984.151;14980 B09984.132;15160 B09984.237;15552 B09984.133;13752 B09984.152;14987 B09984.136;15173 B09984.147;15558 B09984.137;15193 B09984.234;15620 B09984.140;15817 B09984.238;15874 B09984.141"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03597 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-428695) 33554432, degreeTerms% "03597 1;03599 -1;09256 -1;11373 -1;13691 -1;14940 -1;13653 -1;14980 -1;15160 -1;15552 -1;11574 -1;11881 -1;15222 -1;15602 -1;15193 -1;15620 -1;15817 -1;15874 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03599 B09984.125;09256 B09984.239;11373 B09984.130;13691 B09984.144;14940 B09984.131;13653 B09984.151;14980 B09984.132;15160 B09984.237;15552 B09984.133;11574 B09984.240;11881 B09984.138;15222 B09984.148;15602 B09984.139;15193 B09984.234;15620 B09984.140;15817 B09984.238;15874 B09984.141"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03597 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2895387) 67108864, degreeTerms% "03597 1;03598 -1;09343 -1;11394 -1;13719 -1;14954 -1;13752 -1;14987 -1;15173 -1;15558 -1;11574 -1;11881 -1;15222 -1;15602 -1;15193 -1;15620 -1;15817 -1;15874 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03598 B09984.125;09343 B09984.235;11394 B09984.134;13719 B09984.146;14954 B09984.135;13752 B09984.152;14987 B09984.136;15173 B09984.147;15558 B09984.137;11574 B09984.240;11881 B09984.138;15222 B09984.148;15602 B09984.139;15193 B09984.234;15620 B09984.140;15817 B09984.238;15874 B09984.141"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-505815) 67108864, degreeTerms% "08507 1;08513 -1;17725 -1;19300 -1;19305 -1;20919 -1;19313 -1;26391 -1;26398 -1;30717 -1;19316 -1;26393 -1;26399 -1;30718 -1;20924 -1;30726 -1;30730 -1;36997 -1;34705 -1;35094 -1;35101 -1;35833 -1;35121 -1;37459 -1;37467 -1;37772 -1;35123 -1;37460 -1;37468 -1;37773 -1;35850 -1;37781 -1;37787 -1;37845 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08513 B09984.126;17725 B09984.157;19300 B09984.158;19305 B09984.159;20919 B09984.160;19313 B09984.161;26391 B09984.162;26398 B09984.163;30717 B09984.164;19316 B09984.165;26393 B09984.166;26399 B09984.167;30718 B09984.168;20924 B09984.169;30726 B09984.170;30730 B09984.171;36997 B09984.172;34705 B09984.173;35094 B09984.174;35101 B09984.175;35833 B09984.176;35121 B09984.177;37459 B09984.178;37467 B09984.179;37772 B09984.180;35123 B09984.181;37460 B09984.182;37468 B09984.183;37773 B09984.184;35850 B09984.185;37781 B09984.186;37787 B09984.187;37845 B09984.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (122487) 33554432, degreeTerms% "08507 1;08512 -1;18892 -1;19300 -1;20863 -1;20919 -1;25928 -1;26391 -1;30593 -1;30717 -1;25930 -1;26393 -1;30595 -1;30718 -1;30602 -1;30726 -1;36972 -1;36997 -1;34967 -1;35094 -1;35733 -1;35833 -1;37404 -1;37459 -1;37707 -1;37772 -1;37405 -1;37460 -1;37708 -1;37773 -1;37716 -1;37781 -1;37825 -1;37845 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08512 B09984.126;18892 B09984.189;19300 B09984.158;20863 B09984.190;20919 B09984.160;25928 B09984.191;26391 B09984.162;30593 B09984.192;30717 B09984.164;25930 B09984.193;26393 B09984.166;30595 B09984.194;30718 B09984.168;30602 B09984.195;30726 B09984.170;36972 B09984.196;36997 B09984.172;34967 B09984.197;35094 B09984.174;35733 B09984.198;35833 B09984.176;37404 B09984.199;37459 B09984.178;37707 B09984.200;37772 B09984.180;37405 B09984.201;37460 B09984.182;37708 B09984.202;37773 B09984.184;37716 B09984.203;37781 B09984.186;37825 B09984.204;37845 B09984.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-502113) 67108864, degreeTerms% "08507 1;08511 -1;18896 -1;19305 -1;20863 -1;20919 -1;25934 -1;26398 -1;30593 -1;30717 -1;25935 -1;26399 -1;30595 -1;30718 -1;30606 -1;30730 -1;36972 -1;36997 -1;34973 -1;35101 -1;35733 -1;35833 -1;37412 -1;37467 -1;37707 -1;37772 -1;37413 -1;37468 -1;37708 -1;37773 -1;37722 -1;37787 -1;37825 -1;37845 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08511 B09984.126;18896 B09984.205;19305 B09984.159;20863 B09984.190;20919 B09984.160;25934 B09984.206;26398 B09984.163;30593 B09984.192;30717 B09984.164;25935 B09984.207;26399 B09984.167;30595 B09984.194;30718 B09984.168;30606 B09984.208;30730 B09984.171;36972 B09984.196;36997 B09984.172;34973 B09984.209;35101 B09984.175;35733 B09984.198;35833 B09984.176;37412 B09984.210;37467 B09984.179;37707 B09984.200;37772 B09984.180;37413 B09984.211;37468 B09984.183;37708 B09984.202;37773 B09984.184;37722 B09984.212;37787 B09984.187;37825 B09984.204;37845 B09984.188"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1317) 524288, degreeTerms% "08507 1;08510 -1;18903 -1;19313 -1;25928 -1;26391 -1;25934 -1;26398 -1;30593 -1;30717 -1;20869 -1;20924 -1;30602 -1;30726 -1;30606 -1;30730 -1;36972 -1;36997 -1;34986 -1;35121 -1;37404 -1;37459 -1;37412 -1;37467 -1;37707 -1;37772 -1;35744 -1;35850 -1;37716 -1;37781 -1;37722 -1;37787 -1;37825 -1;37845 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08510 B09984.126;18903 B09984.214;19313 B09984.161;25928 B09984.191;26391 B09984.162;25934 B09984.206;26398 B09984.163;30593 B09984.192;30717 B09984.164;20869 B09984.215;20924 B09984.169;30602 B09984.195;30726 B09984.170;30606 B09984.208;30730 B09984.171;36972 B09984.196;36997 B09984.172;34986 B09984.216;35121 B09984.177;37404 B09984.199;37459 B09984.178;37412 B09984.210;37467 B09984.179;37707 B09984.200;37772 B09984.180;35744 B09984.217;35850 B09984.185;37716 B09984.203;37781 B09984.186;37722 B09984.212;37787 B09984.187;37825 B09984.204;37845 B09984.188"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (534229) 67108864, degreeTerms% "08507 1;08509 -1;18906 -1;19316 -1;25930 -1;26393 -1;25935 -1;26399 -1;30595 -1;30718 -1;20869 -1;20924 -1;30602 -1;30726 -1;30606 -1;30730 -1;36972 -1;36997 -1;34988 -1;35123 -1;37405 -1;37460 -1;37413 -1;37468 -1;37708 -1;37773 -1;35744 -1;35850 -1;37716 -1;37781 -1;37722 -1;37787 -1;37825 -1;37845 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08509 B09984.126;18906 B09984.236;19316 B09984.165;25930 B09984.193;26393 B09984.166;25935 B09984.207;26399 B09984.167;30595 B09984.194;30718 B09984.168;20869 B09984.215;20924 B09984.169;30602 B09984.195;30726 B09984.170;30606 B09984.208;30730 B09984.171;36972 B09984.196;36997 B09984.172;34988 B09984.219;35123 B09984.181;37405 B09984.201;37460 B09984.182;37413 B09984.211;37468 B09984.183;37708 B09984.202;37773 B09984.184;35744 B09984.217;35850 B09984.185;37716 B09984.203;37781 B09984.186;37722 B09984.212;37787 B09984.187;37825 B09984.204;37845 B09984.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (183643) 33554432, degreeTerms% "08507 1;08508 -1;34690 -1;34705 -1;34967 -1;35094 -1;34973 -1;35101 -1;35733 -1;35833 -1;34986 -1;35121 -1;37404 -1;37459 -1;37412 -1;37467 -1;37707 -1;37772 -1;34988 -1;35123 -1;37405 -1;37460 -1;37413 -1;37468 -1;37708 -1;37773 -1;35744 -1;35850 -1;37716 -1;37781 -1;37722 -1;37787 -1;37825 -1;37845 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08508 B09984.126;34690 B09984.218;34705 B09984.173;34967 B09984.197;35094 B09984.174;34973 B09984.209;35101 B09984.175;35733 B09984.198;35833 B09984.176;34986 B09984.216;35121 B09984.177;37404 B09984.199;37459 B09984.178;37412 B09984.210;37467 B09984.179;37707 B09984.200;37772 B09984.180;34988 B09984.219;35123 B09984.181;37405 B09984.201;37460 B09984.182;37413 B09984.211;37468 B09984.183;37708 B09984.202;37773 B09984.184;35744 B09984.217;35850 B09984.185;37716 B09984.203;37781 B09984.186;37722 B09984.212;37787 B09984.187;37825 B09984.204;37845 B09984.188"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08514 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1530845) 67108864, degreeTerms% "08514 1;08517 -1;17726 -1;19322 -4;20925 -2;26410 -4;30733 -4;36998 -1;34707 -1;35111 -4;35841 -2;37471 -4;37789 -4;37846 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08517 B09984.126;17726 B09984.157;19322 B09984.158;19322 B09984.159;20925 B09984.160;19322 B09984.161;26410 B09984.162;26410 B09984.163;30733 B09984.164;19322 B09984.165;26410 B09984.166;26410 B09984.167;30733 B09984.168;20925 B09984.169;30733 B09984.170;30733 B09984.171;36998 B09984.172;34707 B09984.173;35111 B09984.174;35111 B09984.175;35841 B09984.176;35111 B09984.177;37471 B09984.178;37471 B09984.179;37789 B09984.180;35111 B09984.181;37471 B09984.182;37471 B09984.183;37789 B09984.184;35841 B09984.185;37789 B09984.186;37789 B09984.187;37846 B09984.188"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08514 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-120093) 33554432, degreeTerms% "08514 1;08516 -1;18907 -1;19322 -1;20871 -1;20925 -1;25940 -2;26410 -2;30610 -3;30733 -3;36973 -1;36998 -1;34976 -1;35111 -1;35735 -1;35841 -1;37416 -2;37471 -2;37724 -3;37789 -3;37826 -1;37846 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08516 B09984.241;18907 B09984.189;19322 B09984.158;20871 B09984.190;20925 B09984.160;25940 B09984.191;26410 B09984.162;30610 B09984.192;30733 B09984.164;25940 B09984.193;26410 B09984.166;30610 B09984.194;30733 B09984.168;30610 B09984.195;30733 B09984.170;36973 B09984.196;36998 B09984.172;34976 B09984.197;35111 B09984.174;35735 B09984.198;35841 B09984.176;37416 B09984.199;37471 B09984.178;37724 B09984.200;37789 B09984.180;37416 B09984.201;37471 B09984.182;37724 B09984.202;37789 B09984.184;37724 B09984.203;37789 B09984.186;37826 B09984.204;37846 B09984.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-120093) 33554432, degreeTerms% "08514 1;08516 -1;18907 -1;19322 -1;20871 -1;20925 -1;25940 -2;26410 -2;30610 -3;30733 -3;36973 -1;36998 -1;34976 -1;35111 -1;35735 -1;35841 -1;37416 -2;37471 -2;37724 -3;37789 -3;37826 -1;37846 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08514 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-120093) 33554432, degreeTerms% "08514 1;08516 -1;18907 -1;19322 -1;25940 -2;26410 -2;30610 -3;30733 -3;20871 -1;20925 -1;36973 -1;36998 -1;34976 -1;35111 -1;37416 -2;37471 -2;37724 -3;37789 -3;35735 -1;35841 -1;37826 -1;37846 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08516 B09984.241;18907 B09984.189;19322 B09984.158;20871 B09984.190;20925 B09984.160;25940 B09984.191;26410 B09984.162;30610 B09984.192;30733 B09984.164;25940 B09984.193;26410 B09984.166;30610 B09984.194;30733 B09984.168;30610 B09984.195;30733 B09984.170;36973 B09984.196;36998 B09984.172;34976 B09984.197;35111 B09984.174;35735 B09984.198;35841 B09984.176;37416 B09984.199;37471 B09984.178;37724 B09984.200;37789 B09984.180;37416 B09984.201;37471 B09984.182;37724 B09984.202;37789 B09984.184;37724 B09984.203;37789 B09984.186;37826 B09984.204;37846 B09984.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-120093) 33554432, degreeTerms% "08514 1;08516 -1;18907 -1;19322 -1;25940 -2;26410 -2;30610 -3;30733 -3;20871 -1;20925 -1;36973 -1;36998 -1;34976 -1;35111 -1;37416 -2;37471 -2;37724 -3;37789 -3;35735 -1;35841 -1;37826 -1;37846 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08514 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1742687) 67108864, degreeTerms% "08514 1;08515 -1;34692 -1;34707 -1;34976 -4;35111 -4;35735 -2;35841 -2;37416 -4;37471 -4;37724 -4;37789 -4;37826 -1;37846 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08515 B09984.126;34692 B09984.218;34707 B09984.173;34976 B09984.197;35111 B09984.174;34976 B09984.209;35111 B09984.175;35735 B09984.198;35841 B09984.176;34976 B09984.216;35111 B09984.177;37416 B09984.199;37471 B09984.178;37416 B09984.210;37471 B09984.179;37724 B09984.200;37789 B09984.180;34976 B09984.219;35111 B09984.181;37416 B09984.201;37471 B09984.182;37416 B09984.211;37471 B09984.183;37724 B09984.202;37789 B09984.184;35735 B09984.217;35841 B09984.185;37724 B09984.203;37789 B09984.186;37724 B09984.212;37789 B09984.187;37826 B09984.204;37846 B09984.188"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (16749) 33554432, degreeTerms% "08518 1;08522 -1;17728 -1;19323 -2;19325 -2;20926 -2;26411 -1;26412 -2;30734 -2;26414 -1;30735 -2;37000 -1;34709 -1;35114 -2;35115 -2;35844 -2;37474 -1;37475 -2;37793 -2;37476 -1;37794 -2;37848 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08522 B09984.126;17728 B09984.157;19323 B09984.158;19325 B09984.159;20926 B09984.160;19323 B09984.161;26411 B09984.162;26412 B09984.227;30734 B09984.164;19325 B09984.165;26412 B09984.166;26414 B09984.167;30735 B09984.168;20926 B09984.169;30734 B09984.170;30735 B09984.171;37000 B09984.172;34709 B09984.173;35114 B09984.174;35115 B09984.175;35844 B09984.176;35114 B09984.177;37474 B09984.178;37475 B09984.228;37793 B09984.180;35115 B09984.181;37475 B09984.182;37476 B09984.183;37794 B09984.184;35844 B09984.185;37793 B09984.186;37794 B09984.187;37848 B09984.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-211277) 67108864, degreeTerms% "08518 1;08521 -1;18908 -1;19323 -1;20872 -1;20926 -1;25941 -1;26411 -1;30611 -2;30734 -2;25942 -1;26412 -1;30613 -1;30735 -1;36975 -1;37000 -1;34979 -1;35114 -1;35738 -1;35844 -1;37419 -1;37474 -1;37728 -2;37793 -2;37420 -1;37475 -1;37729 -1;37794 -1;37828 -1;37848 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08521 B09984.229;18908 B09984.189;19323 B09984.158;20872 B09984.190;20926 B09984.160;25941 B09984.191;26411 B09984.162;30611 B09984.192;30734 B09984.164;25942 B09984.193;26412 B09984.166;30613 B09984.194;30735 B09984.168;30611 B09984.195;30734 B09984.170;36975 B09984.196;37000 B09984.172;34979 B09984.197;35114 B09984.174;35738 B09984.198;35844 B09984.176;37419 B09984.199;37474 B09984.178;37728 B09984.200;37793 B09984.180;37420 B09984.201;37475 B09984.182;37729 B09984.202;37794 B09984.184;37728 B09984.203;37793 B09984.186;37828 B09984.204;37848 B09984.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-552955) 67108864, degreeTerms% "08518 1;08520 -1;18910 -1;19325 -1;20872 -1;20926 -1;25942 -1;26412 -1;30611 -1;30734 -1;25944 -1;26414 -1;30613 -2;30735 -2;36975 -1;37000 -1;34980 -1;35115 -1;35738 -1;35844 -1;37420 -1;37475 -1;37728 -1;37793 -1;37421 -1;37476 -1;37729 -2;37794 -2;37828 -1;37848 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08520 B09984.229;18910 B09984.205;19325 B09984.159;20872 B09984.190;20926 B09984.160;25942 B09984.230;26412 B09984.227;30611 B09984.192;30734 B09984.164;25944 B09984.207;26414 B09984.167;30613 B09984.194;30735 B09984.168;30613 B09984.208;30735 B09984.171;36975 B09984.196;37000 B09984.172;34980 B09984.209;35115 B09984.175;35738 B09984.198;35844 B09984.176;37420 B09984.231;37475 B09984.228;37728 B09984.200;37793 B09984.180;37421 B09984.211;37476 B09984.183;37729 B09984.202;37794 B09984.184;37729 B09984.212;37794 B09984.187;37828 B09984.204;37848 B09984.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-211277) 67108864, degreeTerms% "08518 1;08521 -1;18908 -1;19323 -1;25941 -1;26411 -1;25942 -1;26412 -1;30611 -2;30734 -2;20872 -1;20926 -1;30613 -1;30735 -1;36975 -1;37000 -1;34979 -1;35114 -1;37419 -1;37474 -1;37420 -1;37475 -1;37728 -2;37793 -2;35738 -1;35844 -1;37729 -1;37794 -1;37828 -1;37848 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08521 B09984.229;18908 B09984.189;19323 B09984.158;20872 B09984.190;20926 B09984.160;25941 B09984.191;26411 B09984.162;30611 B09984.192;30734 B09984.164;25942 B09984.193;26412 B09984.166;30613 B09984.194;30735 B09984.168;30611 B09984.195;30734 B09984.170;36975 B09984.196;37000 B09984.172;34979 B09984.197;35114 B09984.174;35738 B09984.198;35844 B09984.176;37419 B09984.199;37474 B09984.178;37728 B09984.200;37793 B09984.180;37420 B09984.201;37475 B09984.182;37729 B09984.202;37794 B09984.184;37728 B09984.203;37793 B09984.186;37828 B09984.204;37848 B09984.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-552955) 67108864, degreeTerms% "08518 1;08520 -1;18910 -1;19325 -1;25942 -1;26412 -1;25944 -1;26414 -1;30613 -2;30735 -2;20872 -1;20926 -1;30611 -1;30734 -1;36975 -1;37000 -1;34980 -1;35115 -1;37420 -1;37475 -1;37421 -1;37476 -1;37729 -2;37794 -2;35738 -1;35844 -1;37728 -1;37793 -1;37828 -1;37848 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08520 B09984.229;18910 B09984.205;19325 B09984.159;20872 B09984.190;20926 B09984.160;25942 B09984.230;26412 B09984.227;30611 B09984.192;30734 B09984.164;25944 B09984.207;26414 B09984.167;30613 B09984.194;30735 B09984.168;30613 B09984.208;30735 B09984.171;36975 B09984.196;37000 B09984.172;34980 B09984.209;35115 B09984.175;35738 B09984.198;35844 B09984.176;37420 B09984.231;37475 B09984.228;37728 B09984.200;37793 B09984.180;37421 B09984.211;37476 B09984.183;37729 B09984.202;37794 B09984.184;37729 B09984.212;37794 B09984.187;37828 B09984.204;37848 B09984.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2197807) 67108864, degreeTerms% "08518 1;08519 -1;34693 -1;34709 -1;34979 -2;35114 -2;34980 -2;35115 -2;35738 -2;35844 -2;37419 -1;37474 -1;37420 -2;37475 -2;37728 -2;37793 -2;37421 -1;37476 -1;37729 -2;37794 -2;37828 -1;37848 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08519 B09984.126;34693 B09984.218;34709 B09984.173;34979 B09984.197;35114 B09984.174;34980 B09984.209;35115 B09984.175;35738 B09984.198;35844 B09984.176;34979 B09984.216;35114 B09984.177;37419 B09984.199;37474 B09984.178;37420 B09984.231;37475 B09984.228;37728 B09984.200;37793 B09984.180;34980 B09984.219;35115 B09984.181;37420 B09984.201;37475 B09984.182;37421 B09984.211;37476 B09984.183;37729 B09984.202;37794 B09984.184;35738 B09984.217;35844 B09984.185;37728 B09984.203;37793 B09984.186;37729 B09984.212;37794 B09984.187;37828 B09984.204;37848 B09984.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03612 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-160337) 67108864, degreeTerms% "03612 1;03615 -1;08527 -1;11427 -2;11474 -2;11887 -2;15049 -1;15075 -2;15638 -2;15125 -1;15682 -2;15878 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03615 B09984.125;08527 B09984.126;11427 B09984.127;11474 B09984.128;11887 B09984.129;11427 B09984.130;15049 B09984.131;15075 B09984.224;15638 B09984.133;11474 B09984.134;15075 B09984.135;15125 B09984.136;15682 B09984.137;11887 B09984.138;15638 B09984.139;15682 B09984.140;15878 B09984.242"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03612 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-94167) 67108864, degreeTerms% "03612 1;03614 -1;09222 -1;11427 -1;11529 -1;11887 -1;13626 -1;15049 -1;15129 -2;15638 -2;13726 -1;15075 -1;15200 -1;15682 -1;15799 -1;15878 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03614 B09984.225;09222 B09984.142;11427 B09984.127;11529 B09984.143;11887 B09984.129;13626 B09984.144;15049 B09984.131;15129 B09984.232;15638 B09984.133;13726 B09984.146;15075 B09984.135;15200 B09984.243;15682 B09984.137;15129 B09984.148;15638 B09984.139;15799 B09984.244;15878 B09984.242"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03612 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5) 67108864, degreeTerms% "03612 1;03613 -1;09350 -1;11474 -1;11529 -1;11887 -1;13726 -1;15075 -1;15129 -1;15638 -1;13824 -1;15125 -1;15200 -2;15682 -2;15799 -1;15878 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03613 B09984.225;09350 B09984.150;11474 B09984.128;11529 B09984.143;11887 B09984.129;13726 B09984.226;15075 B09984.224;15129 B09984.232;15638 B09984.133;13824 B09984.152;15125 B09984.136;15200 B09984.243;15682 B09984.137;15200 B09984.234;15682 B09984.140;15799 B09984.244;15878 B09984.242"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03612 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-94167) 67108864, degreeTerms% "03612 1;03614 -1;09222 -1;11427 -1;13626 -1;15049 -1;13726 -1;15075 -1;15129 -2;15638 -2;11529 -1;11887 -1;15200 -1;15682 -1;15799 -1;15878 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03614 B09984.225;09222 B09984.142;11427 B09984.127;11529 B09984.143;11887 B09984.129;13626 B09984.144;15049 B09984.131;15129 B09984.232;15638 B09984.133;13726 B09984.146;15075 B09984.135;15200 B09984.243;15682 B09984.137;15129 B09984.148;15638 B09984.139;15799 B09984.244;15878 B09984.242"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03612 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-5) 67108864, degreeTerms% "03612 1;03613 -1;09350 -1;11474 -1;13726 -1;15075 -1;13824 -1;15125 -1;15200 -2;15682 -2;11529 -1;11887 -1;15129 -1;15638 -1;15799 -1;15878 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03613 B09984.225;09350 B09984.150;11474 B09984.128;11529 B09984.143;11887 B09984.129;13726 B09984.226;15075 B09984.224;15129 B09984.232;15638 B09984.133;13824 B09984.152;15125 B09984.136;15200 B09984.243;15682 B09984.137;15200 B09984.234;15682 B09984.140;15799 B09984.244;15878 B09984.242"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-496673) 67108864, degreeTerms% "08523 1;08527 -1;17729 -1;19326 -2;19333 -2;20927 -2;26415 -1;26419 -2;30737 -2;26427 -1;30744 -2;37006 -1;34711 -1;35129 -2;35134 -2;35857 -2;37488 -1;37491 -2;37810 -2;37494 -1;37814 -2;37849 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08527 B09984.126;17729 B09984.157;19326 B09984.158;19333 B09984.159;20927 B09984.160;19326 B09984.161;26415 B09984.162;26419 B09984.227;30737 B09984.164;19333 B09984.165;26419 B09984.166;26427 B09984.167;30744 B09984.168;20927 B09984.169;30737 B09984.170;30744 B09984.171;37006 B09984.172;34711 B09984.173;35129 B09984.174;35134 B09984.175;35857 B09984.176;35129 B09984.177;37488 B09984.178;37491 B09984.228;37810 B09984.180;35134 B09984.181;37491 B09984.182;37494 B09984.183;37814 B09984.184;35857 B09984.185;37810 B09984.186;37814 B09984.187;37849 B09984.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (416625) 67108864, degreeTerms% "08523 1;08526 -1;18911 -1;19326 -1;20874 -1;20927 -1;25945 -1;26415 -1;30615 -2;30737 -2;25949 -1;26419 -1;30627 -1;30744 -1;36981 -1;37006 -1;34994 -1;35129 -1;35751 -1;35857 -1;37433 -1;37488 -1;37745 -2;37810 -2;37436 -1;37491 -1;37749 -1;37814 -1;37829 -1;37849 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08526 B09984.229;18911 B09984.189;19326 B09984.158;20874 B09984.190;20927 B09984.160;25945 B09984.191;26415 B09984.162;30615 B09984.192;30737 B09984.164;25949 B09984.193;26419 B09984.166;30627 B09984.194;30744 B09984.168;30615 B09984.195;30737 B09984.170;36981 B09984.196;37006 B09984.172;34994 B09984.197;35129 B09984.174;35751 B09984.198;35857 B09984.176;37433 B09984.199;37488 B09984.178;37745 B09984.200;37810 B09984.180;37436 B09984.201;37491 B09984.182;37749 B09984.202;37814 B09984.184;37745 B09984.203;37810 B09984.186;37829 B09984.204;37849 B09984.188"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (8583) 8388608, degreeTerms% "08523 1;08525 -1;18918 -1;19333 -1;20874 -1;20927 -1;25949 -1;26419 -1;30615 -1;30737 -1;25957 -1;26427 -1;30627 -2;30744 -2;36981 -1;37006 -1;34999 -1;35134 -1;35751 -1;35857 -1;37436 -1;37491 -1;37745 -1;37810 -1;37439 -1;37494 -1;37749 -2;37814 -2;37829 -1;37849 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08525 B09984.229;18918 B09984.205;19333 B09984.159;20874 B09984.190;20927 B09984.160;25949 B09984.230;26419 B09984.227;30615 B09984.192;30737 B09984.164;25957 B09984.207;26427 B09984.167;30627 B09984.194;30744 B09984.168;30627 B09984.208;30744 B09984.171;36981 B09984.196;37006 B09984.172;34999 B09984.209;35134 B09984.175;35751 B09984.198;35857 B09984.176;37436 B09984.231;37491 B09984.228;37745 B09984.200;37810 B09984.180;37439 B09984.211;37494 B09984.183;37749 B09984.202;37814 B09984.184;37749 B09984.212;37814 B09984.187;37829 B09984.204;37849 B09984.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (416625) 67108864, degreeTerms% "08523 1;08526 -1;18911 -1;19326 -1;25945 -1;26415 -1;25949 -1;26419 -1;30615 -2;30737 -2;20874 -1;20927 -1;30627 -1;30744 -1;36981 -1;37006 -1;34994 -1;35129 -1;37433 -1;37488 -1;37436 -1;37491 -1;37745 -2;37810 -2;35751 -1;35857 -1;37749 -1;37814 -1;37829 -1;37849 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08526 B09984.229;18911 B09984.189;19326 B09984.158;20874 B09984.190;20927 B09984.160;25945 B09984.191;26415 B09984.162;30615 B09984.192;30737 B09984.164;25949 B09984.193;26419 B09984.166;30627 B09984.194;30744 B09984.168;30615 B09984.195;30737 B09984.170;36981 B09984.196;37006 B09984.172;34994 B09984.197;35129 B09984.174;35751 B09984.198;35857 B09984.176;37433 B09984.199;37488 B09984.178;37745 B09984.200;37810 B09984.180;37436 B09984.201;37491 B09984.182;37749 B09984.202;37814 B09984.184;37745 B09984.203;37810 B09984.186;37829 B09984.204;37849 B09984.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (8583) 8388608, degreeTerms% "08523 1;08525 -1;18918 -1;19333 -1;25949 -1;26419 -1;25957 -1;26427 -1;30627 -2;30744 -2;20874 -1;20927 -1;30615 -1;30737 -1;36981 -1;37006 -1;34999 -1;35134 -1;37436 -1;37491 -1;37439 -1;37494 -1;37749 -2;37814 -2;35751 -1;35857 -1;37745 -1;37810 -1;37829 -1;37849 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08525 B09984.229;18918 B09984.205;19333 B09984.159;20874 B09984.190;20927 B09984.160;25949 B09984.230;26419 B09984.227;30615 B09984.192;30737 B09984.164;25957 B09984.207;26427 B09984.167;30627 B09984.194;30744 B09984.168;30627 B09984.208;30744 B09984.171;36981 B09984.196;37006 B09984.172;34999 B09984.209;35134 B09984.175;35751 B09984.198;35857 B09984.176;37436 B09984.231;37491 B09984.228;37745 B09984.200;37810 B09984.180;37439 B09984.211;37494 B09984.183;37749 B09984.202;37814 B09984.184;37749 B09984.212;37814 B09984.187;37829 B09984.204;37849 B09984.188"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-388661) 33554432, degreeTerms% "08523 1;08524 -1;34695 -1;34711 -1;34994 -2;35129 -2;34999 -2;35134 -2;35751 -2;35857 -2;37433 -1;37488 -1;37436 -2;37491 -2;37745 -2;37810 -2;37439 -1;37494 -1;37749 -2;37814 -2;37829 -1;37849 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08524 B09984.126;34695 B09984.218;34711 B09984.173;34994 B09984.197;35129 B09984.174;34999 B09984.209;35134 B09984.175;35751 B09984.198;35857 B09984.176;34994 B09984.216;35129 B09984.177;37433 B09984.199;37488 B09984.178;37436 B09984.231;37491 B09984.228;37745 B09984.200;37810 B09984.180;34999 B09984.219;35134 B09984.181;37436 B09984.201;37491 B09984.182;37439 B09984.211;37494 B09984.183;37749 B09984.202;37814 B09984.184;35751 B09984.217;35857 B09984.185;37745 B09984.203;37810 B09984.186;37749 B09984.212;37814 B09984.187;37829 B09984.204;37849 B09984.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03627 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-618437) 67108864, degreeTerms% "03627 1;03631 -1;08533 -1;11433 -1;11480 -1;11893 -1;11447 -2;15056 -2;15101 -2;15651 -2;11898 -1;15657 -1;15687 -1;15883 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03631 B09984.125;08533 B09984.126;11433 B09984.127;11480 B09984.128;11893 B09984.129;11447 B09984.130;15056 B09984.131;15101 B09984.224;15651 B09984.133;11447 B09984.134;15056 B09984.135;15101 B09984.245;15651 B09984.137;11898 B09984.138;15657 B09984.139;15687 B09984.140;15883 B09984.242"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03627 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-136933) 16777216, degreeTerms% "03627 1;03630 -1;09228 -1;11433 -1;11535 -1;11893 -1;13639 -2;15056 -2;15141 -2;15651 -2;15155 -1;15657 -1;15803 -1;15883 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03630 B09984.125;09228 B09984.142;11433 B09984.127;11535 B09984.143;11893 B09984.129;13639 B09984.144;15056 B09984.131;15141 B09984.232;15651 B09984.133;13639 B09984.146;15056 B09984.135;15141 B09984.243;15651 B09984.137;15155 B09984.148;15657 B09984.139;15803 B09984.244;15883 B09984.242"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03627 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1513797) 67108864, degreeTerms% "03627 1;03629 -1;09356 -1;11480 -1;11535 -1;11893 -1;13766 -2;15101 -2;15141 -2;15651 -2;15212 -1;15687 -1;15803 -1;15883 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03629 B09984.125;09356 B09984.150;11480 B09984.128;11535 B09984.143;11893 B09984.129;13766 B09984.226;15101 B09984.224;15141 B09984.232;15651 B09984.133;13766 B09984.246;15101 B09984.245;15141 B09984.243;15651 B09984.137;15212 B09984.234;15687 B09984.140;15803 B09984.244;15883 B09984.242"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03627 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-67241) 67108864, degreeTerms% "03627 1;03628 -1;09263 -1;11447 -1;13639 -1;15056 -1;13766 -1;15101 -1;15141 -1;15651 -1;11549 -1;11898 -1;15155 -1;15657 -1;15212 -1;15687 -1;15803 -1;15883 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03628 B09984.154;09263 B09984.155;11447 B09984.130;13639 B09984.144;15056 B09984.131;13766 B09984.226;15101 B09984.224;15141 B09984.232;15651 B09984.133;11549 B09984.156;11898 B09984.138;15155 B09984.148;15657 B09984.139;15212 B09984.234;15687 B09984.140;15803 B09984.244;15883 B09984.242"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-67241) 67108864, degreeTerms% "03627 1;03628 -1;09263 -1;11447 -1;13639 -1;15056 -1;13766 -1;15101 -1;15141 -1;15651 -1;11549 -1;11898 -1;15155 -1;15657 -1;15212 -1;15687 -1;15803 -1;15883 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08528 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2770141) 67108864, degreeTerms% "08528 1;08533 -1;17730 -1;19327 -1;19334 -1;20928 -1;19329 -2;26416 -2;26423 -2;30739 -2;20929 -1;30740 -1;30745 -1;37007 -1;34712 -1;35130 -1;35135 -1;35858 -1;35131 -2;37489 -2;37493 -2;37811 -2;35859 -1;37812 -1;37815 -1;37850 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08533 B09984.126;17730 B09984.157;19327 B09984.158;19334 B09984.159;20928 B09984.160;19329 B09984.161;26416 B09984.162;26423 B09984.227;30739 B09984.164;19329 B09984.165;26416 B09984.166;26423 B09984.247;30739 B09984.168;20929 B09984.169;30740 B09984.170;30745 B09984.171;37007 B09984.172;34712 B09984.173;35130 B09984.174;35135 B09984.175;35858 B09984.176;35131 B09984.177;37489 B09984.178;37493 B09984.228;37811 B09984.180;35131 B09984.181;37489 B09984.182;37493 B09984.248;37811 B09984.184;35859 B09984.185;37812 B09984.186;37815 B09984.187;37850 B09984.188"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08528 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (431021) 67108864, degreeTerms% "08528 1;08532 -1;18912 -1;19327 -1;20875 -1;20928 -1;25946 -2;26416 -2;30617 -2;30739 -2;30618 -1;30740 -1;36982 -1;37007 -1;34995 -1;35130 -1;35752 -1;35858 -1;37434 -2;37489 -2;37746 -2;37811 -2;37747 -1;37812 -1;37830 -1;37850 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08532 B09984.126;18912 B09984.189;19327 B09984.158;20875 B09984.190;20928 B09984.160;25946 B09984.191;26416 B09984.162;30617 B09984.192;30739 B09984.164;25946 B09984.193;26416 B09984.166;30617 B09984.194;30739 B09984.168;30618 B09984.195;30740 B09984.170;36982 B09984.196;37007 B09984.172;34995 B09984.197;35130 B09984.174;35752 B09984.198;35858 B09984.176;37434 B09984.199;37489 B09984.178;37746 B09984.200;37811 B09984.180;37434 B09984.201;37489 B09984.182;37746 B09984.202;37811 B09984.184;37747 B09984.203;37812 B09984.186;37830 B09984.204;37850 B09984.188"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08528 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (254233) 67108864, degreeTerms% "08528 1;08531 -1;18919 -1;19334 -1;20875 -1;20928 -1;25953 -2;26423 -2;30617 -2;30739 -2;30628 -1;30745 -1;36982 -1;37007 -1;35000 -1;35135 -1;35752 -1;35858 -1;37438 -2;37493 -2;37746 -2;37811 -2;37750 -1;37815 -1;37830 -1;37850 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08531 B09984.126;18919 B09984.205;19334 B09984.159;20875 B09984.190;20928 B09984.160;25953 B09984.230;26423 B09984.227;30617 B09984.192;30739 B09984.164;25953 B09984.249;26423 B09984.247;30617 B09984.194;30739 B09984.168;30628 B09984.208;30745 B09984.171;36982 B09984.196;37007 B09984.172;35000 B09984.209;35135 B09984.175;35752 B09984.198;35858 B09984.176;37438 B09984.231;37493 B09984.228;37746 B09984.200;37811 B09984.180;37438 B09984.250;37493 B09984.248;37746 B09984.202;37811 B09984.184;37750 B09984.212;37815 B09984.187;37830 B09984.204;37850 B09984.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08528 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (9035) 33554432, degreeTerms% "08528 1;08530 -1;18914 -1;19329 -1;25946 -1;26416 -1;25953 -1;26423 -1;30617 -1;30739 -1;20877 -1;20929 -1;30618 -1;30740 -1;30628 -1;30745 -1;36982 -1;37007 -1;34996 -1;35131 -1;37434 -1;37489 -1;37438 -1;37493 -1;37746 -1;37811 -1;35753 -1;35859 -1;37747 -1;37812 -1;37750 -1;37815 -1;37830 -1;37850 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08530 B09984.213;18914 B09984.214;19329 B09984.161;25946 B09984.191;26416 B09984.162;25953 B09984.230;26423 B09984.227;30617 B09984.192;30739 B09984.164;20877 B09984.215;20929 B09984.169;30618 B09984.195;30740 B09984.170;30628 B09984.208;30745 B09984.171;36982 B09984.196;37007 B09984.172;34996 B09984.216;35131 B09984.177;37434 B09984.199;37489 B09984.178;37438 B09984.231;37493 B09984.228;37746 B09984.200;37811 B09984.180;35753 B09984.217;35859 B09984.185;37747 B09984.203;37812 B09984.186;37750 B09984.212;37815 B09984.187;37830 B09984.204;37850 B09984.188"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (9035) 33554432, degreeTerms% "08528 1;08530 -1;18914 -1;19329 -1;25946 -1;26416 -1;25953 -1;26423 -1;30617 -1;30739 -1;20877 -1;20929 -1;30618 -1;30740 -1;30628 -1;30745 -1;36982 -1;37007 -1;34996 -1;35131 -1;37434 -1;37489 -1;37438 -1;37493 -1;37746 -1;37811 -1;35753 -1;35859 -1;37747 -1;37812 -1;37750 -1;37815 -1;37830 -1;37850 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows10144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08528 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-326163) 16777216, degreeTerms% "08528 1;08529 -1;34696 -1;34712 -1;34995 -1;35130 -1;35000 -1;35135 -1;35752 -1;35858 -1;34996 -2;35131 -2;37434 -2;37489 -2;37438 -2;37493 -2;37746 -2;37811 -2;35753 -1;35859 -1;37747 -1;37812 -1;37750 -1;37815 -1;37830 -1;37850 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08529 B09984.126;34696 B09984.218;34712 B09984.173;34995 B09984.197;35130 B09984.174;35000 B09984.209;35135 B09984.175;35752 B09984.198;35858 B09984.176;34996 B09984.216;35131 B09984.177;37434 B09984.199;37489 B09984.178;37438 B09984.231;37493 B09984.228;37746 B09984.200;37811 B09984.180;34996 B09984.219;35131 B09984.181;37434 B09984.201;37489 B09984.182;37438 B09984.250;37493 B09984.248;37746 B09984.202;37811 B09984.184;35753 B09984.217;35859 B09984.185;37747 B09984.203;37812 B09984.186;37750 B09984.212;37815 B09984.187;37830 B09984.204;37850 B09984.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03638 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (13501) 33554432, degreeTerms% "03638 1;03640 -1;08537 -1;11454 -4;11903 -2;15068 -2;15087 -2;15669 -4;15886 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03640 B09984.125;08537 B09984.126;11454 B09984.127;11454 B09984.251;11903 B09984.129;11454 B09984.130;15068 B09984.131;15087 B09984.132;15669 B09984.133;11454 B09984.252;15087 B09984.135;15068 B09984.136;15669 B09984.253;11903 B09984.138;15669 B09984.139;15669 B09984.254;15886 B09984.242"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03638 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-383553) 33554432, degreeTerms% "03638 1;03639 -1;09270 -1;11454 -1;11554 -1;11903 -1;13659 -1;15068 -1;15165 -3;15669 -3;13739 -1;15087 -1;15813 -1;15886 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03639 B09984.255;09270 B09984.142;11454 B09984.127;11554 B09984.143;11903 B09984.129;13659 B09984.144;15068 B09984.131;15165 B09984.232;15669 B09984.133;13739 B09984.146;15087 B09984.135;15165 B09984.256;15669 B09984.253;15165 B09984.148;15669 B09984.139;15813 B09984.244;15886 B09984.242"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03638 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-383553) 33554432, degreeTerms% "03638 1;03639 -1;09270 -1;11454 -1;11554 -1;11903 -1;13739 -1;15087 -1;15165 -3;15669 -3;13659 -1;15068 -1;15813 -1;15886 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03639 B09984.255;09270 B09984.142;11454 B09984.127;11554 B09984.143;11903 B09984.129;13659 B09984.144;15068 B09984.131;15165 B09984.232;15669 B09984.133;13739 B09984.146;15087 B09984.135;15165 B09984.256;15669 B09984.253;15165 B09984.148;15669 B09984.139;15813 B09984.244;15886 B09984.242"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03638 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-383553) 33554432, degreeTerms% "03638 1;03639 -1;09270 -1;11454 -1;13659 -1;15068 -1;13739 -1;15087 -1;15165 -3;15669 -3;11554 -1;11903 -1;15813 -1;15886 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03639 B09984.255;09270 B09984.142;11454 B09984.127;11554 B09984.143;11903 B09984.129;13659 B09984.144;15068 B09984.131;15165 B09984.232;15669 B09984.133;13739 B09984.146;15087 B09984.135;15165 B09984.256;15669 B09984.253;15165 B09984.148;15669 B09984.139;15813 B09984.244;15886 B09984.242"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03638 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-383553) 33554432, degreeTerms% "03638 1;03639 -1;09270 -1;11454 -1;13739 -1;15087 -1;13659 -1;15068 -1;15165 -3;15669 -3;11554 -1;11903 -1;15813 -1;15886 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03639 B09984.255;09270 B09984.142;11454 B09984.127;11554 B09984.143;11903 B09984.129;13659 B09984.144;15068 B09984.131;15165 B09984.232;15669 B09984.133;13739 B09984.146;15087 B09984.135;15165 B09984.256;15669 B09984.253;15165 B09984.148;15669 B09984.139;15813 B09984.244;15886 B09984.242"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-525759) 67108864, degreeTerms% "08534 1;08537 -1;17731 -1;19330 -4;20930 -2;26418 -2;26421 -2;30742 -4;37008 -1;34713 -1;35132 -4;35860 -2;37490 -2;37492 -2;37813 -4;37851 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08537 B09984.126;17731 B09984.157;19330 B09984.158;19330 B09984.257;20930 B09984.160;19330 B09984.161;26418 B09984.162;26421 B09984.163;30742 B09984.164;19330 B09984.258;26421 B09984.166;26418 B09984.167;30742 B09984.259;20930 B09984.169;30742 B09984.170;30742 B09984.260;37008 B09984.172;34713 B09984.173;35132 B09984.174;35132 B09984.261;35860 B09984.176;35132 B09984.177;37490 B09984.178;37492 B09984.179;37813 B09984.180;35132 B09984.262;37492 B09984.182;37490 B09984.183;37813 B09984.263;35860 B09984.185;37813 B09984.186;37813 B09984.264;37851 B09984.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (183103) 67108864, degreeTerms% "08534 1;08536 -1;18915 -1;19330 -1;20878 -1;20930 -1;25948 -1;26418 -1;30620 -3;30742 -3;25951 -1;26421 -1;36983 -1;37008 -1;34997 -1;35132 -1;35754 -1;35860 -1;37435 -1;37490 -1;37748 -3;37813 -3;37437 -1;37492 -1;37831 -1;37851 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08536 B09984.241;18915 B09984.189;19330 B09984.158;20878 B09984.190;20930 B09984.160;25948 B09984.191;26418 B09984.162;30620 B09984.192;30742 B09984.164;25951 B09984.193;26421 B09984.166;30620 B09984.265;30742 B09984.259;30620 B09984.195;30742 B09984.170;36983 B09984.196;37008 B09984.172;34997 B09984.197;35132 B09984.174;35754 B09984.198;35860 B09984.176;37435 B09984.199;37490 B09984.178;37748 B09984.200;37813 B09984.180;37437 B09984.201;37492 B09984.182;37748 B09984.266;37813 B09984.263;37748 B09984.203;37813 B09984.186;37831 B09984.204;37851 B09984.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (183103) 67108864, degreeTerms% "08534 1;08536 -1;18915 -1;19330 -1;20878 -1;20930 -1;25951 -1;26421 -1;30620 -3;30742 -3;25948 -1;26418 -1;36983 -1;37008 -1;34997 -1;35132 -1;35754 -1;35860 -1;37437 -1;37492 -1;37748 -3;37813 -3;37435 -1;37490 -1;37831 -1;37851 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08536 B09984.241;18915 B09984.189;19330 B09984.158;20878 B09984.190;20930 B09984.160;25948 B09984.191;26418 B09984.162;30620 B09984.192;30742 B09984.164;25951 B09984.193;26421 B09984.166;30620 B09984.265;30742 B09984.259;30620 B09984.195;30742 B09984.170;36983 B09984.196;37008 B09984.172;34997 B09984.197;35132 B09984.174;35754 B09984.198;35860 B09984.176;37435 B09984.199;37490 B09984.178;37748 B09984.200;37813 B09984.180;37437 B09984.201;37492 B09984.182;37748 B09984.266;37813 B09984.263;37748 B09984.203;37813 B09984.186;37831 B09984.204;37851 B09984.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (183103) 67108864, degreeTerms% "08534 1;08536 -1;18915 -1;19330 -1;25948 -1;26418 -1;25951 -1;26421 -1;30620 -3;30742 -3;20878 -1;20930 -1;36983 -1;37008 -1;34997 -1;35132 -1;37435 -1;37490 -1;37437 -1;37492 -1;37748 -3;37813 -3;35754 -1;35860 -1;37831 -1;37851 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08536 B09984.241;18915 B09984.189;19330 B09984.158;20878 B09984.190;20930 B09984.160;25948 B09984.191;26418 B09984.162;30620 B09984.192;30742 B09984.164;25951 B09984.193;26421 B09984.166;30620 B09984.265;30742 B09984.259;30620 B09984.195;30742 B09984.170;36983 B09984.196;37008 B09984.172;34997 B09984.197;35132 B09984.174;35754 B09984.198;35860 B09984.176;37435 B09984.199;37490 B09984.178;37748 B09984.200;37813 B09984.180;37437 B09984.201;37492 B09984.182;37748 B09984.266;37813 B09984.263;37748 B09984.203;37813 B09984.186;37831 B09984.204;37851 B09984.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (183103) 67108864, degreeTerms% "08534 1;08536 -1;18915 -1;19330 -1;25951 -1;26421 -1;25948 -1;26418 -1;30620 -3;30742 -3;20878 -1;20930 -1;36983 -1;37008 -1;34997 -1;35132 -1;37437 -1;37492 -1;37435 -1;37490 -1;37748 -3;37813 -3;35754 -1;35860 -1;37831 -1;37851 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08536 B09984.241;18915 B09984.189;19330 B09984.158;20878 B09984.190;20930 B09984.160;25948 B09984.191;26418 B09984.162;30620 B09984.192;30742 B09984.164;25951 B09984.193;26421 B09984.166;30620 B09984.265;30742 B09984.259;30620 B09984.195;30742 B09984.170;36983 B09984.196;37008 B09984.172;34997 B09984.197;35132 B09984.174;35754 B09984.198;35860 B09984.176;37435 B09984.199;37490 B09984.178;37748 B09984.200;37813 B09984.180;37437 B09984.201;37492 B09984.182;37748 B09984.266;37813 B09984.263;37748 B09984.203;37813 B09984.186;37831 B09984.204;37851 B09984.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-590311) 33554432, degreeTerms% "08534 1;08535 -1;34697 -1;34713 -1;34997 -4;35132 -4;35754 -2;35860 -2;37435 -2;37490 -2;37437 -2;37492 -2;37748 -4;37813 -4;37831 -1;37851 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08535 B09984.126;34697 B09984.218;34713 B09984.173;34997 B09984.197;35132 B09984.174;34997 B09984.267;35132 B09984.261;35754 B09984.198;35860 B09984.176;34997 B09984.216;35132 B09984.177;37435 B09984.199;37490 B09984.178;37437 B09984.210;37492 B09984.179;37748 B09984.200;37813 B09984.180;34997 B09984.268;35132 B09984.262;37437 B09984.201;37492 B09984.182;37435 B09984.211;37490 B09984.183;37748 B09984.266;37813 B09984.263;35754 B09984.217;35860 B09984.185;37748 B09984.203;37813 B09984.186;37748 B09984.269;37813 B09984.264;37831 B09984.204;37851 B09984.188"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02150 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1251613) 33554432, degreeTerms% "02150 1;02151 -1;08543 -1;10034 -2;11069 -1;12339 -1;12711 -2;13444 -1;12797 -1;13567 -2;14007 -1;12930 -1;13770 -2;14283 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02151 B09984.270;08543 B09984.271;12339 B09984.272;10034 B09984.273;12711 B09984.274;10034 B09984.275;12711 B09984.276;11069 B09984.277;13444 B09984.278;12797 B09984.279;12930 B09984.280;13567 B09984.281;13770 B09984.282;13567 B09984.283;13770 B09984.284;14007 B09984.285;14283 B09984.286"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02150 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-137899) 67108864, degreeTerms% "02150 1;02156 -1;05390 -1;10034 -1;07561 -1;11069 -1;06551 -1;12711 -1;09003 -1;13444 -1;08762 -1;13567 -1;12063 -1;14007 -1;09273 -1;13770 -1;12182 -1;14283 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02156 B09984.287;05390 B09984.288;06551 B09984.289;07561 B09984.290;09003 B09984.291;08762 B09984.292;09273 B09984.293;12063 B09984.294;12182 B09984.295;10034 B09984.273;12711 B09984.274;11069 B09984.277;13444 B09984.278;13567 B09984.281;13770 B09984.282;14007 B09984.285;14283 B09984.286"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-137899) 67108864, degreeTerms% "02150 1;02156 -1;05390 -1;10034 -1;07561 -1;11069 -1;06551 -1;12711 -1;09003 -1;13444 -1;08762 -1;13567 -1;12063 -1;14007 -1;09273 -1;13770 -1;12182 -1;14283 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02150 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-58669) 8388608, degreeTerms% "02150 1;02161 -1;04598 -1;12339 -1;06551 -2;12711 -2;09003 -1;13444 -1;06742 -1;12930 -1;09273 -2;13770 -2;12182 -1;14283 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02161 B09984.270;04598 B09984.296;06551 B09984.289;06551 B09984.297;09003 B09984.291;06742 B09984.298;09273 B09984.293;09273 B09984.299;12182 B09984.295;12339 B09984.272;12711 B09984.274;12711 B09984.276;13444 B09984.278;12930 B09984.280;13770 B09984.282;13770 B09984.284;14283 B09984.286"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10160
end
