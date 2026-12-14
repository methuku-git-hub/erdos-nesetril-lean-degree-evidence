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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10368
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P017
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02946 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1707403) 67108864, degreeTerms% "02946 1;02955 -1;05749 -1;10075 -1;07958 -1;11317 -1;07957 -1;13249 -1;10833 -1;14179 -1;10072 -1;14608 -1;13247 -1;14970 -1;11315 -1;14968 -1;14178 -1;15367 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02955 B10368.109;05749 B10368.126;07957 B10368.127;07958 B10368.128;10833 B10368.129;10072 B10368.111;11315 B10368.113;13247 B10368.115;14178 B10368.117;10075 B10368.130;13249 B10368.131;11317 B10368.132;14179 B10368.133;14608 B10368.119;14968 B10368.121;14970 B10368.123;15367 B10368.125"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02946 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-22887) 1048576, degreeTerms% "02946 1;02950 -1;06623 -1;10639 -1;07958 -1;11317 -1;10255 -1;13731 -1;10833 -1;14179 -1;12679 -1;14737 -1;13247 -1;14970 -1;13730 -1;15205 -1;14178 -1;15367 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02950 B10368.109;06623 B10368.138;07958 B10368.128;10255 B10368.135;10833 B10368.129;12679 B10368.114;13247 B10368.115;13730 B10368.116;14178 B10368.117;10639 B10368.139;11317 B10368.132;13731 B10368.137;14179 B10368.133;14737 B10368.122;14970 B10368.123;15205 B10368.124;15367 B10368.125"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02946 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1132625) 67108864, degreeTerms% "02946 1;02951 -1;06622 -1;12681 -1;07957 -1;13249 -1;10255 -1;13731 -1;10833 -1;14179 -1;10636 -1;14735 -1;11315 -1;14968 -1;13730 -1;15205 -1;14178 -1;15367 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02951 B10368.215;06622 B10368.134;07957 B10368.127;10255 B10368.135;10833 B10368.129;10636 B10368.112;11315 B10368.113;13730 B10368.116;14178 B10368.117;12681 B10368.136;13249 B10368.131;13731 B10368.137;14179 B10368.133;14735 B10368.120;14968 B10368.121;15205 B10368.124;15367 B10368.125"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02946 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-238791) 33554432, degreeTerms% "02946 1;02948 -1;08693 -1;13483 -1;10072 -1;14608 -1;12679 -1;14737 -1;13247 -1;14970 -1;10636 -1;14735 -1;11315 -1;14968 -1;13730 -1;15205 -1;14178 -1;15367 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02948 B10368.215;08693 B10368.110;10072 B10368.111;10636 B10368.112;11315 B10368.113;12679 B10368.114;13247 B10368.115;13730 B10368.116;14178 B10368.117;13483 B10368.118;14608 B10368.119;14735 B10368.120;14968 B10368.121;14737 B10368.122;14970 B10368.123;15205 B10368.124;15367 B10368.125"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (141511) 16777216, degreeTerms% "08691 1;08697 -1;17791 -1;19556 -1;19614 -1;20958 -1;22771 -1;26780 -1;26848 -1;30781 -1;22959 -1;27017 -1;27060 -1;31023 -1;30536 -1;36821 -1;36872 -1;37931 -1;32093 -1;32279 -1;32682 -1;33242 -1;38159 -1;38194 -1;38731 -1;38768 -1;38304 -1;38846 -1;38927 -1;39092 -1;39236 -1;39405 -1;39574 -1;39770 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08697 B10368.141;17791 B10368.142;19556 B10368.143;19614 B10368.144;20958 B10368.145;22771 B10368.146;26780 B10368.147;26848 B10368.148;30781 B10368.149;22959 B10368.150;27017 B10368.207;27060 B10368.152;31023 B10368.153;30536 B10368.154;36821 B10368.155;36872 B10368.156;37931 B10368.157;32093 B10368.158;32279 B10368.159;32682 B10368.160;33242 B10368.161;38159 B10368.162;38194 B10368.163;38731 B10368.164;38768 B10368.165;38304 B10368.166;38846 B10368.167;38927 B10368.168;39092 B10368.169;39236 B10368.170;39405 B10368.171;39574 B10368.172;39770 B10368.173"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-214489) 33554432, degreeTerms% "08691 1;08696 -1;18158 -1;19556 -1;20074 -1;20958 -1;24813 -1;26780 -1;28204 -1;30781 -1;26545 -1;27017 -1;30895 -1;31023 -1;34872 -1;36821 -1;37878 -1;37931 -1;27648 -1;32279 -1;29768 -1;33242 -1;35019 -1;38194 -1;37152 -1;38768 -1;38803 -1;38846 -1;39001 -1;39092 -1;39314 -1;39405 -1;39665 -1;39770 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08696 B10368.141;18158 B10368.174;19556 B10368.143;20074 B10368.175;20958 B10368.145;24813 B10368.176;26780 B10368.147;28204 B10368.177;30781 B10368.149;26545 B10368.178;27017 B10368.207;30895 B10368.179;31023 B10368.153;34872 B10368.180;36821 B10368.155;37878 B10368.181;37931 B10368.157;27648 B10368.182;32279 B10368.159;29768 B10368.183;33242 B10368.161;35019 B10368.184;38194 B10368.163;37152 B10368.185;38768 B10368.165;38803 B10368.186;38846 B10368.167;39001 B10368.187;39092 B10368.169;39314 B10368.188;39405 B10368.171;39665 B10368.189;39770 B10368.173"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-361099) 33554432, degreeTerms% "08691 1;08695 -1;18546 -1;19614 -1;20074 -1;20958 -1;26436 -1;26848 -1;28204 -1;30781 -1;26725 -1;27060 -1;30895 -1;31023 -1;36787 -1;36872 -1;37878 -1;37931 -1;28514 -1;32682 -1;29768 -1;33242 -1;37063 -1;38731 -1;37152 -1;38768 -1;38884 -1;38927 -1;39001 -1;39092 -1;39483 -1;39574 -1;39665 -1;39770 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08695 B10368.141;18546 B10368.190;19614 B10368.144;20074 B10368.175;20958 B10368.145;26436 B10368.191;26848 B10368.148;28204 B10368.177;30781 B10368.149;26725 B10368.192;27060 B10368.152;30895 B10368.179;31023 B10368.153;36787 B10368.193;36872 B10368.156;37878 B10368.181;37931 B10368.157;28514 B10368.194;32682 B10368.160;29768 B10368.183;33242 B10368.161;37063 B10368.195;38731 B10368.164;37152 B10368.185;38768 B10368.165;38884 B10368.196;38927 B10368.168;39001 B10368.187;39092 B10368.169;39483 B10368.197;39574 B10368.172;39665 B10368.189;39770 B10368.173"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (311019) 67108864, degreeTerms% "08691 1;08694 -1;21891 -1;22771 -1;24813 -1;26780 -1;26436 -1;26848 -1;28204 -1;30781 -1;28172 -1;30536 -1;34872 -1;36821 -1;36787 -1;36872 -1;37878 -1;37931 -1;32260 -1;38159 -1;35019 -1;38194 -1;37063 -1;38731 -1;37152 -1;38768 -1;39158 -1;39236 -1;39314 -1;39405 -1;39483 -1;39574 -1;39665 -1;39770 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08694 B10368.141;21891 B10368.198;22771 B10368.146;24813 B10368.176;26780 B10368.147;26436 B10368.191;26848 B10368.148;28204 B10368.177;30781 B10368.149;28172 B10368.199;30536 B10368.154;34872 B10368.180;36821 B10368.155;36787 B10368.193;36872 B10368.156;37878 B10368.181;37931 B10368.157;32260 B10368.200;38159 B10368.162;35019 B10368.184;38194 B10368.163;37063 B10368.195;38731 B10368.164;37152 B10368.185;38768 B10368.165;39158 B10368.201;39236 B10368.170;39314 B10368.188;39405 B10368.171;39483 B10368.197;39574 B10368.172;39665 B10368.189;39770 B10368.173"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (343719) 67108864, degreeTerms% "08691 1;08693 -1;22525 -1;22959 -1;26545 -1;27017 -1;26725 -1;27060 -1;30895 -1;31023 -1;28172 -1;30536 -1;34872 -1;36821 -1;36787 -1;36872 -1;37878 -1;37931 -1;38262 -1;38304 -1;38803 -1;38846 -1;38884 -1;38927 -1;39001 -1;39092 -1;39158 -1;39236 -1;39314 -1;39405 -1;39483 -1;39574 -1;39665 -1;39770 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08693 B10368.141;22525 B10368.202;22959 B10368.150;26545 B10368.178;27017 B10368.207;26725 B10368.192;27060 B10368.152;30895 B10368.179;31023 B10368.153;28172 B10368.199;30536 B10368.154;34872 B10368.180;36821 B10368.155;36787 B10368.193;36872 B10368.156;37878 B10368.181;37931 B10368.157;38262 B10368.216;38304 B10368.166;38803 B10368.186;38846 B10368.167;38884 B10368.196;38927 B10368.168;39001 B10368.187;39092 B10368.169;39158 B10368.201;39236 B10368.170;39314 B10368.188;39405 B10368.171;39483 B10368.197;39574 B10368.172;39665 B10368.189;39770 B10368.173"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (405409) 33554432, degreeTerms% "08691 1;08692 -1;26528 -1;32093 -1;27648 -1;32279 -1;28514 -1;32682 -1;29768 -1;33242 -1;32260 -1;38159 -1;35019 -1;38194 -1;37063 -1;38731 -1;37152 -1;38768 -1;38262 -1;38304 -1;38803 -1;38846 -1;38884 -1;38927 -1;39001 -1;39092 -1;39158 -1;39236 -1;39314 -1;39405 -1;39483 -1;39574 -1;39665 -1;39770 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08692 B10368.141;26528 B10368.204;32093 B10368.158;27648 B10368.182;32279 B10368.159;28514 B10368.194;32682 B10368.160;29768 B10368.183;33242 B10368.161;32260 B10368.200;38159 B10368.162;35019 B10368.184;38194 B10368.163;37063 B10368.195;38731 B10368.164;37152 B10368.185;38768 B10368.165;38262 B10368.216;38304 B10368.166;38803 B10368.186;38846 B10368.167;38884 B10368.196;38927 B10368.168;39001 B10368.187;39092 B10368.169;39158 B10368.201;39236 B10368.170;39314 B10368.188;39405 B10368.171;39483 B10368.197;39574 B10368.172;39665 B10368.189;39770 B10368.173"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02961 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-941385) 33554432, degreeTerms% "02961 1;02963 -1;08704 -1;10103 -1;10499 -1;11324 -1;12687 -1;13256 -1;13690 -1;14185 -1;13518 -1;14632 -1;14748 -1;14984 -1;14834 -1;15027 -1;15221 -1;15383 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02963 B10368.109;08704 B10368.110;10103 B10368.111;10499 B10368.112;11324 B10368.113;12687 B10368.114;13256 B10368.115;13690 B10368.217;14185 B10368.117;13518 B10368.118;14632 B10368.218;14748 B10368.120;14984 B10368.121;14834 B10368.122;15027 B10368.123;15221 B10368.124;15383 B10368.125"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02961 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1612871) 33554432, degreeTerms% "02961 1;02975 -1;05762 -1;10103 -1;07964 -1;11324 -1;07996 -1;13256 -1;10839 -1;14185 -1;10166 -1;14632 -1;13295 -1;14984 -1;11402 -1;15027 -1;14216 -1;15383 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02975 B10368.109;05762 B10368.126;07964 B10368.127;07996 B10368.128;10839 B10368.129;10103 B10368.111;11324 B10368.113;13256 B10368.115;14185 B10368.117;10166 B10368.130;13295 B10368.131;11402 B10368.132;14216 B10368.133;14632 B10368.218;14984 B10368.121;15027 B10368.123;15383 B10368.125"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02961 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-118565) 33554432, degreeTerms% "02961 1;02970 -1;06490 -1;10499 -1;07964 -1;11324 -1;10243 -1;13690 -1;10839 -1;14185 -1;12698 -1;14748 -1;13295 -1;14984 -1;13695 -1;15221 -1;14216 -1;15383 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02970 B10368.109;06490 B10368.134;07964 B10368.127;10243 B10368.219;10839 B10368.129;10499 B10368.112;11324 B10368.113;13690 B10368.217;14185 B10368.117;12698 B10368.220;13295 B10368.131;13695 B10368.221;14216 B10368.133;14748 B10368.120;14984 B10368.121;15221 B10368.124;15383 B10368.125"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02961 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-37027) 8388608, degreeTerms% "02961 1;02966 -1;06496 -1;12687 -1;07996 -1;13256 -1;10243 -1;13690 -1;10839 -1;14185 -1;10510 -1;14834 -1;11402 -1;15027 -1;13695 -1;15221 -1;14216 -1;15383 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02966 B10368.109;06496 B10368.138;07996 B10368.128;10243 B10368.219;10839 B10368.129;12687 B10368.114;13256 B10368.115;13690 B10368.217;14185 B10368.117;10510 B10368.139;11402 B10368.132;13695 B10368.221;14216 B10368.133;14834 B10368.122;15027 B10368.123;15221 B10368.124;15383 B10368.125"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02961 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4860259) 67108864, degreeTerms% "02961 1;02962 -1;08875 -1;13518 -1;10166 -1;14632 -1;12698 -1;14748 -1;13295 -1;14984 -1;10510 -1;14834 -1;11402 -1;15027 -1;13695 -1;15221 -1;14216 -1;15383 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02962 B10368.109;08875 B10368.140;10166 B10368.130;12698 B10368.220;13295 B10368.131;10510 B10368.139;11402 B10368.132;13695 B10368.221;14216 B10368.133;13518 B10368.118;14632 B10368.218;14748 B10368.120;14984 B10368.121;14834 B10368.122;15027 B10368.123;15221 B10368.124;15383 B10368.125"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1163109) 67108864, degreeTerms% "08698 1;08704 -1;17792 -1;19558 -1;19610 -1;20959 -1;22768 -1;26781 -1;26844 -1;30782 -1;22964 -1;27020 -1;27059 -1;31027 -1;30534 -1;36823 -1;36869 -1;37935 -1;32094 -1;32280 -1;32665 -1;33244 -1;38160 -1;38195 -1;38733 -1;38770 -1;38307 -1;38849 -1;38926 -1;39093 -1;39237 -1;39406 -1;39575 -1;39771 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08704 B10368.141;17792 B10368.142;19558 B10368.143;19610 B10368.144;20959 B10368.145;22768 B10368.146;26781 B10368.147;26844 B10368.148;30782 B10368.149;22964 B10368.150;27020 B10368.151;27059 B10368.152;31027 B10368.153;30534 B10368.154;36823 B10368.155;36869 B10368.156;37935 B10368.157;32094 B10368.158;32280 B10368.159;32665 B10368.160;33244 B10368.161;38160 B10368.162;38195 B10368.163;38733 B10368.164;38770 B10368.165;38307 B10368.166;38849 B10368.167;38926 B10368.168;39093 B10368.169;39237 B10368.170;39406 B10368.171;39575 B10368.172;39771 B10368.173"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1962929) 33554432, degreeTerms% "08698 1;08703 -1;18162 -1;19558 -1;20075 -1;20959 -1;24816 -1;26781 -1;28205 -1;30782 -1;26551 -1;27020 -1;30898 -1;31027 -1;34881 -1;36823 -1;37880 -1;37935 -1;27649 -1;32280 -1;29770 -1;33244 -1;35026 -1;38195 -1;37154 -1;38770 -1;38806 -1;38849 -1;39002 -1;39093 -1;39315 -1;39406 -1;39666 -1;39771 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08703 B10368.141;18162 B10368.174;19558 B10368.143;20075 B10368.175;20959 B10368.145;24816 B10368.176;26781 B10368.147;28205 B10368.177;30782 B10368.149;26551 B10368.178;27020 B10368.151;30898 B10368.179;31027 B10368.153;34881 B10368.180;36823 B10368.155;37880 B10368.181;37935 B10368.157;27649 B10368.182;32280 B10368.159;29770 B10368.183;33244 B10368.161;35026 B10368.184;38195 B10368.163;37154 B10368.185;38770 B10368.165;38806 B10368.186;38849 B10368.167;39002 B10368.187;39093 B10368.169;39315 B10368.188;39406 B10368.171;39666 B10368.189;39771 B10368.173"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-413639) 33554432, degreeTerms% "08698 1;08702 -1;18524 -1;19610 -1;20075 -1;20959 -1;26432 -1;26844 -1;28205 -1;30782 -1;26723 -1;27059 -1;30898 -1;31027 -1;36784 -1;36869 -1;37880 -1;37935 -1;28491 -1;32665 -1;29770 -1;33244 -1;37065 -1;38733 -1;37154 -1;38770 -1;38883 -1;38926 -1;39002 -1;39093 -1;39484 -1;39575 -1;39666 -1;39771 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08702 B10368.141;18524 B10368.190;19610 B10368.144;20075 B10368.175;20959 B10368.145;26432 B10368.191;26844 B10368.148;28205 B10368.177;30782 B10368.149;26723 B10368.192;27059 B10368.152;30898 B10368.179;31027 B10368.153;36784 B10368.193;36869 B10368.156;37880 B10368.181;37935 B10368.157;28491 B10368.194;32665 B10368.160;29770 B10368.183;33244 B10368.161;37065 B10368.195;38733 B10368.164;37154 B10368.185;38770 B10368.165;38883 B10368.196;38926 B10368.168;39002 B10368.187;39093 B10368.169;39484 B10368.197;39575 B10368.172;39666 B10368.189;39771 B10368.173"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-757905) 8388608, degreeTerms% "08698 1;08701 -1;21877 -1;22768 -1;24816 -1;26781 -1;26432 -1;26844 -1;28205 -1;30782 -1;28159 -1;30534 -1;34881 -1;36823 -1;36784 -1;36869 -1;37880 -1;37935 -1;32227 -1;38160 -1;35026 -1;38195 -1;37065 -1;38733 -1;37154 -1;38770 -1;39159 -1;39237 -1;39315 -1;39406 -1;39484 -1;39575 -1;39666 -1;39771 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08701 B10368.141;21877 B10368.198;22768 B10368.146;24816 B10368.176;26781 B10368.147;26432 B10368.191;26844 B10368.148;28205 B10368.177;30782 B10368.149;28159 B10368.199;30534 B10368.154;34881 B10368.180;36823 B10368.155;36784 B10368.193;36869 B10368.156;37880 B10368.181;37935 B10368.157;32227 B10368.200;38160 B10368.162;35026 B10368.184;38195 B10368.163;37065 B10368.195;38733 B10368.164;37154 B10368.185;38770 B10368.165;39159 B10368.201;39237 B10368.170;39315 B10368.188;39406 B10368.171;39484 B10368.197;39575 B10368.172;39666 B10368.189;39771 B10368.173"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3426177) 67108864, degreeTerms% "08698 1;08700 -1;22530 -1;22964 -1;26551 -1;27020 -1;26723 -1;27059 -1;30898 -1;31027 -1;28159 -1;30534 -1;34881 -1;36823 -1;36784 -1;36869 -1;37880 -1;37935 -1;38265 -1;38307 -1;38806 -1;38849 -1;38883 -1;38926 -1;39002 -1;39093 -1;39159 -1;39237 -1;39315 -1;39406 -1;39484 -1;39575 -1;39666 -1;39771 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08700 B10368.141;22530 B10368.202;22964 B10368.150;26551 B10368.178;27020 B10368.151;26723 B10368.192;27059 B10368.152;30898 B10368.179;31027 B10368.153;28159 B10368.199;30534 B10368.154;34881 B10368.180;36823 B10368.155;36784 B10368.193;36869 B10368.156;37880 B10368.181;37935 B10368.157;38265 B10368.203;38307 B10368.166;38806 B10368.186;38849 B10368.167;38883 B10368.196;38926 B10368.168;39002 B10368.187;39093 B10368.169;39159 B10368.201;39237 B10368.170;39315 B10368.188;39406 B10368.171;39484 B10368.197;39575 B10368.172;39666 B10368.189;39771 B10368.173"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1590249) 16777216, degreeTerms% "08698 1;08699 -1;26529 -1;32094 -1;27649 -1;32280 -1;28491 -1;32665 -1;29770 -1;33244 -1;32227 -1;38160 -1;35026 -1;38195 -1;37065 -1;38733 -1;37154 -1;38770 -1;38265 -1;38307 -1;38806 -1;38849 -1;38883 -1;38926 -1;39002 -1;39093 -1;39159 -1;39237 -1;39315 -1;39406 -1;39484 -1;39575 -1;39666 -1;39771 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08699 B10368.141;26529 B10368.204;32094 B10368.158;27649 B10368.182;32280 B10368.159;28491 B10368.194;32665 B10368.160;29770 B10368.183;33244 B10368.161;32227 B10368.200;38160 B10368.162;35026 B10368.184;38195 B10368.163;37065 B10368.195;38733 B10368.164;37154 B10368.185;38770 B10368.165;38265 B10368.203;38307 B10368.166;38806 B10368.186;38849 B10368.167;38883 B10368.196;38926 B10368.168;39002 B10368.187;39093 B10368.169;39159 B10368.201;39237 B10368.170;39315 B10368.188;39406 B10368.171;39484 B10368.197;39575 B10368.172;39666 B10368.189;39771 B10368.173"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02982 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4251443) 67108864, degreeTerms% "02982 1;02984 -1;08711 -1;10110 -1;10590 -1;11330 -1;12692 -1;13263 -1;13743 -1;14192 -1;13490 -1;14625 -1;14755 -1;14991 -1;14852 -1;15041 -1;15228 -1;15390 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02984 B10368.109;08711 B10368.110;10110 B10368.111;10590 B10368.112;11330 B10368.113;12692 B10368.114;13263 B10368.115;13743 B10368.116;14192 B10368.117;13490 B10368.118;14625 B10368.119;14755 B10368.120;14991 B10368.121;14852 B10368.122;15041 B10368.123;15228 B10368.124;15390 B10368.125"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02982 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3278301) 33554432, degreeTerms% "02982 1;02996 -1;05769 -1;10110 -1;07971 -1;11330 -1;08017 -1;13263 -1;10853 -1;14192 -1;10152 -1;14625 -1;13307 -1;14991 -1;11415 -1;15041 -1;14235 -1;15390 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02996 B10368.109;05769 B10368.126;07971 B10368.127;08017 B10368.128;10853 B10368.129;10110 B10368.111;11330 B10368.113;13263 B10368.115;14192 B10368.117;10152 B10368.130;13307 B10368.131;11415 B10368.132;14235 B10368.133;14625 B10368.119;14991 B10368.121;15041 B10368.123;15390 B10368.125"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02982 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-990745) 33554432, degreeTerms% "02982 1;02991 -1;06532 -1;10590 -1;07971 -1;11330 -1;10266 -1;13743 -1;10853 -1;14192 -1;12634 -1;14755 -1;13307 -1;14991 -1;13789 -1;15228 -1;14235 -1;15390 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02991 B10368.109;06532 B10368.134;07971 B10368.127;10266 B10368.135;10853 B10368.129;10590 B10368.112;11330 B10368.113;13743 B10368.116;14192 B10368.117;12634 B10368.220;13307 B10368.131;13789 B10368.137;14235 B10368.133;14755 B10368.120;14991 B10368.121;15228 B10368.124;15390 B10368.125"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02982 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2667323) 67108864, degreeTerms% "02982 1;02987 -1;06643 -1;12692 -1;08017 -1;13263 -1;10266 -1;13743 -1;10853 -1;14192 -1;10692 -1;14852 -1;11415 -1;15041 -1;13789 -1;15228 -1;14235 -1;15390 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02987 B10368.109;06643 B10368.138;08017 B10368.128;10266 B10368.135;10853 B10368.129;12692 B10368.114;13263 B10368.115;13743 B10368.116;14192 B10368.117;10692 B10368.139;11415 B10368.132;13789 B10368.137;14235 B10368.133;14852 B10368.122;15041 B10368.123;15228 B10368.124;15390 B10368.125"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02982 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-868285) 33554432, degreeTerms% "02982 1;02983 -1;08742 -1;13490 -1;10152 -1;14625 -1;12634 -1;14755 -1;13307 -1;14991 -1;10692 -1;14852 -1;11415 -1;15041 -1;13789 -1;15228 -1;14235 -1;15390 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02983 B10368.109;08742 B10368.140;10152 B10368.130;12634 B10368.220;13307 B10368.131;10692 B10368.139;11415 B10368.132;13789 B10368.137;14235 B10368.133;13490 B10368.118;14625 B10368.119;14755 B10368.120;14991 B10368.121;14852 B10368.122;15041 B10368.123;15228 B10368.124;15390 B10368.125"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2358549) 67108864, degreeTerms% "08705 1;08711 -1;17793 -1;19559 -1;19611 -1;20960 -1;22772 -1;26782 -1;26846 -1;30783 -1;22960 -1;27019 -1;27057 -1;31026 -1;30537 -1;36824 -1;36870 -1;37936 -1;32095 -1;32281 -1;32673 -1;33245 -1;38161 -1;38196 -1;38734 -1;38771 -1;38306 -1;38848 -1;38925 -1;39094 -1;39238 -1;39407 -1;39576 -1;39772 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08711 B10368.141;17793 B10368.142;19559 B10368.143;19611 B10368.144;20960 B10368.145;22772 B10368.146;26782 B10368.147;26846 B10368.148;30783 B10368.149;22960 B10368.150;27019 B10368.151;27057 B10368.152;31026 B10368.153;30537 B10368.154;36824 B10368.155;36870 B10368.156;37936 B10368.157;32095 B10368.158;32281 B10368.159;32673 B10368.160;33245 B10368.161;38161 B10368.162;38196 B10368.163;38734 B10368.164;38771 B10368.165;38306 B10368.166;38848 B10368.167;38925 B10368.168;39094 B10368.169;39238 B10368.170;39407 B10368.171;39576 B10368.172;39772 B10368.173"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (703843) 67108864, degreeTerms% "08705 1;08710 -1;18163 -1;19559 -1;20076 -1;20960 -1;24819 -1;26782 -1;28207 -1;30783 -1;26549 -1;27019 -1;30897 -1;31026 -1;34882 -1;36824 -1;37881 -1;37936 -1;27650 -1;32281 -1;29771 -1;33245 -1;35031 -1;38196 -1;37155 -1;38771 -1;38805 -1;38848 -1;39003 -1;39094 -1;39316 -1;39407 -1;39667 -1;39772 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08710 B10368.141;18163 B10368.174;19559 B10368.143;20076 B10368.175;20960 B10368.145;24819 B10368.176;26782 B10368.147;28207 B10368.177;30783 B10368.149;26549 B10368.178;27019 B10368.151;30897 B10368.179;31026 B10368.153;34882 B10368.180;36824 B10368.155;37881 B10368.181;37936 B10368.157;27650 B10368.182;32281 B10368.159;29771 B10368.183;33245 B10368.161;35031 B10368.184;38196 B10368.163;37155 B10368.185;38771 B10368.165;38805 B10368.186;38848 B10368.167;39003 B10368.187;39094 B10368.169;39316 B10368.188;39407 B10368.171;39667 B10368.189;39772 B10368.173"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-187885) 8388608, degreeTerms% "08705 1;08709 -1;18531 -1;19611 -1;20076 -1;20960 -1;26434 -1;26846 -1;28207 -1;30783 -1;26721 -1;27057 -1;30897 -1;31026 -1;36785 -1;36870 -1;37881 -1;37936 -1;28506 -1;32673 -1;29771 -1;33245 -1;37066 -1;38734 -1;37155 -1;38771 -1;38882 -1;38925 -1;39003 -1;39094 -1;39485 -1;39576 -1;39667 -1;39772 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08709 B10368.141;18531 B10368.190;19611 B10368.144;20076 B10368.175;20960 B10368.145;26434 B10368.191;26846 B10368.148;28207 B10368.177;30783 B10368.149;26721 B10368.192;27057 B10368.152;30897 B10368.179;31026 B10368.153;36785 B10368.193;36870 B10368.156;37881 B10368.181;37936 B10368.157;28506 B10368.194;32673 B10368.160;29771 B10368.183;33245 B10368.161;37066 B10368.195;38734 B10368.164;37155 B10368.185;38771 B10368.165;38882 B10368.196;38925 B10368.168;39003 B10368.187;39094 B10368.169;39485 B10368.197;39576 B10368.172;39667 B10368.189;39772 B10368.173"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-70571) 8388608, degreeTerms% "08705 1;08708 -1;21892 -1;22772 -1;24819 -1;26782 -1;26434 -1;26846 -1;28207 -1;30783 -1;28177 -1;30537 -1;34882 -1;36824 -1;36785 -1;36870 -1;37881 -1;37936 -1;32263 -1;38161 -1;35031 -1;38196 -1;37066 -1;38734 -1;37155 -1;38771 -1;39160 -1;39238 -1;39316 -1;39407 -1;39485 -1;39576 -1;39667 -1;39772 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08708 B10368.141;21892 B10368.198;22772 B10368.146;24819 B10368.176;26782 B10368.147;26434 B10368.191;26846 B10368.148;28207 B10368.177;30783 B10368.149;28177 B10368.199;30537 B10368.154;34882 B10368.180;36824 B10368.155;36785 B10368.193;36870 B10368.156;37881 B10368.181;37936 B10368.157;32263 B10368.200;38161 B10368.162;35031 B10368.184;38196 B10368.163;37066 B10368.195;38734 B10368.164;37155 B10368.185;38771 B10368.165;39160 B10368.201;39238 B10368.170;39316 B10368.188;39407 B10368.171;39485 B10368.197;39576 B10368.172;39667 B10368.189;39772 B10368.173"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-101015) 33554432, degreeTerms% "08705 1;08707 -1;22526 -1;22960 -1;26549 -1;27019 -1;26721 -1;27057 -1;30897 -1;31026 -1;28177 -1;30537 -1;34882 -1;36824 -1;36785 -1;36870 -1;37881 -1;37936 -1;38264 -1;38306 -1;38805 -1;38848 -1;38882 -1;38925 -1;39003 -1;39094 -1;39160 -1;39238 -1;39316 -1;39407 -1;39485 -1;39576 -1;39667 -1;39772 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08707 B10368.141;22526 B10368.202;22960 B10368.150;26549 B10368.178;27019 B10368.151;26721 B10368.192;27057 B10368.152;30897 B10368.179;31026 B10368.153;28177 B10368.199;30537 B10368.154;34882 B10368.180;36824 B10368.155;36785 B10368.193;36870 B10368.156;37881 B10368.181;37936 B10368.157;38264 B10368.203;38306 B10368.166;38805 B10368.186;38848 B10368.167;38882 B10368.196;38925 B10368.168;39003 B10368.187;39094 B10368.169;39160 B10368.201;39238 B10368.170;39316 B10368.188;39407 B10368.171;39485 B10368.197;39576 B10368.172;39667 B10368.189;39772 B10368.173"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1128329) 67108864, degreeTerms% "08705 1;08706 -1;26530 -1;32095 -1;27650 -1;32281 -1;28506 -1;32673 -1;29771 -1;33245 -1;32263 -1;38161 -1;35031 -1;38196 -1;37066 -1;38734 -1;37155 -1;38771 -1;38264 -1;38306 -1;38805 -1;38848 -1;38882 -1;38925 -1;39003 -1;39094 -1;39160 -1;39238 -1;39316 -1;39407 -1;39485 -1;39576 -1;39667 -1;39772 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08706 B10368.141;26530 B10368.204;32095 B10368.158;27650 B10368.182;32281 B10368.159;28506 B10368.194;32673 B10368.160;29771 B10368.183;33245 B10368.161;32263 B10368.200;38161 B10368.162;35031 B10368.184;38196 B10368.163;37066 B10368.195;38734 B10368.164;37155 B10368.185;38771 B10368.165;38264 B10368.203;38306 B10368.166;38805 B10368.186;38848 B10368.167;38882 B10368.196;38925 B10368.168;39003 B10368.187;39094 B10368.169;39160 B10368.201;39238 B10368.170;39316 B10368.188;39407 B10368.171;39485 B10368.197;39576 B10368.172;39667 B10368.189;39772 B10368.173"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03056 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-100795) 8388608, degreeTerms% "03056 1;03057 -1;08718 -1;10183 -1;10709 -1;11472 -1;12591 -1;13366 -1;13805 -1;14316 -1;13525 -1;14636 -1;14873 -1;15123 -1;14782 -1;15103 -1;15251 -1;15413 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03057 B10368.109;08718 B10368.140;10183 B10368.130;12591 B10368.220;13366 B10368.131;10709 B10368.139;11472 B10368.132;13805 B10368.221;14316 B10368.133;13525 B10368.214;14636 B10368.211;14782 B10368.222;15103 B10368.121;14873 B10368.206;15123 B10368.212;15251 B10368.124;15413 B10368.125"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03056 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-507543) 33554432, degreeTerms% "03056 1;03071 -1;05811 -1;10183 -1;08063 -1;11472 -1;08043 -1;13366 -1;10918 -1;14316 -1;10205 -1;14636 -1;13345 -1;15123 -1;11456 -1;15103 -1;14283 -1;15413 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03071 B10368.109;05811 B10368.126;08043 B10368.127;08063 B10368.128;10918 B10368.129;10205 B10368.210;11456 B10368.113;13345 B10368.115;14283 B10368.117;10183 B10368.130;13366 B10368.131;11472 B10368.132;14316 B10368.133;14636 B10368.211;15103 B10368.121;15123 B10368.212;15413 B10368.125"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03056 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1464495) 67108864, degreeTerms% "03056 1;03062 -1;06651 -1;10709 -1;08063 -1;11472 -1;10249 -1;13805 -1;10918 -1;14316 -1;12736 -1;14873 -1;13345 -1;15123 -1;13770 -1;15251 -1;14283 -1;15413 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03062 B10368.109;06651 B10368.138;08063 B10368.128;10249 B10368.219;10918 B10368.129;12736 B10368.114;13345 B10368.115;13770 B10368.217;14283 B10368.117;10709 B10368.139;11472 B10368.132;13805 B10368.221;14316 B10368.133;14873 B10368.206;15123 B10368.212;15251 B10368.124;15413 B10368.125"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03056 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-21683) 2097152, degreeTerms% "03056 1;03066 -1;06510 -1;12591 -1;08043 -1;13366 -1;10249 -1;13805 -1;10918 -1;14316 -1;10580 -1;14782 -1;11456 -1;15103 -1;13770 -1;15251 -1;14283 -1;15413 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03066 B10368.109;06510 B10368.134;08043 B10368.127;10249 B10368.219;10918 B10368.129;10580 B10368.112;11456 B10368.113;13770 B10368.217;14283 B10368.117;12591 B10368.220;13366 B10368.131;13805 B10368.221;14316 B10368.133;14782 B10368.222;15103 B10368.121;15251 B10368.124;15413 B10368.125"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03056 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-264511) 16777216, degreeTerms% "03056 1;03059 -1;08903 -1;13525 -1;10205 -1;14636 -1;12736 -1;14873 -1;13345 -1;15123 -1;10580 -1;14782 -1;11456 -1;15103 -1;13770 -1;15251 -1;14283 -1;15413 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03059 B10368.109;08903 B10368.110;10205 B10368.210;10580 B10368.112;11456 B10368.113;12736 B10368.114;13345 B10368.115;13770 B10368.217;14283 B10368.117;13525 B10368.214;14636 B10368.211;14782 B10368.222;15103 B10368.121;14873 B10368.206;15123 B10368.212;15251 B10368.124;15413 B10368.125"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-281219) 16777216, degreeTerms% "08712 1;08718 -1;17794 -1;19560 -1;19615 -1;20961 -1;22754 -1;26784 -1;26850 -1;30785 -1;22965 -1;27021 -1;27073 -1;31040 -1;30519 -1;36825 -1;36875 -1;37937 -1;32125 -1;32328 -1;32705 -1;33302 -1;38162 -1;38227 -1;38735 -1;38790 -1;38308 -1;38850 -1;38929 -1;39095 -1;39239 -1;39408 -1;39577 -1;39773 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08718 B10368.141;17794 B10368.142;19560 B10368.143;19615 B10368.144;20961 B10368.145;22754 B10368.146;26784 B10368.147;26850 B10368.148;30785 B10368.149;22965 B10368.150;27021 B10368.207;27073 B10368.152;31040 B10368.153;30519 B10368.154;36825 B10368.155;36875 B10368.156;37937 B10368.157;32125 B10368.158;32328 B10368.159;32705 B10368.160;33302 B10368.161;38162 B10368.208;38227 B10368.163;38735 B10368.209;38790 B10368.223;38308 B10368.166;38850 B10368.167;38929 B10368.168;39095 B10368.169;39239 B10368.170;39408 B10368.171;39577 B10368.172;39773 B10368.173"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-743849) 33554432, degreeTerms% "08712 1;08717 -1;18190 -1;19560 -1;20100 -1;20961 -1;24841 -1;26784 -1;28250 -1;30785 -1;26552 -1;27021 -1;30900 -1;31040 -1;34892 -1;36825 -1;37882 -1;37937 -1;27689 -1;32328 -1;29817 -1;33302 -1;35036 -1;38227 -1;37202 -1;38790 -1;38807 -1;38850 -1;39004 -1;39095 -1;39317 -1;39408 -1;39668 -1;39773 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08717 B10368.141;18190 B10368.174;19560 B10368.143;20100 B10368.175;20961 B10368.145;24841 B10368.176;26784 B10368.147;28250 B10368.177;30785 B10368.149;26552 B10368.178;27021 B10368.207;30900 B10368.179;31040 B10368.153;34892 B10368.180;36825 B10368.155;37882 B10368.181;37937 B10368.157;27689 B10368.182;32328 B10368.159;29817 B10368.183;33302 B10368.161;35036 B10368.184;38227 B10368.163;37202 B10368.185;38790 B10368.223;38807 B10368.186;38850 B10368.167;39004 B10368.187;39095 B10368.169;39317 B10368.188;39408 B10368.171;39668 B10368.189;39773 B10368.173"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-322185) 33554432, degreeTerms% "08712 1;08716 -1;18547 -1;19615 -1;20100 -1;20961 -1;26428 -1;26850 -1;28250 -1;30785 -1;26728 -1;27073 -1;30900 -1;31040 -1;36779 -1;36875 -1;37882 -1;37937 -1;28532 -1;32705 -1;29817 -1;33302 -1;37085 -1;38735 -1;37202 -1;38790 -1;38886 -1;38929 -1;39004 -1;39095 -1;39486 -1;39577 -1;39668 -1;39773 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08716 B10368.141;18547 B10368.190;19615 B10368.144;20100 B10368.175;20961 B10368.145;26428 B10368.224;26850 B10368.148;28250 B10368.177;30785 B10368.149;26728 B10368.192;27073 B10368.152;30900 B10368.179;31040 B10368.153;36779 B10368.225;36875 B10368.156;37882 B10368.181;37937 B10368.157;28532 B10368.194;32705 B10368.160;29817 B10368.183;33302 B10368.161;37085 B10368.226;38735 B10368.209;37202 B10368.185;38790 B10368.223;38886 B10368.196;38929 B10368.168;39004 B10368.187;39095 B10368.169;39486 B10368.197;39577 B10368.172;39668 B10368.189;39773 B10368.173"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-155) 16384, degreeTerms% "08712 1;08715 -1;21858 -1;22754 -1;24841 -1;26784 -1;26428 -1;26850 -1;28250 -1;30785 -1;28135 -1;30519 -1;34892 -1;36825 -1;36779 -1;36875 -1;37882 -1;37937 -1;32229 -1;38162 -1;35036 -1;38227 -1;37085 -1;38735 -1;37202 -1;38790 -1;39161 -1;39239 -1;39317 -1;39408 -1;39486 -1;39577 -1;39668 -1;39773 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08715 B10368.141;21858 B10368.198;22754 B10368.146;24841 B10368.176;26784 B10368.147;26428 B10368.224;26850 B10368.148;28250 B10368.177;30785 B10368.149;28135 B10368.199;30519 B10368.154;34892 B10368.180;36825 B10368.155;36779 B10368.225;36875 B10368.156;37882 B10368.181;37937 B10368.157;32229 B10368.200;38162 B10368.208;35036 B10368.184;38227 B10368.163;37085 B10368.226;38735 B10368.209;37202 B10368.185;38790 B10368.223;39161 B10368.201;39239 B10368.170;39317 B10368.188;39408 B10368.171;39486 B10368.197;39577 B10368.172;39668 B10368.189;39773 B10368.173"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-354727) 33554432, degreeTerms% "08712 1;08714 -1;22531 -1;22965 -1;26552 -1;27021 -1;26728 -1;27073 -1;30900 -1;31040 -1;28135 -1;30519 -1;34892 -1;36825 -1;36779 -1;36875 -1;37882 -1;37937 -1;38266 -1;38308 -1;38807 -1;38850 -1;38886 -1;38929 -1;39004 -1;39095 -1;39161 -1;39239 -1;39317 -1;39408 -1;39486 -1;39577 -1;39668 -1;39773 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08714 B10368.141;22531 B10368.202;22965 B10368.150;26552 B10368.178;27021 B10368.207;26728 B10368.192;27073 B10368.152;30900 B10368.179;31040 B10368.153;28135 B10368.199;30519 B10368.154;34892 B10368.180;36825 B10368.155;36779 B10368.225;36875 B10368.156;37882 B10368.181;37937 B10368.157;38266 B10368.203;38308 B10368.166;38807 B10368.186;38850 B10368.167;38886 B10368.196;38929 B10368.168;39004 B10368.187;39095 B10368.169;39161 B10368.201;39239 B10368.170;39317 B10368.188;39408 B10368.171;39486 B10368.197;39577 B10368.172;39668 B10368.189;39773 B10368.173"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1187827) 33554432, degreeTerms% "08712 1;08713 -1;26541 -1;32125 -1;27689 -1;32328 -1;28532 -1;32705 -1;29817 -1;33302 -1;32229 -1;38162 -1;35036 -1;38227 -1;37085 -1;38735 -1;37202 -1;38790 -1;38266 -1;38308 -1;38807 -1;38850 -1;38886 -1;38929 -1;39004 -1;39095 -1;39161 -1;39239 -1;39317 -1;39408 -1;39486 -1;39577 -1;39668 -1;39773 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08713 B10368.141;26541 B10368.204;32125 B10368.158;27689 B10368.182;32328 B10368.159;28532 B10368.194;32705 B10368.160;29817 B10368.183;33302 B10368.161;32229 B10368.200;38162 B10368.208;35036 B10368.184;38227 B10368.163;37085 B10368.226;38735 B10368.209;37202 B10368.185;38790 B10368.223;38266 B10368.203;38308 B10368.166;38807 B10368.186;38850 B10368.167;38886 B10368.196;38929 B10368.168;39004 B10368.187;39095 B10368.169;39161 B10368.201;39239 B10368.170;39317 B10368.188;39408 B10368.171;39486 B10368.197;39577 B10368.172;39668 B10368.189;39773 B10368.173"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-730843) 67108864, degreeTerms% "08719 1;08725 -1;17795 -1;19562 -1;19617 -1;20963 -1;22757 -1;26786 -1;26852 -1;30787 -1;22967 -1;27023 -1;27074 -1;31041 -1;30522 -1;36827 -1;36876 -1;37938 -1;32123 -1;32326 -1;32703 -1;33300 -1;38163 -1;38228 -1;38736 -1;38791 -1;38309 -1;38851 -1;38930 -1;39096 -1;39240 -1;39409 -1;39578 -1;39774 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08725 B10368.141;17795 B10368.142;19562 B10368.143;19617 B10368.144;20963 B10368.145;22757 B10368.146;26786 B10368.147;26852 B10368.148;30787 B10368.149;22967 B10368.150;27023 B10368.207;27074 B10368.152;31041 B10368.153;30522 B10368.154;36827 B10368.155;36876 B10368.156;37938 B10368.157;32123 B10368.158;32326 B10368.159;32703 B10368.160;33300 B10368.161;38163 B10368.208;38228 B10368.163;38736 B10368.209;38791 B10368.223;38309 B10368.166;38851 B10368.167;38930 B10368.168;39096 B10368.169;39240 B10368.170;39409 B10368.171;39578 B10368.172;39774 B10368.173"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1295421) 16777216, degreeTerms% "08719 1;08724 -1;18191 -1;19562 -1;20101 -1;20963 -1;24844 -1;26786 -1;28251 -1;30787 -1;26553 -1;27023 -1;30901 -1;31041 -1;34895 -1;36827 -1;37883 -1;37938 -1;27686 -1;32326 -1;29815 -1;33300 -1;35038 -1;38228 -1;37203 -1;38791 -1;38808 -1;38851 -1;39005 -1;39096 -1;39318 -1;39409 -1;39669 -1;39774 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08724 B10368.141;18191 B10368.174;19562 B10368.143;20101 B10368.175;20963 B10368.145;24844 B10368.176;26786 B10368.147;28251 B10368.177;30787 B10368.149;26553 B10368.178;27023 B10368.207;30901 B10368.179;31041 B10368.153;34895 B10368.180;36827 B10368.155;37883 B10368.181;37938 B10368.157;27686 B10368.182;32326 B10368.159;29815 B10368.183;33300 B10368.161;35038 B10368.184;38228 B10368.163;37203 B10368.185;38791 B10368.223;38808 B10368.186;38851 B10368.167;39005 B10368.187;39096 B10368.169;39318 B10368.188;39409 B10368.171;39669 B10368.189;39774 B10368.173"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-802705) 16777216, degreeTerms% "08719 1;08723 -1;18548 -1;19617 -1;20101 -1;20963 -1;26430 -1;26852 -1;28251 -1;30787 -1;26729 -1;27074 -1;30901 -1;31041 -1;36781 -1;36876 -1;37883 -1;37938 -1;28529 -1;32703 -1;29815 -1;33300 -1;37086 -1;38736 -1;37203 -1;38791 -1;38887 -1;38930 -1;39005 -1;39096 -1;39487 -1;39578 -1;39669 -1;39774 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08723 B10368.141;18548 B10368.190;19617 B10368.144;20101 B10368.175;20963 B10368.145;26430 B10368.224;26852 B10368.148;28251 B10368.177;30787 B10368.149;26729 B10368.192;27074 B10368.152;30901 B10368.179;31041 B10368.153;36781 B10368.225;36876 B10368.156;37883 B10368.181;37938 B10368.157;28529 B10368.194;32703 B10368.160;29815 B10368.183;33300 B10368.161;37086 B10368.226;38736 B10368.209;37203 B10368.185;38791 B10368.223;38887 B10368.196;38930 B10368.168;39005 B10368.187;39096 B10368.169;39487 B10368.197;39578 B10368.172;39669 B10368.189;39774 B10368.173"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1527997) 33554432, degreeTerms% "08719 1;08722 -1;21863 -1;22757 -1;24844 -1;26786 -1;26430 -1;26852 -1;28251 -1;30787 -1;28143 -1;30522 -1;34895 -1;36827 -1;36781 -1;36876 -1;37883 -1;37938 -1;32231 -1;38163 -1;35038 -1;38228 -1;37086 -1;38736 -1;37203 -1;38791 -1;39162 -1;39240 -1;39318 -1;39409 -1;39487 -1;39578 -1;39669 -1;39774 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08722 B10368.141;21863 B10368.198;22757 B10368.146;24844 B10368.176;26786 B10368.147;26430 B10368.224;26852 B10368.148;28251 B10368.177;30787 B10368.149;28143 B10368.199;30522 B10368.154;34895 B10368.180;36827 B10368.155;36781 B10368.225;36876 B10368.156;37883 B10368.181;37938 B10368.157;32231 B10368.200;38163 B10368.208;35038 B10368.184;38228 B10368.163;37086 B10368.226;38736 B10368.209;37203 B10368.185;38791 B10368.223;39162 B10368.201;39240 B10368.170;39318 B10368.188;39409 B10368.171;39487 B10368.197;39578 B10368.172;39669 B10368.189;39774 B10368.173"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-92357) 2097152, degreeTerms% "08719 1;08721 -1;22532 -1;22967 -1;26553 -1;27023 -1;26729 -1;27074 -1;30901 -1;31041 -1;28143 -1;30522 -1;34895 -1;36827 -1;36781 -1;36876 -1;37883 -1;37938 -1;38267 -1;38309 -1;38808 -1;38851 -1;38887 -1;38930 -1;39005 -1;39096 -1;39162 -1;39240 -1;39318 -1;39409 -1;39487 -1;39578 -1;39669 -1;39774 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08721 B10368.141;22532 B10368.202;22967 B10368.150;26553 B10368.178;27023 B10368.207;26729 B10368.192;27074 B10368.152;30901 B10368.179;31041 B10368.153;28143 B10368.199;30522 B10368.154;34895 B10368.180;36827 B10368.155;36781 B10368.225;36876 B10368.156;37883 B10368.181;37938 B10368.157;38267 B10368.203;38309 B10368.166;38808 B10368.186;38851 B10368.167;38887 B10368.196;38930 B10368.168;39005 B10368.187;39096 B10368.169;39162 B10368.201;39240 B10368.170;39318 B10368.188;39409 B10368.171;39487 B10368.197;39578 B10368.172;39669 B10368.189;39774 B10368.173"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1973077) 33554432, degreeTerms% "08719 1;08720 -1;26505 -1;32123 -1;27686 -1;32326 -1;28529 -1;32703 -1;29815 -1;33300 -1;32231 -1;38163 -1;35038 -1;38228 -1;37086 -1;38736 -1;37203 -1;38791 -1;38267 -1;38309 -1;38808 -1;38851 -1;38887 -1;38930 -1;39005 -1;39096 -1;39162 -1;39240 -1;39318 -1;39409 -1;39487 -1;39578 -1;39669 -1;39774 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08720 B10368.141;26505 B10368.204;32123 B10368.158;27686 B10368.182;32326 B10368.159;28529 B10368.194;32703 B10368.160;29815 B10368.183;33300 B10368.161;32231 B10368.200;38163 B10368.208;35038 B10368.184;38228 B10368.163;37086 B10368.226;38736 B10368.209;37203 B10368.185;38791 B10368.223;38267 B10368.203;38309 B10368.166;38808 B10368.186;38851 B10368.167;38887 B10368.196;38930 B10368.168;39005 B10368.187;39096 B10368.169;39162 B10368.201;39240 B10368.170;39318 B10368.188;39409 B10368.171;39487 B10368.197;39578 B10368.172;39669 B10368.189;39774 B10368.173"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02906 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-418997) 33554432, degreeTerms% "02906 1;02908 -1;08732 -1;10102 -1;10464 -1;11298 -1;12630 -1;13179 -1;13652 -1;14097 -1;13551 -1;14631 -1;14717 -1;14951 -1;14802 -1;15003 -1;15192 -1;15354 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02908 B10368.109;08732 B10368.110;10102 B10368.210;10464 B10368.112;11298 B10368.113;12630 B10368.114;13179 B10368.115;13652 B10368.217;14097 B10368.117;13551 B10368.118;14631 B10368.211;14717 B10368.222;14951 B10368.121;14802 B10368.122;15003 B10368.212;15192 B10368.124;15354 B10368.125"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02906 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-127839) 8388608, degreeTerms% "02906 1;02920 -1;05736 -1;10102 -1;07907 -1;11298 -1;07938 -1;13179 -1;10789 -1;14097 -1;10132 -1;14631 -1;13215 -1;14951 -1;11375 -1;15003 -1;14144 -1;15354 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02920 B10368.109;05736 B10368.126;07907 B10368.127;07938 B10368.128;10789 B10368.129;10102 B10368.210;11298 B10368.113;13179 B10368.115;14097 B10368.117;10132 B10368.227;13215 B10368.131;11375 B10368.132;14144 B10368.133;14631 B10368.211;14951 B10368.121;15003 B10368.212;15354 B10368.125"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02906 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (68935) 33554432, degreeTerms% "02906 1;02915 -1;06455 -1;10464 -1;07907 -1;11298 -1;10243 -1;13652 -1;10789 -1;14097 -1;12665 -1;14717 -1;13215 -1;14951 -1;13695 -1;15192 -1;14144 -1;15354 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02915 B10368.109;06455 B10368.134;07907 B10368.127;10243 B10368.228;10789 B10368.129;10464 B10368.112;11298 B10368.113;13652 B10368.217;14097 B10368.117;12665 B10368.136;13215 B10368.131;13695 B10368.137;14144 B10368.133;14717 B10368.222;14951 B10368.121;15192 B10368.124;15354 B10368.125"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02906 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3180353) 67108864, degreeTerms% "02906 1;02911 -1;06524 -1;12630 -1;07938 -1;13179 -1;10243 -1;13652 -1;10789 -1;14097 -1;10594 -1;14802 -1;11375 -1;15003 -1;13695 -1;15192 -1;14144 -1;15354 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02911 B10368.109;06524 B10368.138;07938 B10368.128;10243 B10368.228;10789 B10368.129;12630 B10368.114;13179 B10368.115;13652 B10368.217;14097 B10368.117;10594 B10368.139;11375 B10368.132;13695 B10368.137;14144 B10368.133;14802 B10368.122;15003 B10368.212;15192 B10368.124;15354 B10368.125"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02906 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1374791) 67108864, degreeTerms% "02906 1;02907 -1;08861 -1;13551 -1;10132 -1;14631 -1;12665 -1;14717 -1;13215 -1;14951 -1;10594 -1;14802 -1;11375 -1;15003 -1;13695 -1;15192 -1;14144 -1;15354 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02907 B10368.109;08861 B10368.140;10132 B10368.227;12665 B10368.136;13215 B10368.131;10594 B10368.139;11375 B10368.132;13695 B10368.137;14144 B10368.133;13551 B10368.118;14631 B10368.211;14717 B10368.222;14951 B10368.121;14802 B10368.122;15003 B10368.212;15192 B10368.124;15354 B10368.125"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2272531) 67108864, degreeTerms% "08726 1;08732 -1;17796 -1;19563 -1;19618 -1;20964 -1;22761 -1;26787 -1;26853 -1;30788 -1;22971 -1;27025 -1;27075 -1;31042 -1;30529 -1;36831 -1;36877 -1;37940 -1;32089 -1;32274 -1;32651 -1;33237 -1;38153 -1;38189 -1;38727 -1;38758 -1;38312 -1;38854 -1;38933 -1;39097 -1;39241 -1;39410 -1;39579 -1;39775 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08732 B10368.141;17796 B10368.142;19563 B10368.143;19618 B10368.144;20964 B10368.145;22761 B10368.146;26787 B10368.147;26853 B10368.148;30788 B10368.149;22971 B10368.150;27025 B10368.207;27075 B10368.152;31042 B10368.153;30529 B10368.154;36831 B10368.155;36877 B10368.156;37940 B10368.157;32089 B10368.158;32274 B10368.159;32651 B10368.160;33237 B10368.161;38153 B10368.162;38189 B10368.163;38727 B10368.229;38758 B10368.165;38312 B10368.166;38854 B10368.167;38933 B10368.168;39097 B10368.169;39241 B10368.170;39410 B10368.171;39579 B10368.172;39775 B10368.173"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-842413) 33554432, degreeTerms% "08726 1;08731 -1;18168 -1;19563 -1;20070 -1;20964 -1;24823 -1;26787 -1;28198 -1;30788 -1;26555 -1;27025 -1;30902 -1;31042 -1;34886 -1;36831 -1;37884 -1;37940 -1;27644 -1;32274 -1;29763 -1;33237 -1;35015 -1;38189 -1;37137 -1;38758 -1;38811 -1;38854 -1;39006 -1;39097 -1;39319 -1;39410 -1;39670 -1;39775 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08731 B10368.141;18168 B10368.174;19563 B10368.143;20070 B10368.175;20964 B10368.145;24823 B10368.176;26787 B10368.147;28198 B10368.177;30788 B10368.149;26555 B10368.178;27025 B10368.207;30902 B10368.179;31042 B10368.153;34886 B10368.180;36831 B10368.155;37884 B10368.181;37940 B10368.157;27644 B10368.182;32274 B10368.159;29763 B10368.183;33237 B10368.161;35015 B10368.184;38189 B10368.163;37137 B10368.185;38758 B10368.165;38811 B10368.186;38854 B10368.167;39006 B10368.187;39097 B10368.169;39319 B10368.188;39410 B10368.171;39670 B10368.189;39775 B10368.173"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1421173) 67108864, degreeTerms% "08726 1;08730 -1;18517 -1;19618 -1;20070 -1;20964 -1;26432 -1;26853 -1;28198 -1;30788 -1;26731 -1;27075 -1;30902 -1;31042 -1;36784 -1;36877 -1;37884 -1;37940 -1;28487 -1;32651 -1;29763 -1;33237 -1;37059 -1;38727 -1;37137 -1;38758 -1;38890 -1;38933 -1;39006 -1;39097 -1;39488 -1;39579 -1;39670 -1;39775 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08730 B10368.141;18517 B10368.190;19618 B10368.144;20070 B10368.175;20964 B10368.145;26432 B10368.224;26853 B10368.148;28198 B10368.177;30788 B10368.149;26731 B10368.192;27075 B10368.152;30902 B10368.179;31042 B10368.153;36784 B10368.225;36877 B10368.156;37884 B10368.181;37940 B10368.157;28487 B10368.194;32651 B10368.160;29763 B10368.183;33237 B10368.161;37059 B10368.226;38727 B10368.229;37137 B10368.185;38758 B10368.165;38890 B10368.196;38933 B10368.168;39006 B10368.187;39097 B10368.169;39488 B10368.197;39579 B10368.172;39670 B10368.189;39775 B10368.173"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5629) 524288, degreeTerms% "08726 1;08729 -1;21864 -1;22761 -1;24823 -1;26787 -1;26432 -1;26853 -1;28198 -1;30788 -1;28144 -1;30529 -1;34886 -1;36831 -1;36784 -1;36877 -1;37884 -1;37940 -1;32233 -1;38153 -1;35015 -1;38189 -1;37059 -1;38727 -1;37137 -1;38758 -1;39163 -1;39241 -1;39319 -1;39410 -1;39488 -1;39579 -1;39670 -1;39775 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08729 B10368.141;21864 B10368.198;22761 B10368.146;24823 B10368.176;26787 B10368.147;26432 B10368.224;26853 B10368.148;28198 B10368.177;30788 B10368.149;28144 B10368.199;30529 B10368.154;34886 B10368.180;36831 B10368.155;36784 B10368.225;36877 B10368.156;37884 B10368.181;37940 B10368.157;32233 B10368.200;38153 B10368.162;35015 B10368.184;38189 B10368.163;37059 B10368.226;38727 B10368.229;37137 B10368.185;38758 B10368.165;39163 B10368.201;39241 B10368.170;39319 B10368.188;39410 B10368.171;39488 B10368.197;39579 B10368.172;39670 B10368.189;39775 B10368.173"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-339163) 67108864, degreeTerms% "08726 1;08728 -1;22535 -1;22971 -1;26555 -1;27025 -1;26731 -1;27075 -1;30902 -1;31042 -1;28144 -1;30529 -1;34886 -1;36831 -1;36784 -1;36877 -1;37884 -1;37940 -1;38270 -1;38312 -1;38811 -1;38854 -1;38890 -1;38933 -1;39006 -1;39097 -1;39163 -1;39241 -1;39319 -1;39410 -1;39488 -1;39579 -1;39670 -1;39775 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08728 B10368.141;22535 B10368.202;22971 B10368.150;26555 B10368.178;27025 B10368.207;26731 B10368.192;27075 B10368.152;30902 B10368.179;31042 B10368.153;28144 B10368.199;30529 B10368.154;34886 B10368.180;36831 B10368.155;36784 B10368.225;36877 B10368.156;37884 B10368.181;37940 B10368.157;38270 B10368.203;38312 B10368.166;38811 B10368.186;38854 B10368.167;38890 B10368.196;38933 B10368.168;39006 B10368.187;39097 B10368.169;39163 B10368.201;39241 B10368.170;39319 B10368.188;39410 B10368.171;39488 B10368.197;39579 B10368.172;39670 B10368.189;39775 B10368.173"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-495689) 67108864, degreeTerms% "08726 1;08727 -1;26520 -1;32089 -1;27644 -1;32274 -1;28487 -1;32651 -1;29763 -1;33237 -1;32233 -1;38153 -1;35015 -1;38189 -1;37059 -1;38727 -1;37137 -1;38758 -1;38270 -1;38312 -1;38811 -1;38854 -1;38890 -1;38933 -1;39006 -1;39097 -1;39163 -1;39241 -1;39319 -1;39410 -1;39488 -1;39579 -1;39670 -1;39775 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08727 B10368.141;26520 B10368.204;32089 B10368.158;27644 B10368.182;32274 B10368.159;28487 B10368.194;32651 B10368.160;29763 B10368.183;33237 B10368.161;32233 B10368.200;38153 B10368.162;35015 B10368.184;38189 B10368.163;37059 B10368.226;38727 B10368.229;37137 B10368.185;38758 B10368.165;38270 B10368.203;38312 B10368.166;38811 B10368.186;38854 B10368.167;38890 B10368.196;38933 B10368.168;39006 B10368.187;39097 B10368.169;39163 B10368.201;39241 B10368.170;39319 B10368.188;39410 B10368.171;39488 B10368.197;39579 B10368.172;39670 B10368.189;39775 B10368.173"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02883 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (42089) 33554432, degreeTerms% "02883 1;02884 -1;08739 -1;10129 -1;10674 -1;11385 -1;12598 -1;13223 -1;13710 -1;14159 -1;13558 -1;14617 -1;14822 -1;15011 -1;14697 -1;14928 -1;15184 -1;15346 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02884 B10368.109;08739 B10368.140;10129 B10368.130;12598 B10368.220;13223 B10368.131;10674 B10368.139;11385 B10368.132;13710 B10368.137;14159 B10368.133;13558 B10368.214;14617 B10368.211;14697 B10368.222;14928 B10368.121;14822 B10368.122;15011 B10368.212;15184 B10368.124;15346 B10368.125"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02883 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (80197) 67108864, degreeTerms% "02883 1;02898 -1;05728 -1;10129 -1;07945 -1;11385 -1;07900 -1;13223 -1;10774 -1;14159 -1;10092 -1;14617 -1;13171 -1;15011 -1;11289 -1;14928 -1;14084 -1;15346 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02898 B10368.109;05728 B10368.126;07900 B10368.127;07945 B10368.128;10774 B10368.129;10092 B10368.210;11289 B10368.113;13171 B10368.115;14084 B10368.117;10129 B10368.130;13223 B10368.131;11385 B10368.132;14159 B10368.133;14617 B10368.211;14928 B10368.121;15011 B10368.212;15346 B10368.125"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02883 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-106323) 16777216, degreeTerms% "02883 1;02889 -1;06609 -1;10674 -1;07945 -1;11385 -1;10234 -1;13710 -1;10774 -1;14159 -1;12622 -1;14822 -1;13171 -1;15011 -1;13643 -1;15184 -1;14084 -1;15346 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02889 B10368.109;06609 B10368.138;07945 B10368.128;10234 B10368.228;10774 B10368.129;12622 B10368.114;13171 B10368.115;13643 B10368.217;14084 B10368.117;10674 B10368.139;11385 B10368.132;13710 B10368.137;14159 B10368.133;14822 B10368.122;15011 B10368.212;15184 B10368.124;15346 B10368.125"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02883 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-9905) 524288, degreeTerms% "02883 1;02893 -1;06419 -1;12598 -1;07900 -1;13223 -1;10234 -1;13710 -1;10774 -1;14159 -1;10433 -1;14697 -1;11289 -1;14928 -1;13643 -1;15184 -1;14084 -1;15346 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02893 B10368.109;06419 B10368.134;07900 B10368.127;10234 B10368.228;10774 B10368.129;10433 B10368.112;11289 B10368.113;13643 B10368.217;14084 B10368.117;12598 B10368.220;13223 B10368.131;13710 B10368.137;14159 B10368.133;14697 B10368.222;14928 B10368.121;15184 B10368.124;15346 B10368.125"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10480
end
