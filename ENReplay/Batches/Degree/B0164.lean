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
namespace EN.Certificate.ReplayDegreeRows.Rows10496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02883 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-154033) 4194304, degreeTerms% "02883 1;02886 -1;08833 -1;13558 -1;10092 -1;14617 -1;12622 -1;14822 -1;13171 -1;15011 -1;10433 -1;14697 -1;11289 -1;14928 -1;13643 -1;15184 -1;14084 -1;15346 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02886 B10368.109;08833 B10368.110;10092 B10368.210;10433 B10368.112;11289 B10368.113;12622 B10368.114;13171 B10368.115;13643 B10368.217;14084 B10368.117;13558 B10368.214;14617 B10368.211;14697 B10368.222;14928 B10368.121;14822 B10368.122;15011 B10368.212;15184 B10368.124;15346 B10368.125"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08733 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-443239) 67108864, degreeTerms% "08733 1;08739 -1;17797 -1;19564 -1;19622 -1;20965 -1;22758 -1;26788 -1;26857 -1;30789 -1;22972 -1;27026 -1;27080 -1;31045 -1;30523 -1;36828 -1;36880 -1;37941 -1;32104 -1;32301 -1;32691 -1;33267 -1;38166 -1;38207 -1;38741 -1;38782 -1;38314 -1;38856 -1;38937 -1;39098 -1;39242 -1;39411 -1;39580 -1;39776 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08739 B10368.141;17797 B10368.142;19564 B10368.143;19622 B10368.144;20965 B10368.145;22758 B10368.146;26788 B10368.147;26857 B10368.148;30789 B10368.149;22972 B10368.150;27026 B10368.207;27080 B10368.152;31045 B10368.153;30523 B10368.154;36828 B10368.155;36880 B10368.156;37941 B10368.157;32104 B10368.158;32301 B10368.159;32691 B10368.160;33267 B10368.161;38166 B10368.162;38207 B10368.163;38741 B10368.164;38782 B10368.165;38314 B10368.166;38856 B10368.167;38937 B10368.168;39098 B10368.169;39242 B10368.170;39411 B10368.171;39580 B10368.172;39776 B10368.173"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08733 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-228019) 67108864, degreeTerms% "08733 1;08738 -1;18175 -1;19564 -1;20083 -1;20965 -1;24806 -1;26788 -1;28217 -1;30789 -1;26556 -1;27026 -1;30904 -1;31045 -1;34867 -1;36828 -1;37885 -1;37941 -1;27661 -1;32301 -1;29790 -1;33267 -1;35008 -1;38207 -1;37167 -1;38782 -1;38813 -1;38856 -1;39007 -1;39098 -1;39320 -1;39411 -1;39671 -1;39776 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08738 B10368.141;18175 B10368.174;19564 B10368.143;20083 B10368.175;20965 B10368.145;24806 B10368.176;26788 B10368.147;28217 B10368.177;30789 B10368.149;26556 B10368.178;27026 B10368.207;30904 B10368.179;31045 B10368.153;34867 B10368.180;36828 B10368.155;37885 B10368.181;37941 B10368.157;27661 B10368.182;32301 B10368.159;29790 B10368.183;33267 B10368.161;35008 B10368.184;38207 B10368.163;37167 B10368.185;38782 B10368.165;38813 B10368.186;38856 B10368.167;39007 B10368.187;39098 B10368.169;39320 B10368.188;39411 B10368.171;39671 B10368.189;39776 B10368.173"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08733 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-672959) 67108864, degreeTerms% "08733 1;08737 -1;18549 -1;19622 -1;20083 -1;20965 -1;26435 -1;26857 -1;28217 -1;30789 -1;26736 -1;27080 -1;30904 -1;31045 -1;36786 -1;36880 -1;37885 -1;37941 -1;28522 -1;32691 -1;29790 -1;33267 -1;37077 -1;38741 -1;37167 -1;38782 -1;38894 -1;38937 -1;39007 -1;39098 -1;39489 -1;39580 -1;39671 -1;39776 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08737 B10368.141;18549 B10368.190;19622 B10368.144;20083 B10368.175;20965 B10368.145;26435 B10368.224;26857 B10368.148;28217 B10368.177;30789 B10368.149;26736 B10368.192;27080 B10368.152;30904 B10368.179;31045 B10368.153;36786 B10368.225;36880 B10368.156;37885 B10368.181;37941 B10368.157;28522 B10368.194;32691 B10368.160;29790 B10368.183;33267 B10368.161;37077 B10368.195;38741 B10368.164;37167 B10368.185;38782 B10368.165;38894 B10368.196;38937 B10368.168;39007 B10368.187;39098 B10368.169;39489 B10368.197;39580 B10368.172;39671 B10368.189;39776 B10368.173"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08733 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-469507) 67108864, degreeTerms% "08733 1;08736 -1;21859 -1;22758 -1;24806 -1;26788 -1;26435 -1;26857 -1;28217 -1;30789 -1;28136 -1;30523 -1;34867 -1;36828 -1;36786 -1;36880 -1;37885 -1;37941 -1;32212 -1;38166 -1;35008 -1;38207 -1;37077 -1;38741 -1;37167 -1;38782 -1;39164 -1;39242 -1;39320 -1;39411 -1;39489 -1;39580 -1;39671 -1;39776 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08736 B10368.141;21859 B10368.198;22758 B10368.146;24806 B10368.176;26788 B10368.147;26435 B10368.224;26857 B10368.148;28217 B10368.177;30789 B10368.149;28136 B10368.199;30523 B10368.154;34867 B10368.180;36828 B10368.155;36786 B10368.225;36880 B10368.156;37885 B10368.181;37941 B10368.157;32212 B10368.200;38166 B10368.162;35008 B10368.184;38207 B10368.163;37077 B10368.195;38741 B10368.164;37167 B10368.185;38782 B10368.165;39164 B10368.201;39242 B10368.170;39320 B10368.188;39411 B10368.171;39489 B10368.197;39580 B10368.172;39671 B10368.189;39776 B10368.173"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08733 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-444929) 67108864, degreeTerms% "08733 1;08735 -1;22536 -1;22972 -1;26556 -1;27026 -1;26736 -1;27080 -1;30904 -1;31045 -1;28136 -1;30523 -1;34867 -1;36828 -1;36786 -1;36880 -1;37885 -1;37941 -1;38271 -1;38314 -1;38813 -1;38856 -1;38894 -1;38937 -1;39007 -1;39098 -1;39164 -1;39242 -1;39320 -1;39411 -1;39489 -1;39580 -1;39671 -1;39776 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08735 B10368.141;22536 B10368.202;22972 B10368.150;26556 B10368.178;27026 B10368.207;26736 B10368.192;27080 B10368.152;30904 B10368.179;31045 B10368.153;28136 B10368.199;30523 B10368.154;34867 B10368.180;36828 B10368.155;36786 B10368.225;36880 B10368.156;37885 B10368.181;37941 B10368.157;38271 B10368.203;38314 B10368.166;38813 B10368.186;38856 B10368.167;38894 B10368.196;38937 B10368.168;39007 B10368.187;39098 B10368.169;39164 B10368.201;39242 B10368.170;39320 B10368.188;39411 B10368.171;39489 B10368.197;39580 B10368.172;39671 B10368.189;39776 B10368.173"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08733 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-877679) 67108864, degreeTerms% "08733 1;08734 -1;26526 -1;32104 -1;27661 -1;32301 -1;28522 -1;32691 -1;29790 -1;33267 -1;32212 -1;38166 -1;35008 -1;38207 -1;37077 -1;38741 -1;37167 -1;38782 -1;38271 -1;38314 -1;38813 -1;38856 -1;38894 -1;38937 -1;39007 -1;39098 -1;39164 -1;39242 -1;39320 -1;39411 -1;39489 -1;39580 -1;39671 -1;39776 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08734 B10368.141;26526 B10368.204;32104 B10368.158;27661 B10368.182;32301 B10368.159;28522 B10368.194;32691 B10368.160;29790 B10368.183;33267 B10368.161;32212 B10368.200;38166 B10368.162;35008 B10368.184;38207 B10368.163;37077 B10368.195;38741 B10368.164;37167 B10368.185;38782 B10368.165;38271 B10368.203;38314 B10368.166;38813 B10368.186;38856 B10368.167;38894 B10368.196;38937 B10368.168;39007 B10368.187;39098 B10368.169;39164 B10368.201;39242 B10368.170;39320 B10368.188;39411 B10368.171;39489 B10368.197;39580 B10368.172;39671 B10368.189;39776 B10368.173"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02980 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-184115) 4194304, degreeTerms% "02980 1;02981 -1;08746 -1;10155 -1;10695 -1;11418 -1;12637 -1;13309 -1;13790 -1;14236 -1;13489 -1;14624 -1;14854 -1;15042 -1;14753 -1;14989 -1;15227 -1;15389 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02981 B10368.109;08746 B10368.140;10155 B10368.130;12637 B10368.220;13309 B10368.131;10695 B10368.139;11418 B10368.132;13790 B10368.137;14236 B10368.133;13489 B10368.118;14624 B10368.218;14753 B10368.120;14989 B10368.121;14854 B10368.122;15042 B10368.212;15227 B10368.124;15389 B10368.125"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02980 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-219189) 67108864, degreeTerms% "02980 1;02995 -1;05768 -1;10155 -1;08018 -1;11418 -1;07970 -1;13309 -1;10852 -1;14236 -1;10107 -1;14624 -1;13261 -1;15042 -1;11328 -1;14989 -1;14191 -1;15389 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02995 B10368.109;05768 B10368.126;07970 B10368.127;08018 B10368.128;10852 B10368.129;10107 B10368.111;11328 B10368.113;13261 B10368.115;14191 B10368.117;10155 B10368.130;13309 B10368.131;11418 B10368.132;14236 B10368.133;14624 B10368.218;14989 B10368.121;15042 B10368.212;15389 B10368.125"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02980 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4085705) 67108864, degreeTerms% "02980 1;02986 -1;06644 -1;10695 -1;08018 -1;11418 -1;10265 -1;13790 -1;10852 -1;14236 -1;12690 -1;14854 -1;13261 -1;15042 -1;13742 -1;15227 -1;14191 -1;15389 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02986 B10368.109;06644 B10368.138;08018 B10368.128;10265 B10368.135;10852 B10368.129;12690 B10368.114;13261 B10368.115;13742 B10368.116;14191 B10368.117;10695 B10368.139;11418 B10368.132;13790 B10368.137;14236 B10368.133;14854 B10368.122;15042 B10368.212;15227 B10368.124;15389 B10368.125"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02980 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4933189) 67108864, degreeTerms% "02980 1;02990 -1;06531 -1;12637 -1;07970 -1;13309 -1;10265 -1;13790 -1;10852 -1;14236 -1;10587 -1;14753 -1;11328 -1;14989 -1;13742 -1;15227 -1;14191 -1;15389 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02990 B10368.109;06531 B10368.134;07970 B10368.127;10265 B10368.135;10852 B10368.129;10587 B10368.112;11328 B10368.113;13742 B10368.116;14191 B10368.117;12637 B10368.220;13309 B10368.131;13790 B10368.137;14236 B10368.133;14753 B10368.120;14989 B10368.121;15227 B10368.124;15389 B10368.125"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02980 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1821197) 67108864, degreeTerms% "02980 1;02983 -1;08707 -1;13489 -1;10107 -1;14624 -1;12690 -1;14854 -1;13261 -1;15042 -1;10587 -1;14753 -1;11328 -1;14989 -1;13742 -1;15227 -1;14191 -1;15389 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02983 B10368.109;08707 B10368.110;10107 B10368.111;10587 B10368.112;11328 B10368.113;12690 B10368.114;13261 B10368.115;13742 B10368.116;14191 B10368.117;13489 B10368.118;14624 B10368.218;14753 B10368.120;14989 B10368.121;14854 B10368.122;15042 B10368.212;15227 B10368.124;15389 B10368.125"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08740 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-275401) 33554432, degreeTerms% "08740 1;08746 -1;17798 -1;19565 -1;19623 -1;20967 -1;22762 -1;26790 -1;26858 -1;30791 -1;22968 -1;27024 -1;27079 -1;31044 -1;30526 -1;36829 -1;36881 -1;37942 -1;32110 -1;32308 -1;32696 -1;33275 -1;38167 -1;38213 -1;38742 -1;38788 -1;38313 -1;38855 -1;38936 -1;39099 -1;39243 -1;39412 -1;39581 -1;39777 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08746 B10368.141;17798 B10368.142;19565 B10368.143;19623 B10368.144;20967 B10368.145;22762 B10368.146;26790 B10368.147;26858 B10368.148;30791 B10368.149;22968 B10368.150;27024 B10368.207;27079 B10368.152;31044 B10368.153;30526 B10368.154;36829 B10368.155;36881 B10368.156;37942 B10368.157;32110 B10368.158;32308 B10368.159;32696 B10368.160;33275 B10368.161;38167 B10368.208;38213 B10368.163;38742 B10368.209;38788 B10368.165;38313 B10368.166;38855 B10368.167;38936 B10368.168;39099 B10368.169;39243 B10368.170;39412 B10368.171;39581 B10368.172;39777 B10368.173"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08740 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4428793) 67108864, degreeTerms% "08740 1;08745 -1;18181 -1;19565 -1;20090 -1;20967 -1;24830 -1;26790 -1;28232 -1;30791 -1;26554 -1;27024 -1;30903 -1;31044 -1;34874 -1;36829 -1;37886 -1;37942 -1;27674 -1;32308 -1;29797 -1;33275 -1;35021 -1;38213 -1;37175 -1;38788 -1;38812 -1;38855 -1;39008 -1;39099 -1;39321 -1;39412 -1;39672 -1;39777 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08745 B10368.141;18181 B10368.174;19565 B10368.143;20090 B10368.175;20967 B10368.145;24830 B10368.176;26790 B10368.147;28232 B10368.177;30791 B10368.149;26554 B10368.178;27024 B10368.207;30903 B10368.179;31044 B10368.153;34874 B10368.180;36829 B10368.155;37886 B10368.181;37942 B10368.157;27674 B10368.182;32308 B10368.159;29797 B10368.183;33275 B10368.161;35021 B10368.184;38213 B10368.163;37175 B10368.185;38788 B10368.165;38812 B10368.186;38855 B10368.167;39008 B10368.187;39099 B10368.169;39321 B10368.188;39412 B10368.171;39672 B10368.189;39777 B10368.173"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08740 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-389653) 16777216, degreeTerms% "08740 1;08744 -1;18550 -1;19623 -1;20090 -1;20967 -1;26437 -1;26858 -1;28232 -1;30791 -1;26734 -1;27079 -1;30903 -1;31044 -1;36788 -1;36881 -1;37886 -1;37942 -1;28526 -1;32696 -1;29797 -1;33275 -1;37083 -1;38742 -1;37175 -1;38788 -1;38893 -1;38936 -1;39008 -1;39099 -1;39490 -1;39581 -1;39672 -1;39777 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08744 B10368.141;18550 B10368.190;19623 B10368.144;20090 B10368.175;20967 B10368.145;26437 B10368.224;26858 B10368.148;28232 B10368.177;30791 B10368.149;26734 B10368.192;27079 B10368.152;30903 B10368.179;31044 B10368.153;36788 B10368.225;36881 B10368.156;37886 B10368.181;37942 B10368.157;28526 B10368.194;32696 B10368.160;29797 B10368.183;33275 B10368.161;37083 B10368.195;38742 B10368.209;37175 B10368.185;38788 B10368.165;38893 B10368.196;38936 B10368.168;39008 B10368.187;39099 B10368.169;39490 B10368.197;39581 B10368.172;39672 B10368.189;39777 B10368.173"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08740 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3146535) 67108864, degreeTerms% "08740 1;08743 -1;21865 -1;22762 -1;24830 -1;26790 -1;26437 -1;26858 -1;28232 -1;30791 -1;28139 -1;30526 -1;34874 -1;36829 -1;36788 -1;36881 -1;37886 -1;37942 -1;32234 -1;38167 -1;35021 -1;38213 -1;37083 -1;38742 -1;37175 -1;38788 -1;39165 -1;39243 -1;39321 -1;39412 -1;39490 -1;39581 -1;39672 -1;39777 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08743 B10368.141;21865 B10368.198;22762 B10368.146;24830 B10368.176;26790 B10368.147;26437 B10368.224;26858 B10368.148;28232 B10368.177;30791 B10368.149;28139 B10368.199;30526 B10368.154;34874 B10368.180;36829 B10368.155;36788 B10368.225;36881 B10368.156;37886 B10368.181;37942 B10368.157;32234 B10368.200;38167 B10368.208;35021 B10368.184;38213 B10368.163;37083 B10368.195;38742 B10368.209;37175 B10368.185;38788 B10368.165;39165 B10368.201;39243 B10368.170;39321 B10368.188;39412 B10368.171;39490 B10368.197;39581 B10368.172;39672 B10368.189;39777 B10368.173"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08740 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-291487) 33554432, degreeTerms% "08740 1;08742 -1;22526 -1;22968 -1;26554 -1;27024 -1;26734 -1;27079 -1;30903 -1;31044 -1;28139 -1;30526 -1;34874 -1;36829 -1;36788 -1;36881 -1;37886 -1;37942 -1;38264 -1;38313 -1;38812 -1;38855 -1;38893 -1;38936 -1;39008 -1;39099 -1;39165 -1;39243 -1;39321 -1;39412 -1;39490 -1;39581 -1;39672 -1;39777 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08742 B10368.141;22526 B10368.230;22968 B10368.150;26554 B10368.178;27024 B10368.207;26734 B10368.192;27079 B10368.152;30903 B10368.179;31044 B10368.153;28139 B10368.199;30526 B10368.154;34874 B10368.180;36829 B10368.155;36788 B10368.225;36881 B10368.156;37886 B10368.181;37942 B10368.157;38264 B10368.216;38313 B10368.166;38812 B10368.186;38855 B10368.167;38893 B10368.196;38936 B10368.168;39008 B10368.187;39099 B10368.169;39165 B10368.201;39243 B10368.170;39321 B10368.188;39412 B10368.171;39490 B10368.197;39581 B10368.172;39672 B10368.189;39777 B10368.173"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08740 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-13277) 131072, degreeTerms% "08740 1;08741 -1;26535 -1;32110 -1;27674 -1;32308 -1;28526 -1;32696 -1;29797 -1;33275 -1;32234 -1;38167 -1;35021 -1;38213 -1;37083 -1;38742 -1;37175 -1;38788 -1;38264 -1;38313 -1;38812 -1;38855 -1;38893 -1;38936 -1;39008 -1;39099 -1;39165 -1;39243 -1;39321 -1;39412 -1;39490 -1;39581 -1;39672 -1;39777 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08741 B10368.141;26535 B10368.204;32110 B10368.158;27674 B10368.182;32308 B10368.159;28526 B10368.194;32696 B10368.160;29797 B10368.183;33275 B10368.161;32234 B10368.200;38167 B10368.208;35021 B10368.184;38213 B10368.163;37083 B10368.195;38742 B10368.209;37175 B10368.185;38788 B10368.165;38264 B10368.216;38313 B10368.166;38812 B10368.186;38855 B10368.167;38893 B10368.196;38936 B10368.168;39008 B10368.187;39099 B10368.169;39165 B10368.201;39243 B10368.170;39321 B10368.188;39412 B10368.171;39490 B10368.197;39581 B10368.172;39672 B10368.189;39777 B10368.173"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03035 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-192615) 16777216, degreeTerms% "03035 1;03036 -1;08753 -1;10195 -1;10520 -1;11445 -1;12605 -1;13334 -1;13704 -1;14270 -1;13565 -1;14640 -1;14848 -1;15098 -1;14789 -1;15077 -1;15245 -1;15407 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03036 B10368.109;08753 B10368.140;10195 B10368.227;12605 B10368.220;13334 B10368.131;10520 B10368.139;11445 B10368.132;13704 B10368.221;14270 B10368.133;13565 B10368.214;14640 B10368.231;14789 B10368.222;15077 B10368.121;14848 B10368.206;15098 B10368.123;15245 B10368.124;15407 B10368.125"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03035 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1315801) 67108864, degreeTerms% "03035 1;03050 -1;05804 -1;10195 -1;08037 -1;11445 -1;08030 -1;13334 -1;10885 -1;14270 -1;10186 -1;14640 -1;13326 -1;15098 -1;11435 -1;15077 -1;14255 -1;15407 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03050 B10368.109;05804 B10368.126;08030 B10368.127;08037 B10368.128;10885 B10368.129;10186 B10368.210;11435 B10368.113;13326 B10368.115;14255 B10368.117;10195 B10368.227;13334 B10368.131;11445 B10368.132;14270 B10368.133;14640 B10368.231;15077 B10368.121;15098 B10368.123;15407 B10368.125"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03035 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2715513) 67108864, degreeTerms% "03035 1;03041 -1;06504 -1;10520 -1;08037 -1;11445 -1;10228 -1;13704 -1;10885 -1;14270 -1;12705 -1;14848 -1;13326 -1;15098 -1;13676 -1;15245 -1;14255 -1;15407 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03041 B10368.109;06504 B10368.138;08037 B10368.128;10228 B10368.219;10885 B10368.129;12705 B10368.205;13326 B10368.115;13676 B10368.217;14255 B10368.117;10520 B10368.139;11445 B10368.132;13704 B10368.221;14270 B10368.133;14848 B10368.206;15098 B10368.123;15245 B10368.124;15407 B10368.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03035 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-247065) 16777216, degreeTerms% "03035 1;03045 -1;06468 -1;12605 -1;08030 -1;13334 -1;10228 -1;13704 -1;10885 -1;14270 -1;10489 -1;14789 -1;11435 -1;15077 -1;13676 -1;15245 -1;14255 -1;15407 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03045 B10368.109;06468 B10368.134;08030 B10368.127;10228 B10368.219;10885 B10368.129;10489 B10368.112;11435 B10368.113;13676 B10368.217;14255 B10368.117;12605 B10368.220;13334 B10368.131;13704 B10368.221;14270 B10368.133;14789 B10368.222;15077 B10368.121;15245 B10368.124;15407 B10368.125"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03035 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-999091) 33554432, degreeTerms% "03035 1;03038 -1;08896 -1;13565 -1;10186 -1;14640 -1;12705 -1;14848 -1;13326 -1;15098 -1;10489 -1;14789 -1;11435 -1;15077 -1;13676 -1;15245 -1;14255 -1;15407 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03038 B10368.109;08896 B10368.110;10186 B10368.210;10489 B10368.112;11435 B10368.113;12705 B10368.205;13326 B10368.115;13676 B10368.217;14255 B10368.117;13565 B10368.214;14640 B10368.231;14789 B10368.222;15077 B10368.121;14848 B10368.206;15098 B10368.123;15245 B10368.124;15407 B10368.125"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08747 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2975161) 67108864, degreeTerms% "08747 1;08753 -1;17799 -1;19567 -1;19619 -1;20968 -1;22759 -1;26791 -1;26854 -1;30792 -1;22973 -1;27030 -1;27078 -1;31048 -1;30524 -1;36833 -1;36878 -1;37943 -1;32115 -1;32314 -1;32670 -1;33288 -1;38168 -1;38218 -1;38739 -1;38792 -1;38316 -1;38858 -1;38935 -1;39100 -1;39244 -1;39413 -1;39582 -1;39778 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08753 B10368.141;17799 B10368.142;19567 B10368.143;19619 B10368.144;20968 B10368.145;22759 B10368.146;26791 B10368.147;26854 B10368.148;30792 B10368.149;22973 B10368.150;27030 B10368.207;27078 B10368.152;31048 B10368.153;30524 B10368.154;36833 B10368.155;36878 B10368.156;37943 B10368.157;32115 B10368.158;32314 B10368.159;32670 B10368.160;33288 B10368.161;38168 B10368.208;38218 B10368.163;38739 B10368.229;38792 B10368.223;38316 B10368.166;38858 B10368.167;38935 B10368.168;39100 B10368.169;39244 B10368.170;39413 B10368.171;39582 B10368.172;39778 B10368.173"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08747 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-338343) 8388608, degreeTerms% "08747 1;08752 -1;18192 -1;19567 -1;20094 -1;20968 -1;24842 -1;26791 -1;28238 -1;30792 -1;26560 -1;27030 -1;30906 -1;31048 -1;34893 -1;36833 -1;37888 -1;37943 -1;27679 -1;32314 -1;29808 -1;33288 -1;35033 -1;38218 -1;37188 -1;38792 -1;38815 -1;38858 -1;39009 -1;39100 -1;39322 -1;39413 -1;39673 -1;39778 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08752 B10368.141;18192 B10368.174;19567 B10368.143;20094 B10368.175;20968 B10368.145;24842 B10368.176;26791 B10368.147;28238 B10368.177;30792 B10368.149;26560 B10368.178;27030 B10368.207;30906 B10368.179;31048 B10368.153;34893 B10368.180;36833 B10368.155;37888 B10368.181;37943 B10368.157;27679 B10368.182;32314 B10368.159;29808 B10368.183;33288 B10368.161;35033 B10368.184;38218 B10368.163;37188 B10368.185;38792 B10368.223;38815 B10368.186;38858 B10368.167;39009 B10368.187;39100 B10368.169;39322 B10368.188;39413 B10368.171;39673 B10368.189;39778 B10368.173"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08747 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3040085) 67108864, degreeTerms% "08747 1;08751 -1;18525 -1;19619 -1;20094 -1;20968 -1;26431 -1;26854 -1;28238 -1;30792 -1;26732 -1;27078 -1;30906 -1;31048 -1;36782 -1;36878 -1;37888 -1;37943 -1;28496 -1;32670 -1;29808 -1;33288 -1;37075 -1;38739 -1;37188 -1;38792 -1;38892 -1;38935 -1;39009 -1;39100 -1;39491 -1;39582 -1;39673 -1;39778 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08751 B10368.141;18525 B10368.190;19619 B10368.144;20094 B10368.175;20968 B10368.145;26431 B10368.224;26854 B10368.148;28238 B10368.177;30792 B10368.149;26732 B10368.192;27078 B10368.152;30906 B10368.179;31048 B10368.153;36782 B10368.225;36878 B10368.156;37888 B10368.181;37943 B10368.157;28496 B10368.194;32670 B10368.160;29808 B10368.183;33288 B10368.161;37075 B10368.226;38739 B10368.229;37188 B10368.185;38792 B10368.223;38892 B10368.196;38935 B10368.168;39009 B10368.187;39100 B10368.169;39491 B10368.197;39582 B10368.172;39673 B10368.189;39778 B10368.173"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08747 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (63931) 67108864, degreeTerms% "08747 1;08750 -1;21860 -1;22759 -1;24842 -1;26791 -1;26431 -1;26854 -1;28238 -1;30792 -1;28137 -1;30524 -1;34893 -1;36833 -1;36782 -1;36878 -1;37888 -1;37943 -1;32221 -1;38168 -1;35033 -1;38218 -1;37075 -1;38739 -1;37188 -1;38792 -1;39166 -1;39244 -1;39322 -1;39413 -1;39491 -1;39582 -1;39673 -1;39778 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08750 B10368.141;21860 B10368.198;22759 B10368.146;24842 B10368.176;26791 B10368.147;26431 B10368.224;26854 B10368.148;28238 B10368.177;30792 B10368.149;28137 B10368.199;30524 B10368.154;34893 B10368.180;36833 B10368.155;36782 B10368.225;36878 B10368.156;37888 B10368.181;37943 B10368.157;32221 B10368.200;38168 B10368.208;35033 B10368.184;38218 B10368.163;37075 B10368.226;38739 B10368.229;37188 B10368.185;38792 B10368.223;39166 B10368.201;39244 B10368.170;39322 B10368.188;39413 B10368.171;39491 B10368.197;39582 B10368.172;39673 B10368.189;39778 B10368.173"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08747 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-541377) 16777216, degreeTerms% "08747 1;08749 -1;22537 -1;22973 -1;26560 -1;27030 -1;26732 -1;27078 -1;30906 -1;31048 -1;28137 -1;30524 -1;34893 -1;36833 -1;36782 -1;36878 -1;37888 -1;37943 -1;38273 -1;38316 -1;38815 -1;38858 -1;38892 -1;38935 -1;39009 -1;39100 -1;39166 -1;39244 -1;39322 -1;39413 -1;39491 -1;39582 -1;39673 -1;39778 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08749 B10368.141;22537 B10368.202;22973 B10368.150;26560 B10368.178;27030 B10368.207;26732 B10368.192;27078 B10368.152;30906 B10368.179;31048 B10368.153;28137 B10368.199;30524 B10368.154;34893 B10368.180;36833 B10368.155;36782 B10368.225;36878 B10368.156;37888 B10368.181;37943 B10368.157;38273 B10368.203;38316 B10368.166;38815 B10368.186;38858 B10368.167;38892 B10368.196;38935 B10368.168;39009 B10368.187;39100 B10368.169;39166 B10368.201;39244 B10368.170;39322 B10368.188;39413 B10368.171;39491 B10368.197;39582 B10368.172;39673 B10368.189;39778 B10368.173"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08747 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1845155) 67108864, degreeTerms% "08747 1;08748 -1;26538 -1;32115 -1;27679 -1;32314 -1;28496 -1;32670 -1;29808 -1;33288 -1;32221 -1;38168 -1;35033 -1;38218 -1;37075 -1;38739 -1;37188 -1;38792 -1;38273 -1;38316 -1;38815 -1;38858 -1;38892 -1;38935 -1;39009 -1;39100 -1;39166 -1;39244 -1;39322 -1;39413 -1;39491 -1;39582 -1;39673 -1;39778 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08748 B10368.141;26538 B10368.204;32115 B10368.158;27679 B10368.182;32314 B10368.159;28496 B10368.194;32670 B10368.160;29808 B10368.183;33288 B10368.161;32221 B10368.200;38168 B10368.208;35033 B10368.184;38218 B10368.163;37075 B10368.226;38739 B10368.229;37188 B10368.185;38792 B10368.223;38273 B10368.203;38316 B10368.166;38815 B10368.186;38858 B10368.167;38892 B10368.196;38935 B10368.168;39009 B10368.187;39100 B10368.169;39166 B10368.201;39244 B10368.170;39322 B10368.188;39413 B10368.171;39491 B10368.197;39582 B10368.172;39673 B10368.189;39778 B10368.173"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03077 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-8427135) 67108864, degreeTerms% "03077 1;03078 -1;08760 -1;10202 -1;10611 -1;11465 -1;12644 -1;13353 -1;13784 -1;14296 -1;13537 -1;14647 -1;14816 -1;15117 -1;14814 -1;15115 -1;15257 -1;15419 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03078 B10368.109;08760 B10368.140;10202 B10368.130;12644 B10368.220;13353 B10368.131;10611 B10368.139;11465 B10368.132;13784 B10368.221;14296 B10368.133;13537 B10368.118;14647 B10368.119;14814 B10368.222;15115 B10368.121;14816 B10368.206;15117 B10368.123;15257 B10368.124;15419 B10368.125"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03077 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3702611) 67108864, degreeTerms% "03077 1;03086 -1;05818 -1;10202 -1;08057 -1;11465 -1;08056 -1;13353 -1;10925 -1;14296 -1;10199 -1;14647 -1;13351 -1;15117 -1;11462 -1;15115 -1;14295 -1;15419 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03086 B10368.109;05818 B10368.126;08056 B10368.127;08057 B10368.128;10925 B10368.129;10199 B10368.111;11462 B10368.113;13351 B10368.115;14295 B10368.117;10202 B10368.130;13353 B10368.131;11465 B10368.132;14296 B10368.133;14647 B10368.119;15115 B10368.121;15117 B10368.123;15419 B10368.125"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03077 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1337325) 16777216, degreeTerms% "03077 1;03081 -1;06546 -1;10611 -1;08057 -1;11465 -1;10261 -1;13784 -1;10925 -1;14296 -1;12641 -1;14816 -1;13351 -1;15117 -1;13782 -1;15257 -1;14295 -1;15419 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03081 B10368.109;06546 B10368.138;08057 B10368.128;10261 B10368.219;10925 B10368.129;12641 B10368.205;13351 B10368.115;13782 B10368.217;14295 B10368.117;10611 B10368.139;11465 B10368.132;13784 B10368.221;14296 B10368.133;14816 B10368.206;15117 B10368.123;15257 B10368.124;15419 B10368.125"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03077 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-9706129) 67108864, degreeTerms% "03077 1;03082 -1;06545 -1;12644 -1;08056 -1;13353 -1;10261 -1;13784 -1;10925 -1;14296 -1;10608 -1;14814 -1;11462 -1;15115 -1;13782 -1;15257 -1;14295 -1;15419 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03082 B10368.215;06545 B10368.134;08056 B10368.127;10261 B10368.219;10925 B10368.129;10608 B10368.112;11462 B10368.113;13782 B10368.217;14295 B10368.117;12644 B10368.220;13353 B10368.131;13784 B10368.221;14296 B10368.133;14814 B10368.222;15115 B10368.121;15257 B10368.124;15419 B10368.125"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03077 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-877875) 67108864, degreeTerms% "03077 1;03079 -1;08756 -1;13537 -1;10199 -1;14647 -1;12641 -1;14816 -1;13351 -1;15117 -1;10608 -1;14814 -1;11462 -1;15115 -1;13782 -1;15257 -1;14295 -1;15419 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03079 B10368.215;08756 B10368.110;10199 B10368.111;10608 B10368.112;11462 B10368.113;12641 B10368.205;13351 B10368.115;13782 B10368.217;14295 B10368.117;13537 B10368.118;14647 B10368.119;14814 B10368.222;15115 B10368.121;14816 B10368.206;15117 B10368.123;15257 B10368.124;15419 B10368.125"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08754 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4011583) 67108864, degreeTerms% "08754 1;08760 -1;17800 -1;19568 -1;19620 -1;20970 -1;22763 -1;26792 -1;26856 -1;30794 -1;22969 -1;27028 -1;27076 -1;31047 -1;30527 -1;36835 -1;36879 -1;37944 -1;32119 -1;32319 -1;32678 -1;33293 -1;38169 -1;38222 -1;38740 -1;38793 -1;38315 -1;38857 -1;38934 -1;39101 -1;39245 -1;39414 -1;39583 -1;39779 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08760 B10368.141;17800 B10368.142;19568 B10368.143;19620 B10368.144;20970 B10368.145;22763 B10368.146;26792 B10368.147;26856 B10368.148;30794 B10368.149;22969 B10368.150;27028 B10368.207;27076 B10368.152;31047 B10368.153;30527 B10368.154;36835 B10368.155;36879 B10368.156;37944 B10368.157;32119 B10368.158;32319 B10368.159;32678 B10368.160;33293 B10368.161;38169 B10368.208;38222 B10368.163;38740 B10368.209;38793 B10368.223;38315 B10368.166;38857 B10368.167;38934 B10368.168;39101 B10368.169;39245 B10368.170;39414 B10368.171;39583 B10368.172;39779 B10368.173"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08754 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4099231) 67108864, degreeTerms% "08754 1;08759 -1;18193 -1;19568 -1;20098 -1;20970 -1;24845 -1;26792 -1;28247 -1;30794 -1;26558 -1;27028 -1;30905 -1;31047 -1;34894 -1;36835 -1;37889 -1;37944 -1;27683 -1;32319 -1;29812 -1;33293 -1;35040 -1;38222 -1;37193 -1;38793 -1;38814 -1;38857 -1;39010 -1;39101 -1;39323 -1;39414 -1;39674 -1;39779 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08759 B10368.141;18193 B10368.174;19568 B10368.143;20098 B10368.175;20970 B10368.145;24845 B10368.176;26792 B10368.147;28247 B10368.177;30794 B10368.149;26558 B10368.178;27028 B10368.207;30905 B10368.179;31047 B10368.153;34894 B10368.180;36835 B10368.155;37889 B10368.181;37944 B10368.157;27683 B10368.182;32319 B10368.159;29812 B10368.183;33293 B10368.161;35040 B10368.184;38222 B10368.163;37193 B10368.185;38793 B10368.223;38814 B10368.186;38857 B10368.167;39010 B10368.187;39101 B10368.169;39323 B10368.188;39414 B10368.171;39674 B10368.189;39779 B10368.173"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08754 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-9707) 524288, degreeTerms% "08754 1;08758 -1;18532 -1;19620 -1;20098 -1;20970 -1;26433 -1;26856 -1;28247 -1;30794 -1;26730 -1;27076 -1;30905 -1;31047 -1;36783 -1;36879 -1;37889 -1;37944 -1;28511 -1;32678 -1;29812 -1;33293 -1;37081 -1;38740 -1;37193 -1;38793 -1;38891 -1;38934 -1;39010 -1;39101 -1;39492 -1;39583 -1;39674 -1;39779 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08758 B10368.141;18532 B10368.190;19620 B10368.144;20098 B10368.175;20970 B10368.145;26433 B10368.224;26856 B10368.148;28247 B10368.177;30794 B10368.149;26730 B10368.192;27076 B10368.152;30905 B10368.179;31047 B10368.153;36783 B10368.225;36879 B10368.156;37889 B10368.181;37944 B10368.157;28511 B10368.194;32678 B10368.160;29812 B10368.183;33293 B10368.161;37081 B10368.226;38740 B10368.209;37193 B10368.185;38793 B10368.223;38891 B10368.196;38934 B10368.168;39010 B10368.187;39101 B10368.169;39492 B10368.197;39583 B10368.172;39674 B10368.189;39779 B10368.173"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08754 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1100245) 16777216, degreeTerms% "08754 1;08757 -1;21866 -1;22763 -1;24845 -1;26792 -1;26433 -1;26856 -1;28247 -1;30794 -1;28140 -1;30527 -1;34894 -1;36835 -1;36783 -1;36879 -1;37889 -1;37944 -1;32236 -1;38169 -1;35040 -1;38222 -1;37081 -1;38740 -1;37193 -1;38793 -1;39167 -1;39245 -1;39323 -1;39414 -1;39492 -1;39583 -1;39674 -1;39779 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08757 B10368.141;21866 B10368.198;22763 B10368.146;24845 B10368.176;26792 B10368.147;26433 B10368.224;26856 B10368.148;28247 B10368.177;30794 B10368.149;28140 B10368.199;30527 B10368.154;34894 B10368.180;36835 B10368.155;36783 B10368.225;36879 B10368.156;37889 B10368.181;37944 B10368.157;32236 B10368.200;38169 B10368.208;35040 B10368.184;38222 B10368.163;37081 B10368.226;38740 B10368.209;37193 B10368.185;38793 B10368.223;39167 B10368.201;39245 B10368.170;39323 B10368.188;39414 B10368.171;39492 B10368.197;39583 B10368.172;39674 B10368.189;39779 B10368.173"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08754 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2976563) 67108864, degreeTerms% "08754 1;08756 -1;22533 -1;22969 -1;26558 -1;27028 -1;26730 -1;27076 -1;30905 -1;31047 -1;28140 -1;30527 -1;34894 -1;36835 -1;36783 -1;36879 -1;37889 -1;37944 -1;38272 -1;38315 -1;38814 -1;38857 -1;38891 -1;38934 -1;39010 -1;39101 -1;39167 -1;39245 -1;39323 -1;39414 -1;39492 -1;39583 -1;39674 -1;39779 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08756 B10368.141;22533 B10368.202;22969 B10368.150;26558 B10368.178;27028 B10368.207;26730 B10368.192;27076 B10368.152;30905 B10368.179;31047 B10368.153;28140 B10368.199;30527 B10368.154;34894 B10368.180;36835 B10368.155;36783 B10368.225;36879 B10368.156;37889 B10368.181;37944 B10368.157;38272 B10368.216;38315 B10368.166;38814 B10368.186;38857 B10368.167;38891 B10368.196;38934 B10368.168;39010 B10368.187;39101 B10368.169;39167 B10368.201;39245 B10368.170;39323 B10368.188;39414 B10368.171;39492 B10368.197;39583 B10368.172;39674 B10368.189;39779 B10368.173"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08754 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3858499) 67108864, degreeTerms% "08754 1;08755 -1;26540 -1;32119 -1;27683 -1;32319 -1;28511 -1;32678 -1;29812 -1;33293 -1;32236 -1;38169 -1;35040 -1;38222 -1;37081 -1;38740 -1;37193 -1;38793 -1;38272 -1;38315 -1;38814 -1;38857 -1;38891 -1;38934 -1;39010 -1;39101 -1;39167 -1;39245 -1;39323 -1;39414 -1;39492 -1;39583 -1;39674 -1;39779 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08755 B10368.141;26540 B10368.204;32119 B10368.158;27683 B10368.182;32319 B10368.159;28511 B10368.194;32678 B10368.160;29812 B10368.183;33293 B10368.161;32236 B10368.200;38169 B10368.208;35040 B10368.184;38222 B10368.163;37081 B10368.226;38740 B10368.209;37193 B10368.185;38793 B10368.223;38272 B10368.216;38315 B10368.166;38814 B10368.186;38857 B10368.167;38891 B10368.196;38934 B10368.168;39010 B10368.187;39101 B10368.169;39167 B10368.201;39245 B10368.170;39323 B10368.188;39414 B10368.171;39492 B10368.197;39583 B10368.172;39674 B10368.189;39779 B10368.173"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08761 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1005685) 67108864, degreeTerms% "08761 1;08767 -1;17801 -1;19577 -1;19632 -1;20971 -1;22781 -1;26803 -1;26869 -1;30796 -1;22982 -1;27031 -1;27082 -1;31050 -1;30549 -1;36836 -1;36882 -1;37945 -1;32121 -1;32325 -1;32702 -1;33299 -1;38170 -1;38231 -1;38743 -1;38794 -1;38317 -1;38859 -1;38938 -1;39102 -1;39246 -1;39415 -1;39584 -1;39780 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08767 B10368.141;17801 B10368.142;19577 B10368.143;19632 B10368.144;20971 B10368.145;22781 B10368.146;26803 B10368.147;26869 B10368.148;30796 B10368.149;22982 B10368.150;27031 B10368.151;27082 B10368.152;31050 B10368.153;30549 B10368.154;36836 B10368.155;36882 B10368.156;37945 B10368.157;32121 B10368.158;32325 B10368.159;32702 B10368.160;33299 B10368.161;38170 B10368.208;38231 B10368.163;38743 B10368.209;38794 B10368.223;38317 B10368.166;38859 B10368.167;38938 B10368.168;39102 B10368.169;39246 B10368.170;39415 B10368.171;39584 B10368.172;39780 B10368.173"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08761 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-882343) 33554432, degreeTerms% "08761 1;08766 -1;18194 -1;19577 -1;20102 -1;20971 -1;24853 -1;26803 -1;28253 -1;30796 -1;26561 -1;27031 -1;30908 -1;31050 -1;34904 -1;36836 -1;37890 -1;37945 -1;27684 -1;32325 -1;29814 -1;33299 -1;35041 -1;38231 -1;37204 -1;38794 -1;38816 -1;38859 -1;39011 -1;39102 -1;39324 -1;39415 -1;39675 -1;39780 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08766 B10368.141;18194 B10368.174;19577 B10368.143;20102 B10368.175;20971 B10368.145;24853 B10368.176;26803 B10368.147;28253 B10368.177;30796 B10368.149;26561 B10368.178;27031 B10368.151;30908 B10368.179;31050 B10368.153;34904 B10368.180;36836 B10368.155;37890 B10368.181;37945 B10368.157;27684 B10368.182;32325 B10368.159;29814 B10368.183;33299 B10368.161;35041 B10368.184;38231 B10368.163;37204 B10368.185;38794 B10368.223;38816 B10368.186;38859 B10368.167;39011 B10368.187;39102 B10368.169;39324 B10368.188;39415 B10368.171;39675 B10368.189;39780 B10368.173"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08761 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-6106115) 67108864, degreeTerms% "08761 1;08765 -1;18551 -1;19632 -1;20102 -1;20971 -1;26438 -1;26869 -1;28253 -1;30796 -1;26737 -1;27082 -1;30908 -1;31050 -1;36790 -1;36882 -1;37890 -1;37945 -1;28527 -1;32702 -1;29814 -1;33299 -1;37089 -1;38743 -1;37204 -1;38794 -1;38895 -1;38938 -1;39011 -1;39102 -1;39493 -1;39584 -1;39675 -1;39780 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08765 B10368.141;18551 B10368.190;19632 B10368.144;20102 B10368.175;20971 B10368.145;26438 B10368.191;26869 B10368.148;28253 B10368.177;30796 B10368.149;26737 B10368.192;27082 B10368.152;30908 B10368.179;31050 B10368.153;36790 B10368.193;36882 B10368.156;37890 B10368.181;37945 B10368.157;28527 B10368.194;32702 B10368.160;29814 B10368.183;33299 B10368.161;37089 B10368.226;38743 B10368.209;37204 B10368.185;38794 B10368.223;38895 B10368.196;38938 B10368.168;39011 B10368.187;39102 B10368.169;39493 B10368.197;39584 B10368.172;39675 B10368.189;39780 B10368.173"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08761 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-8062295) 67108864, degreeTerms% "08761 1;08764 -1;21893 -1;22781 -1;24853 -1;26803 -1;26438 -1;26869 -1;28253 -1;30796 -1;28187 -1;30549 -1;34904 -1;36836 -1;36790 -1;36882 -1;37890 -1;37945 -1;32244 -1;38170 -1;35041 -1;38231 -1;37089 -1;38743 -1;37204 -1;38794 -1;39168 -1;39246 -1;39324 -1;39415 -1;39493 -1;39584 -1;39675 -1;39780 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08764 B10368.141;21893 B10368.198;22781 B10368.146;24853 B10368.176;26803 B10368.147;26438 B10368.191;26869 B10368.148;28253 B10368.177;30796 B10368.149;28187 B10368.199;30549 B10368.154;34904 B10368.180;36836 B10368.155;36790 B10368.193;36882 B10368.156;37890 B10368.181;37945 B10368.157;32244 B10368.200;38170 B10368.208;35041 B10368.184;38231 B10368.163;37089 B10368.226;38743 B10368.209;37204 B10368.185;38794 B10368.223;39168 B10368.201;39246 B10368.170;39324 B10368.188;39415 B10368.171;39493 B10368.197;39584 B10368.172;39675 B10368.189;39780 B10368.173"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08761 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1968525) 33554432, degreeTerms% "08761 1;08763 -1;22538 -1;22982 -1;26561 -1;27031 -1;26737 -1;27082 -1;30908 -1;31050 -1;28187 -1;30549 -1;34904 -1;36836 -1;36790 -1;36882 -1;37890 -1;37945 -1;38274 -1;38317 -1;38816 -1;38859 -1;38895 -1;38938 -1;39011 -1;39102 -1;39168 -1;39246 -1;39324 -1;39415 -1;39493 -1;39584 -1;39675 -1;39780 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08763 B10368.141;22538 B10368.202;22982 B10368.150;26561 B10368.178;27031 B10368.151;26737 B10368.192;27082 B10368.152;30908 B10368.179;31050 B10368.153;28187 B10368.199;30549 B10368.154;34904 B10368.180;36836 B10368.155;36790 B10368.193;36882 B10368.156;37890 B10368.181;37945 B10368.157;38274 B10368.203;38317 B10368.166;38816 B10368.186;38859 B10368.167;38895 B10368.196;38938 B10368.168;39011 B10368.187;39102 B10368.169;39168 B10368.201;39246 B10368.170;39324 B10368.188;39415 B10368.171;39493 B10368.197;39584 B10368.172;39675 B10368.189;39780 B10368.173"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08761 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-253217) 4194304, degreeTerms% "08761 1;08762 -1;26497 -1;32121 -1;27684 -1;32325 -1;28527 -1;32702 -1;29814 -1;33299 -1;32244 -1;38170 -1;35041 -1;38231 -1;37089 -1;38743 -1;37204 -1;38794 -1;38274 -1;38317 -1;38816 -1;38859 -1;38895 -1;38938 -1;39011 -1;39102 -1;39168 -1;39246 -1;39324 -1;39415 -1;39493 -1;39584 -1;39675 -1;39780 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08762 B10368.141;26497 B10368.204;32121 B10368.158;27684 B10368.182;32325 B10368.159;28527 B10368.194;32702 B10368.160;29814 B10368.183;33299 B10368.161;32244 B10368.200;38170 B10368.208;35041 B10368.184;38231 B10368.163;37089 B10368.226;38743 B10368.209;37204 B10368.185;38794 B10368.223;38274 B10368.203;38317 B10368.166;38816 B10368.186;38859 B10368.167;38895 B10368.196;38938 B10368.168;39011 B10368.187;39102 B10368.169;39168 B10368.201;39246 B10368.170;39324 B10368.188;39415 B10368.171;39493 B10368.197;39584 B10368.172;39675 B10368.189;39780 B10368.173"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08768 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-85809) 8388608, degreeTerms% "08768 1;08774 -1;17803 -1;19578 -1;19633 -1;20972 -1;22785 -1;26804 -1;26870 -1;30797 -1;22986 -1;27032 -1;27083 -1;31051 -1;30556 -1;36838 -1;36883 -1;37947 -1;32088 -1;32273 -1;32650 -1;33236 -1;38154 -1;38190 -1;38728 -1;38759 -1;38320 -1;38861 -1;38940 -1;39103 -1;39247 -1;39416 -1;39585 -1;39781 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08774 B10368.141;17803 B10368.142;19578 B10368.143;19633 B10368.144;20972 B10368.145;22785 B10368.146;26804 B10368.147;26870 B10368.148;30797 B10368.149;22986 B10368.150;27032 B10368.151;27083 B10368.152;31051 B10368.153;30556 B10368.154;36838 B10368.213;36883 B10368.156;37947 B10368.157;32088 B10368.158;32273 B10368.159;32650 B10368.160;33236 B10368.161;38154 B10368.162;38190 B10368.163;38728 B10368.229;38759 B10368.165;38320 B10368.166;38861 B10368.167;38940 B10368.168;39103 B10368.169;39247 B10368.170;39416 B10368.171;39585 B10368.172;39781 B10368.173"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08768 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-282697) 67108864, degreeTerms% "08768 1;08773 -1;18169 -1;19578 -1;20071 -1;20972 -1;24826 -1;26804 -1;28199 -1;30797 -1;26563 -1;27032 -1;30909 -1;31051 -1;34891 -1;36838 -1;37891 -1;37947 -1;27642 -1;32273 -1;29762 -1;33236 -1;35016 -1;38190 -1;37138 -1;38759 -1;38818 -1;38861 -1;39012 -1;39103 -1;39325 -1;39416 -1;39676 -1;39781 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08773 B10368.141;18169 B10368.174;19578 B10368.143;20071 B10368.175;20972 B10368.145;24826 B10368.176;26804 B10368.147;28199 B10368.177;30797 B10368.149;26563 B10368.178;27032 B10368.151;30909 B10368.179;31051 B10368.153;34891 B10368.180;36838 B10368.213;37891 B10368.181;37947 B10368.157;27642 B10368.182;32273 B10368.159;29762 B10368.183;33236 B10368.161;35016 B10368.184;38190 B10368.163;37138 B10368.185;38759 B10368.165;38818 B10368.186;38861 B10368.167;39012 B10368.187;39103 B10368.169;39325 B10368.188;39416 B10368.171;39676 B10368.189;39781 B10368.173"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08768 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (215161) 33554432, degreeTerms% "08768 1;08772 -1;18518 -1;19633 -1;20071 -1;20972 -1;26439 -1;26870 -1;28199 -1;30797 -1;26739 -1;27083 -1;30909 -1;31051 -1;36791 -1;36883 -1;37891 -1;37947 -1;28485 -1;32650 -1;29762 -1;33236 -1;37060 -1;38728 -1;37138 -1;38759 -1;38897 -1;38940 -1;39012 -1;39103 -1;39494 -1;39585 -1;39676 -1;39781 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08772 B10368.141;18518 B10368.190;19633 B10368.144;20071 B10368.175;20972 B10368.145;26439 B10368.191;26870 B10368.148;28199 B10368.177;30797 B10368.149;26739 B10368.192;27083 B10368.152;30909 B10368.179;31051 B10368.153;36791 B10368.193;36883 B10368.156;37891 B10368.181;37947 B10368.157;28485 B10368.194;32650 B10368.160;29762 B10368.183;33236 B10368.161;37060 B10368.226;38728 B10368.229;37138 B10368.185;38759 B10368.165;38897 B10368.196;38940 B10368.168;39012 B10368.187;39103 B10368.169;39494 B10368.197;39585 B10368.172;39676 B10368.189;39781 B10368.173"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08768 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-446029) 33554432, degreeTerms% "08768 1;08771 -1;21894 -1;22785 -1;24826 -1;26804 -1;26439 -1;26870 -1;28199 -1;30797 -1;28188 -1;30556 -1;34891 -1;36838 -1;36791 -1;36883 -1;37891 -1;37947 -1;32246 -1;38154 -1;35016 -1;38190 -1;37060 -1;38728 -1;37138 -1;38759 -1;39169 -1;39247 -1;39325 -1;39416 -1;39494 -1;39585 -1;39676 -1;39781 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08771 B10368.141;21894 B10368.198;22785 B10368.146;24826 B10368.176;26804 B10368.147;26439 B10368.191;26870 B10368.148;28199 B10368.177;30797 B10368.149;28188 B10368.199;30556 B10368.154;34891 B10368.180;36838 B10368.213;36791 B10368.193;36883 B10368.156;37891 B10368.181;37947 B10368.157;32246 B10368.200;38154 B10368.162;35016 B10368.184;38190 B10368.163;37060 B10368.226;38728 B10368.229;37138 B10368.185;38759 B10368.165;39169 B10368.201;39247 B10368.170;39325 B10368.188;39416 B10368.171;39494 B10368.197;39585 B10368.172;39676 B10368.189;39781 B10368.173"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08768 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-885327) 67108864, degreeTerms% "08768 1;08770 -1;22540 -1;22986 -1;26563 -1;27032 -1;26739 -1;27083 -1;30909 -1;31051 -1;28188 -1;30556 -1;34891 -1;36838 -1;36791 -1;36883 -1;37891 -1;37947 -1;38277 -1;38320 -1;38818 -1;38861 -1;38897 -1;38940 -1;39012 -1;39103 -1;39169 -1;39247 -1;39325 -1;39416 -1;39494 -1;39585 -1;39676 -1;39781 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08770 B10368.141;22540 B10368.202;22986 B10368.150;26563 B10368.178;27032 B10368.151;26739 B10368.192;27083 B10368.152;30909 B10368.179;31051 B10368.153;28188 B10368.199;30556 B10368.154;34891 B10368.180;36838 B10368.213;36791 B10368.193;36883 B10368.156;37891 B10368.181;37947 B10368.157;38277 B10368.203;38320 B10368.166;38818 B10368.186;38861 B10368.167;38897 B10368.196;38940 B10368.168;39012 B10368.187;39103 B10368.169;39169 B10368.201;39247 B10368.170;39325 B10368.188;39416 B10368.171;39494 B10368.197;39585 B10368.172;39676 B10368.189;39781 B10368.173"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08768 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1875903) 67108864, degreeTerms% "08768 1;08769 -1;26499 -1;32088 -1;27642 -1;32273 -1;28485 -1;32650 -1;29762 -1;33236 -1;32246 -1;38154 -1;35016 -1;38190 -1;37060 -1;38728 -1;37138 -1;38759 -1;38277 -1;38320 -1;38818 -1;38861 -1;38897 -1;38940 -1;39012 -1;39103 -1;39169 -1;39247 -1;39325 -1;39416 -1;39494 -1;39585 -1;39676 -1;39781 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08769 B10368.141;26499 B10368.204;32088 B10368.158;27642 B10368.182;32273 B10368.159;28485 B10368.194;32650 B10368.160;29762 B10368.183;33236 B10368.161;32246 B10368.200;38154 B10368.162;35016 B10368.184;38190 B10368.163;37060 B10368.226;38728 B10368.229;37138 B10368.185;38759 B10368.165;38277 B10368.203;38320 B10368.166;38818 B10368.186;38861 B10368.167;38897 B10368.196;38940 B10368.168;39012 B10368.187;39103 B10368.169;39169 B10368.201;39247 B10368.170;39325 B10368.188;39416 B10368.171;39494 B10368.197;39585 B10368.172;39676 B10368.189;39781 B10368.173"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08775 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1536301) 67108864, degreeTerms% "08775 1;08781 -1;17804 -1;19579 -1;19637 -1;20973 -1;22782 -1;26805 -1;26874 -1;30798 -1;22987 -1;27033 -1;27088 -1;31054 -1;30550 -1;36837 -1;36886 -1;37948 -1;32103 -1;32300 -1;32690 -1;33266 -1;38167 -1;38208 -1;38742 -1;38783 -1;38322 -1;38863 -1;38944 -1;39104 -1;39248 -1;39417 -1;39586 -1;39782 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08781 B10368.141;17804 B10368.142;19579 B10368.143;19637 B10368.144;20973 B10368.145;22782 B10368.146;26805 B10368.147;26874 B10368.148;30798 B10368.149;22987 B10368.150;27033 B10368.207;27088 B10368.152;31054 B10368.153;30550 B10368.154;36837 B10368.155;36886 B10368.156;37948 B10368.157;32103 B10368.158;32300 B10368.159;32690 B10368.160;33266 B10368.161;38167 B10368.162;38208 B10368.163;38742 B10368.164;38783 B10368.165;38322 B10368.166;38863 B10368.167;38944 B10368.168;39104 B10368.169;39248 B10368.170;39417 B10368.171;39586 B10368.172;39782 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08775 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1738761) 67108864, degreeTerms% "08775 1;08780 -1;18176 -1;19579 -1;20084 -1;20973 -1;24809 -1;26805 -1;28218 -1;30798 -1;26564 -1;27033 -1;30911 -1;31054 -1;34870 -1;36837 -1;37892 -1;37948 -1;27659 -1;32300 -1;29789 -1;33266 -1;35009 -1;38208 -1;37168 -1;38783 -1;38820 -1;38863 -1;39013 -1;39104 -1;39326 -1;39417 -1;39677 -1;39782 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08780 B10368.141;18176 B10368.174;19579 B10368.143;20084 B10368.175;20973 B10368.145;24809 B10368.176;26805 B10368.147;28218 B10368.177;30798 B10368.149;26564 B10368.178;27033 B10368.207;30911 B10368.179;31054 B10368.153;34870 B10368.180;36837 B10368.155;37892 B10368.181;37948 B10368.157;27659 B10368.182;32300 B10368.159;29789 B10368.183;33266 B10368.161;35009 B10368.184;38208 B10368.163;37168 B10368.185;38783 B10368.165;38820 B10368.186;38863 B10368.167;39013 B10368.187;39104 B10368.169;39326 B10368.188;39417 B10368.171;39677 B10368.189;39782 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08775 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-185149) 16777216, degreeTerms% "08775 1;08779 -1;18552 -1;19637 -1;20084 -1;20973 -1;26441 -1;26874 -1;28218 -1;30798 -1;26744 -1;27088 -1;30911 -1;31054 -1;36793 -1;36886 -1;37892 -1;37948 -1;28520 -1;32690 -1;29789 -1;33266 -1;37078 -1;38742 -1;37168 -1;38783 -1;38901 -1;38944 -1;39013 -1;39104 -1;39495 -1;39586 -1;39677 -1;39782 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08779 B10368.141;18552 B10368.190;19637 B10368.144;20084 B10368.175;20973 B10368.145;26441 B10368.191;26874 B10368.148;28218 B10368.177;30798 B10368.149;26744 B10368.192;27088 B10368.152;30911 B10368.179;31054 B10368.153;36793 B10368.193;36886 B10368.156;37892 B10368.181;37948 B10368.157;28520 B10368.194;32690 B10368.160;29789 B10368.183;33266 B10368.161;37078 B10368.195;38742 B10368.164;37168 B10368.185;38783 B10368.165;38901 B10368.196;38944 B10368.168;39013 B10368.187;39104 B10368.169;39495 B10368.197;39586 B10368.172;39677 B10368.189;39782 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08775 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-269993) 33554432, degreeTerms% "08775 1;08778 -1;21871 -1;22782 -1;24809 -1;26805 -1;26441 -1;26874 -1;28218 -1;30798 -1;28152 -1;30550 -1;34870 -1;36837 -1;36793 -1;36886 -1;37892 -1;37948 -1;32214 -1;38167 -1;35009 -1;38208 -1;37078 -1;38742 -1;37168 -1;38783 -1;39170 -1;39248 -1;39326 -1;39417 -1;39495 -1;39586 -1;39677 -1;39782 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08778 B10368.141;21871 B10368.198;22782 B10368.146;24809 B10368.176;26805 B10368.147;26441 B10368.191;26874 B10368.148;28218 B10368.177;30798 B10368.149;28152 B10368.199;30550 B10368.154;34870 B10368.180;36837 B10368.155;36793 B10368.193;36886 B10368.156;37892 B10368.181;37948 B10368.157;32214 B10368.200;38167 B10368.162;35009 B10368.184;38208 B10368.163;37078 B10368.195;38742 B10368.164;37168 B10368.185;38783 B10368.165;39170 B10368.201;39248 B10368.170;39326 B10368.188;39417 B10368.171;39495 B10368.197;39586 B10368.172;39677 B10368.189;39782 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08775 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2245599) 67108864, degreeTerms% "08775 1;08777 -1;22541 -1;22987 -1;26564 -1;27033 -1;26744 -1;27088 -1;30911 -1;31054 -1;28152 -1;30550 -1;34870 -1;36837 -1;36793 -1;36886 -1;37892 -1;37948 -1;38278 -1;38322 -1;38820 -1;38863 -1;38901 -1;38944 -1;39013 -1;39104 -1;39170 -1;39248 -1;39326 -1;39417 -1;39495 -1;39586 -1;39677 -1;39782 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08777 B10368.141;22541 B10368.202;22987 B10368.150;26564 B10368.178;27033 B10368.207;26744 B10368.192;27088 B10368.152;30911 B10368.179;31054 B10368.153;28152 B10368.199;30550 B10368.154;34870 B10368.180;36837 B10368.155;36793 B10368.193;36886 B10368.156;37892 B10368.181;37948 B10368.157;38278 B10368.203;38322 B10368.166;38820 B10368.186;38863 B10368.167;38901 B10368.196;38944 B10368.168;39013 B10368.187;39104 B10368.169;39170 B10368.201;39248 B10368.170;39326 B10368.188;39417 B10368.171;39495 B10368.197;39586 B10368.172;39677 B10368.189;39782 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08775 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3073507) 67108864, degreeTerms% "08775 1;08776 -1;26500 -1;32103 -1;27659 -1;32300 -1;28520 -1;32690 -1;29789 -1;33266 -1;32214 -1;38167 -1;35009 -1;38208 -1;37078 -1;38742 -1;37168 -1;38783 -1;38278 -1;38322 -1;38820 -1;38863 -1;38901 -1;38944 -1;39013 -1;39104 -1;39170 -1;39248 -1;39326 -1;39417 -1;39495 -1;39586 -1;39677 -1;39782 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08776 B10368.141;26500 B10368.204;32103 B10368.158;27659 B10368.182;32300 B10368.159;28520 B10368.194;32690 B10368.160;29789 B10368.183;33266 B10368.161;32214 B10368.200;38167 B10368.162;35009 B10368.184;38208 B10368.163;37078 B10368.195;38742 B10368.164;37168 B10368.185;38783 B10368.165;38278 B10368.203;38322 B10368.166;38820 B10368.186;38863 B10368.167;38901 B10368.196;38944 B10368.168;39013 B10368.187;39104 B10368.169;39170 B10368.201;39248 B10368.170;39326 B10368.188;39417 B10368.171;39495 B10368.197;39586 B10368.172;39677 B10368.189;39782 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08782 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-469277) 16777216, degreeTerms% "08782 1;08788 -1;17805 -1;19580 -1;19638 -1;20974 -1;22786 -1;26807 -1;26875 -1;30799 -1;22983 -1;27032 -1;27087 -1;31053 -1;30553 -1;36838 -1;36887 -1;37949 -1;32109 -1;32307 -1;32695 -1;33274 -1;38173 -1;38214 -1;38746 -1;38789 -1;38321 -1;38862 -1;38943 -1;39105 -1;39249 -1;39418 -1;39587 -1;39783 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08788 B10368.141;17805 B10368.142;19580 B10368.143;19638 B10368.144;20974 B10368.145;22786 B10368.146;26807 B10368.147;26875 B10368.148;30799 B10368.149;22983 B10368.150;27032 B10368.207;27087 B10368.152;31053 B10368.153;30553 B10368.154;36838 B10368.155;36887 B10368.156;37949 B10368.157;32109 B10368.158;32307 B10368.159;32695 B10368.160;33274 B10368.161;38173 B10368.162;38214 B10368.163;38746 B10368.164;38789 B10368.165;38321 B10368.166;38862 B10368.167;38943 B10368.168;39105 B10368.169;39249 B10368.170;39418 B10368.171;39587 B10368.172;39783 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08782 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-5150959) 67108864, degreeTerms% "08782 1;08787 -1;18182 -1;19580 -1;20091 -1;20974 -1;24833 -1;26807 -1;28233 -1;30799 -1;26562 -1;27032 -1;30910 -1;31053 -1;34877 -1;36838 -1;37893 -1;37949 -1;27672 -1;32307 -1;29796 -1;33274 -1;35022 -1;38214 -1;37176 -1;38789 -1;38819 -1;38862 -1;39014 -1;39105 -1;39327 -1;39418 -1;39678 -1;39783 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08787 B10368.141;18182 B10368.174;19580 B10368.143;20091 B10368.175;20974 B10368.145;24833 B10368.176;26807 B10368.147;28233 B10368.177;30799 B10368.149;26562 B10368.178;27032 B10368.207;30910 B10368.179;31053 B10368.153;34877 B10368.180;36838 B10368.155;37893 B10368.181;37949 B10368.157;27672 B10368.182;32307 B10368.159;29796 B10368.183;33274 B10368.161;35022 B10368.184;38214 B10368.163;37176 B10368.185;38789 B10368.165;38819 B10368.186;38862 B10368.167;39014 B10368.187;39105 B10368.169;39327 B10368.188;39418 B10368.171;39678 B10368.189;39783 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08782 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-937187) 67108864, degreeTerms% "08782 1;08786 -1;18553 -1;19638 -1;20091 -1;20974 -1;26442 -1;26875 -1;28233 -1;30799 -1;26742 -1;27087 -1;30910 -1;31053 -1;36794 -1;36887 -1;37893 -1;37949 -1;28524 -1;32695 -1;29796 -1;33274 -1;37084 -1;38746 -1;37176 -1;38789 -1;38900 -1;38943 -1;39014 -1;39105 -1;39496 -1;39587 -1;39678 -1;39783 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08786 B10368.141;18553 B10368.190;19638 B10368.144;20091 B10368.175;20974 B10368.145;26442 B10368.191;26875 B10368.148;28233 B10368.177;30799 B10368.149;26742 B10368.192;27087 B10368.152;30910 B10368.179;31053 B10368.153;36794 B10368.193;36887 B10368.156;37893 B10368.181;37949 B10368.157;28524 B10368.194;32695 B10368.160;29796 B10368.183;33274 B10368.161;37084 B10368.195;38746 B10368.164;37176 B10368.185;38789 B10368.165;38900 B10368.196;38943 B10368.168;39014 B10368.187;39105 B10368.169;39496 B10368.197;39587 B10368.172;39678 B10368.189;39783 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08782 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3385407) 67108864, degreeTerms% "08782 1;08785 -1;21895 -1;22786 -1;24833 -1;26807 -1;26442 -1;26875 -1;28233 -1;30799 -1;28173 -1;30553 -1;34877 -1;36838 -1;36794 -1;36887 -1;37893 -1;37949 -1;32247 -1;38173 -1;35022 -1;38214 -1;37084 -1;38746 -1;37176 -1;38789 -1;39171 -1;39249 -1;39327 -1;39418 -1;39496 -1;39587 -1;39678 -1;39783 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08785 B10368.141;21895 B10368.198;22786 B10368.146;24833 B10368.176;26807 B10368.147;26442 B10368.191;26875 B10368.148;28233 B10368.177;30799 B10368.149;28173 B10368.199;30553 B10368.154;34877 B10368.180;36838 B10368.155;36794 B10368.193;36887 B10368.156;37893 B10368.181;37949 B10368.157;32247 B10368.200;38173 B10368.162;35022 B10368.184;38214 B10368.163;37084 B10368.195;38746 B10368.164;37176 B10368.185;38789 B10368.165;39171 B10368.201;39249 B10368.170;39327 B10368.188;39418 B10368.171;39496 B10368.197;39587 B10368.172;39678 B10368.189;39783 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08782 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-22087) 2097152, degreeTerms% "08782 1;08784 -1;22527 -1;22983 -1;26562 -1;27032 -1;26742 -1;27087 -1;30910 -1;31053 -1;28173 -1;30553 -1;34877 -1;36838 -1;36794 -1;36887 -1;37893 -1;37949 -1;38259 -1;38321 -1;38819 -1;38862 -1;38900 -1;38943 -1;39014 -1;39105 -1;39171 -1;39249 -1;39327 -1;39418 -1;39496 -1;39587 -1;39678 -1;39783 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08784 B10368.141;22527 B10368.230;22983 B10368.150;26562 B10368.178;27032 B10368.207;26742 B10368.192;27087 B10368.152;30910 B10368.179;31053 B10368.153;28173 B10368.199;30553 B10368.154;34877 B10368.180;36838 B10368.155;36794 B10368.193;36887 B10368.156;37893 B10368.181;37949 B10368.157;38259 B10368.216;38321 B10368.166;38819 B10368.186;38862 B10368.167;38900 B10368.196;38943 B10368.168;39014 B10368.187;39105 B10368.169;39171 B10368.201;39249 B10368.170;39327 B10368.188;39418 B10368.171;39496 B10368.197;39587 B10368.172;39678 B10368.189;39783 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08782 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2887747) 33554432, degreeTerms% "08782 1;08783 -1;26502 -1;32109 -1;27672 -1;32307 -1;28524 -1;32695 -1;29796 -1;33274 -1;32247 -1;38173 -1;35022 -1;38214 -1;37084 -1;38746 -1;37176 -1;38789 -1;38259 -1;38321 -1;38819 -1;38862 -1;38900 -1;38943 -1;39014 -1;39105 -1;39171 -1;39249 -1;39327 -1;39418 -1;39496 -1;39587 -1;39678 -1;39783 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08783 B10368.141;26502 B10368.204;32109 B10368.158;27672 B10368.182;32307 B10368.159;28524 B10368.194;32695 B10368.160;29796 B10368.183;33274 B10368.161;32247 B10368.200;38173 B10368.162;35022 B10368.184;38214 B10368.163;37084 B10368.195;38746 B10368.164;37176 B10368.185;38789 B10368.165;38259 B10368.216;38321 B10368.166;38819 B10368.186;38862 B10368.167;38900 B10368.196;38943 B10368.168;39014 B10368.187;39105 B10368.169;39171 B10368.201;39249 B10368.170;39327 B10368.188;39418 B10368.171;39496 B10368.197;39587 B10368.172;39678 B10368.189;39783 B10368.173"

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

end EN.Certificate.ReplayDegreeRows.Rows10544
end
